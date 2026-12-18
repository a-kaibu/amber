"""Self-audit lint: mechanical recurrence prevention for every soundness
issue found in review.  Each rule pins either a protective pattern that
must exist or a dangerous pattern that must not — a regression fails CI
before the bug can come back.

Behavioral reproductions live in the Rust regression tests; this suite
covers the structural invariants those tests cannot see.

Run: python3 tests/selflint.py
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
failures = []


def read(rel):
    return (ROOT / rel).read_text(encoding="utf-8")


def check(name, condition, detail):
    if condition:
        print(f"  ok   {name}")
    else:
        failures.append(name)
        print(f"  FAIL {name}: {detail}")


def fn_body(source, fn_name, span=8000):
    """Approximate extraction of a function body for scoped checks."""
    at = source.find(fn_name)
    if at < 0:
        return ""
    return source[at:at + span]


print("self-audit lint: structural recurrence prevention")

native = read("src/native.rs")
machine = read("src/machine.rs")
symexec = read("src/symexec.rs")
stage3 = read("src/stage3.rs")
logic = read("src/logic.rs")
proof = read("src/proof.rs")
cert = read("src/cert.rs")
arena = read("src/arena.rs")
arena_logic = read("src/arena_logic.rs")
arena_proof = read("src/arena_proof.rs")

# --- Issue 1a: sign extension of mov r64,imm32 -------------------------
check(
    "c7-decode-sign-extends",
    "i32::from_le_bytes([rest[2], rest[3], rest[4], rest[5]]) as i64 as u64" in native,
    "the REX.W c7 /0 decode must sign-extend imm32 as the hardware does",
)
check(
    "encoder-rejects-inexact-imm64",
    "value >= 0x8000_0000" in fn_body(native, 'if mnemonic == "mov" && second.parse', 2500),
    "the 64-bit mov encoder must reject immediates the sign extension cannot represent",
)
check(
    "op-imm-is-u64",
    re.search(r"Imm\(Reg, u64\)", native) is not None,
    "Op::Imm must carry u64 so sign-extended values are representable",
)

# --- Issue 1b: width comes from the instruction -------------------------
add64 = fn_body(machine, "Add64(to, from) =>", 1200)
check(
    "add64-never-32bit-by-representation",
    "bitvector_add32" not in add64 and "bitvector_add64" in add64,
    "Add64 must use the width-64 bitvector algebra, never the 32-bit one",
)
inc_arm = fn_body(machine, "Inc32(reg) | Inc64(reg) =>", 1500)
check(
    "inc64-width-checked",
    "width64" in inc_arm and "bitvector_add64" in inc_arm,
    "Inc64 on bitvector-tracked values must use the width-64 algebra, never 32-bit",
)
# The width-64 fragment itself must exist with exact boundary semantics:
# zext 32-to-64, wrapping add/sub at width 64, truncation back, and the
# regression test pinning carry past bit 31.
bits = open(ROOT / "src/bits.rs", encoding="utf-8").read()
check(
    "width64-fragment-present",
    all(token in bits for token in ("Const64", "Zext64", "Add64", "Sub64", "Trunc32"))
    and "width64_arithmetic_is_exact_across_the_32bit_boundary" in bits,
    "the nonlinear bitvector fragment must carry width-64 arithmetic with boundary regression tests",
)
shr64_arm = fn_body(machine, "Shr64(reg, shift) =>", 1200)
check(
    "shr64-uses-width64-algebra",
    "bitvector_shift_right64" in shr64_arm
    and "bitvector_shift_right(&" not in shr64_arm
    and "shr64_is_width_exact_and_fails_closed_outside_the_fragment" in bits,
    "shr r64 must use the full width-64 shift algebra and x86 six-bit count discipline",
)
check(
    "wasm-memory-offsets-zero-extend",
    machine.count("i64::from(disp)") == 2
    and "disp as i32" not in machine
    and "wasm_memory_offsets_are_thirty_three_bit_mathematical_addresses" in machine,
    "Wasm static memory offsets must zero-extend into the mathematical effective address, never sign-reinterpret as x86 displacements",
)

check(
    "refold-address-instantiation-capture-avoiding",
    "arena.substitute(at, step_symbol, Sort::Nat, high)" in arena_proof
    and "fn substitute_var" not in arena_proof
    and "refold_substitutes_step_variables_inside_nested_folds" in arena_proof,
    "refold address templates must instantiate through sorted capture-avoiding substitution, including inside nested folds",
)

# --- Issue 2: loop-free entries answer exit goals -----------------------
check(
    "compositional-uses-check-exit-goals",
    stage3.count("check_exit_goals") >= 3,
    "the compositional audit must apply the shared exit-goal check (definition plus both audit call sites)",
)
check(
    "compositional-rejects-empty-contract",
    stage3.count("there is nothing to verify against the contract") >= 2,
    "loop-free entries with no output requirements must not verify — both audits need the guard",
)

# --- Issue 3: copy facts invalidated by writes --------------------------
check(
    "store-invalidate-prefixes",
    "invalidate_prefixes_overlapping" in fn_body(symexec, "Insn::Store8", 1800),
    "stores must invalidate overlapping copy-prefix facts",
)
check(
    "call-invalidate-prefixes",
    symexec.count("invalidate_prefixes_overlapping") >= 3,
    "the callee write extents must invalidate copy-prefix facts too",
)

# --- Issue 4: measure non-negativity is checker-generated ---------------
lower = fn_body(proof, "measure non-negativity", 1500)
check(
    "measure-nonneg-generated",
    "0 <= measure at this loop-head arrival" in proof and "measure_lower field is not consulted" in proof,
    "the audit must generate 0 <= measure itself, never read the certificate's choice",
)

# --- Issue 5: fold unfolding requires non-emptiness ---------------------
check(
    "fold-unfold-requires-nonempty",
    "nonempty" in arena_proof and "range non-empty" in arena_proof and "ANatCmp::Lt(low, high)" in arena_proof,
    "one-step unfolding must first decide low < high",
)

# --- Issue 6: structural atom identity ----------------------------------
# The linear-arithmetic coefficient map keys on TermId.  Hash-consing
# makes the id itself the full typed structure of the atom - the string
# renderings the legacy discipline needed (and the parse-back machinery
# they dragged along) are gone.  The lint now pins the invariant in the
# type: a regression to string keys cannot even spell the field type.
check(
    "atom-keys-structural",
    "coefficients: BTreeMap<TermId, i128>" in arena_logic
    and "BTreeMap<String, i128>" not in arena_logic
    and "debug_render(arena, id)" not in fn_body(arena_logic, "fn atom", 400),
    "atom keys must be TermIds - hash-consed identity is the full typed structure",
)

# --- Logic base ---------------------------------------------------------
check(
    "substitution-capture-avoiding",
    "free_vars" in arena and "$f" in arena,
    "substitution must rename colliding binders",
)
check(
    "no-unchecked-constant-rebuild",
    "u64::try_from(rest.constant)" in arena_logic,
    "out-of-range constants must not be truncated into NatLit",
)
check(
    "linear-arithmetic-checked",
    "checked_mul" in arena_logic and "checked_add" in arena_logic,
    "linear-form arithmetic must be overflow-checked",
)

# --- Round-1 structural invariants --------------------------------------
check(
    "certificate-carries-no-postcondition-choice",
    "postcondition" not in re.sub(r"//[^\n]*", "", fn_body(cert, "struct WireCertificate", 2000)).lower(),
    "certificates carry evidence only — verification goals come from the audit contract",
)
check(
    "fm-nonnegativity-atoms",
    "non-negative by typing" in arena_logic,
    "the FM refutation system must include atom non-negativity",
)
check(
    "rsp-not-observable",
    "rsp is outside the observable vocabulary" in stage3,
    "the audit must reject any instruction reading rsp — the atomic call abstraction depends on it",
)

# --- Issue 7: sample contract consistency -------------------------------
sample = read("examples/copy2-chunked.amber")
callee_contract = fn_body(sample, "contract copy_chunk", 3000)
check(
    "copy-chunk-contract-matches-usage",
    "length 32..=32" in callee_contract and "output[0..len] = input" in callee_contract and "preserve" not in callee_contract,
    "the callee source contract must match the implementation (copies all passed bytes) and the caller (passes 32)",
)

print()
if failures:
    print(f"selflint: {len(failures)} rule(s) failing")
    sys.exit(1)
print("selflint: all structural invariants hold")
