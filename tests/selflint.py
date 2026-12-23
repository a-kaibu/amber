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
arena_simplify = read("src/arena_simplify.rs")
coreir = read("src/coreir.rs")
coreir_evidence = read("src/coreir_evidence.rs")
coreir_x86 = read("src/coreir_x86.rs")
x86flat = read("src/x86.rs")
certgen = read("src/bin/certgen.rs")
evidencegen = read("src/bin/evidencegen.rs")
optproof = read("src/optproof.rs")
refine = read("src/refine.rs")
bv = read("src/bv.rs")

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
check(
    "map-content-own-iteration-rejected",
    "free_vars(fact.expr)" in stage3
    and "map fact content mentions its own iteration variable" in stage3
    and "map_content_mentioning_own_iteration_variable_is_invalid_evidence" in stage3,
    "positional map content must reject free occurrences of the evidence's own iteration variable",
)
spec = read("src/spec.rs")
spec_audit = read("src/spec_audit.rs")
check(
    "scaled-copy-scratch-overlap-rejected",
    "copy_high_factor(high).is_some_and(|k| k > 1)" in spec
    and "scaled_copy_and_scratch_overlap_is_rejected" in spec,
    "a scaled input copy must not coexist with the input+len-rooted scratch arena",
)
check(
    "write-prefix-coverage-exact",
    "output byte {at} has no coverage in the write prefix" in spec_audit
    and "overlapping meanings" in spec_audit
    and "write_prefix_gaps_and_overlaps_are_precise_errors" in spec_audit,
    "fixed-position output translation must reject gaps and overlapping meanings inside the write prefix",
)
check(
    "memory-fold-translation-capture-aware",
    "mixed_memory_position_use" in spec_audit
    and "enum ScopeBinding" in spec_audit
    and "memory_step_symbol" in spec_audit
    and "memory_indexing_fold_rejects_mixed_position_and_arithmetic_use" in spec_audit
    and "memory_fold_step_variable_does_not_capture_a_nested_logical_j" in spec_audit
    and "nested_same_named_logical_fold_shadows_the_memory_position" in spec_audit
    and "memory_indexing_fold_rejects_nested_range_use" in spec_audit,
    "memory-position fold translation must use lexical capture-aware scoping and reject mixed positional/arithmetic uses",
)
check(
    "spec-index-arithmetic-checked",
    "checked_add(right.eval_raw" in spec
    and "checked_sub(right.eval_raw" in spec
    and "checked_mul(*scale)" in spec
    and "index_arithmetic_overflow_is_a_checked_error" in spec,
    "spec index arithmetic must fail checked rather than wrap or panic on i64 overflow",
)
check(
    "derived-contract-variables-abi-closed",
    "validate_derived_contract" in spec_audit
    and "not a contract variable for this ABI or a bound position" in spec_audit
    and "accumulator_outside_a_binder_is_rejected" in spec_audit
    and "abi_foreign_memory_base_is_rejected" in spec_audit,
    "derived contracts must not invent free variables outside the ABI contract variables and structural binders",
)
check(
    "spec-expression-widths-exact",
    "require_bv32" in spec_audit
    and "zext32 operand" in spec_audit
    and "fold step accumulator" in spec_audit
    and "expression_width_discipline_is_checked_before_translation" in spec_audit,
    "spec-to-contract translation must enforce the surface bitvector width discipline explicitly",
)
check(
    "derived-scratch-uninitialized",
    "scratch_region_is_uninitialized_in_the_derived_contract" in spec_audit
    and re.search(r"scratch_base,\s*scratch_len,\s*Permissions::READ_WRITE,\s*false", spec_audit)
    is not None,
    "derived scratch regions must be uninitialized read-write memory",
)
check(
    "call-read-prefix-coverage-initializes",
    "range_proven_written" in symexec
    and "call_read_covered_by_copy_prefix_is_proven_written" in symexec
    and "expired_prefixes" in symexec,
    "call-site reads covered by copy/map write footprints must count as write-before-read initialization",
)
check(
    "abi-binding-registers-unique",
    "contract ABI binding register {reg} is bound more than once" in cert
    and "entry binding register {reg} is bound more than once" in stage3
    and "duplicate_entry_binding_register_is_invalid_evidence" in stage3
    and "duplicate abi register" in cert,
    "repeated ABI binding registers must be invalid in both contract and direct-evidence validation",
)

check(
    "call-provenance-uses-pre-call-history",
    "pre_call_writes" in symexec
    and "pre_call_expired_writes" in symexec
    and "copy_source_provenance_uses_the_pre_call_write_log" in symexec,
    "copy-source provenance must scan the write history as it existed at the call instant",
)
check(
    "expired-write-interference-history",
    "expired_writes" in symexec
    and "invalidate_writes_overlapping_extents_pub" in symexec
    and "expired_writes_remain_copy_source_interference" in symexec
    and "call_write_invalidation_respects_allocation_separation" in symexec,
    "opaque write invalidation must use allocation separation while preserving expired writes as interference history",
)
check(
    "loop-memory-footprint-completeness",
    "iteration_write_extent_in_loop_facts" in stage3
    and "write_extent_in_loop_facts" in stage3
    and "transition frame would be incomplete" in stage3
    and "audit_rejects_a_copy_loop_write_escaping_the_memory_fact" in stage3
    and "audit_rejects_a_preloop_write_missing_from_memory_facts" in stage3
    and "audit_rejects_a_transition_that_drops_the_memory_frame" in stage3,
    "initialization, preservation, and transitions must require complete copy/map write footprints",
)
check(
    "loop-iteration-binders-distinct",
    "loop evidence reuses iteration variable" in stage3
    and "audit_rejects_sequential_iteration_variable_collision" in stage3,
    "all loop iteration binders in one entry must be distinct, including sequential loops",
)
check(
    "coreir-iteration-binders-unique",
    "fn iteration_atom" in coreir_evidence
    and "for (serial, head) in derivation_order.into_iter().enumerate()" in coreir_evidence
    and 'assert_eq!(iters, ["i", "j"]);' in coreir_evidence,
    "compiler-derived evidence must allocate globally unique iteration binders, not reuse depth names across sequential loops",
)
check(
    "filter2-transition-memory-frames",
    "fn little_endian_complement_map4" in evidencegen
    and "crc2.maps.push(MapFact" in evidencegen
    and "adler.maps.push(MapFact" in evidencegen
    and "positional_threshold_select_folds_after_substitution" in arena_simplify,
    "filter2 evidence must carry the transient checksum writes as positional-map frames across loop transitions",
)
check(
    "unsigned-branch-exact-vocabulary",
    "Jb" in x86flat
    and "Jae" in x86flat
    and "0x82" in x86flat
    and "0x83" in x86flat
    and "decodes_near_unsigned_branches_and_rejects_rel8_forms" in x86flat
    and "AboveEqual" in native
    and "undefined or symbolic CF at unsigned branch" in machine,
    "near jb/jae must be exact CF branches in decode, CFG, native decode and bounded control flow while rel8 forms stay fail-closed",
)
check(
    "degenerate-conditional-edge-polarity",
    "degenerate_conditional" in proof
    and "two architecturally distinct edge" in proof
    and "degenerate_conditional_edges_add_no_polarity_hypothesis" in proof,
    "a conditional jump to its own fall-through block must not acquire either polarity hypothesis",
)
check(
    "unsigned-branch-natural-provenance",
    "cf_comparison" in symexec
    and "comparison_nats32" in symexec
    and "unsigned_branch_outcomes_add_exact_natural_hypotheses" in proof
    and "cmp32_unsigned_branch_provenance_requires_exact_low32_nats" in symexec,
    "unsigned branch hypotheses must come only from exact low-width natural comparison provenance",
)
check(
    "antisymmetric-exit-equality",
    "antisymmetric" in arena_proof
    and "antisymmetric_inequalities_join_exit_positions" in arena_proof,
    "opposite non-strict natural inequalities must yield their exact equality consequence for unsigned loop exits",
)
check(
    "coreir-forward-clock-and-ult-backend",
    "resolve_clock" in coreir_evidence
    and "clock_at_head" in coreir_evidence
    and "forward_counter_derivation_has_the_test_at_top_shape" in coreir_evidence
    and "cmp32_rr" in coreir_x86
    and "i64 ult is outside the cmp32-backed unsigned branch slice" in coreir_x86
    and "contract_width_exact" in coreir_x86,
    "forward clocks must resolve limit-initial trips exactly, and narrow ult lowering must use cmp32 plus jb/jae without truncating i64",
)
check(
    "coreir-select-cmov-fusion",
    "Select(Ty, ValueId, ValueId, ValueId)" in coreir
    and "cmov32_rr" in coreir_x86
    and "immediately precede" in coreir_x86
    and "i64 select is outside the cmov32-backed backend slice" in coreir_x86
    and "clamp8_lowers_through_cmp32_and_cmovae" in coreir_x86
    and "select_with_non_adjacent_comparison_rejects" in coreir_x86
    and "select_comparison_with_further_uses_rejects" in coreir_x86
    and "clamp8_derives_the_select_map_fact" in coreir_evidence,
    "select must lower only through the adjacent single-use cmp+cmov chain, never as a data-dependent branch, with i64 rejected",
)
check(
    "shr-decode-count-discipline",
    "(1..32).contains(shift)" in native
    and "shift == 0 || shift >= 32" in native
    and "shift == 0 || shift >= 64" in native
    and "shr32_rex_b" in native
    and "out_of_range_shift_counts_never_decode" in native
    and "count masking would answer a different question" in coreir_x86
    and "avgmap_example" in coreir,
    "shift decodes must reject masked counts on every path and reach extended registers; the backend emits only exact counts",
)
check(
    "coreir-sign-test-cmovs-discipline",
    "Slt(Ty, ValueId, ValueId)" in coreir
    and "test32_rr" in coreir_x86
    and "SltSign" in coreir_x86
    and "only the sign test slt(x, 0) lowers" in coreir_x86
    and "cmovs-backed signed select slice" in coreir_x86
    and "no sign-conditioned jump" in coreir_x86
    and "Op::Slt(..) | Op::Store8(..)" in coreir_x86
    and "absmap_lowers_through_test32_and_cmovs" in coreir_x86
    and "slt_general_comparison_rejects" in coreir_x86
    and "absmap_derives_the_sign_test_map_fact" in coreir_evidence,
    "the sign test must lower only as slt(x, 0) at width 32 through the width-32 test plus cmovs chain - the width is the semantics - with fused comparisons outside the register pool",
)
check(
    "coreir-scan-recurrence-discipline",
    "scanmap_example" in coreir
    and 'def scanpart = fold(i, 0, k + 1,' in coreir
    and 'output[0..len] = map(k, trunc8(scanpart))' in coreir
    and 'accumulator: Some((acc_p, "scanpart".into()))' in coreir
    and "the trunc8-wrapped output fact" in coreir_evidence
    and "does not key the output recurrence" in coreir_evidence
    and "scanmap_derives_the_recurrence_correspondences" in coreir_evidence,
    "the scan must carry the contract's own recurrence in one register-carried fold, the accumulator template extracted exactly from the map postcondition",
)
check(
    "coreir-memory-carried-scan-discipline",
    "subscan_example" in coreir
    and 'Op::Load8(MemObj("mem1"), rd_b)' in coreir
    and "accumulator: None" in coreir
    and "readable: true" in coreir
    and "the write frontier IS the write cursor's displacement" in coreir_evidence
    and "map evidence derivation covers exactly one store into the object per loop" in coreir_evidence
    and "subscan_derives_the_memory_carried_correspondences" in coreir_evidence
    and "subscan_example_passes_memory_discipline" in read("src/coreir_region.rs")
    and "subscan_readback_without_map_annotation_rejects" in read("src/coreir_region.rs"),
    "the memory-carried scan must read the map frontier off the machine's own store cursor - length i+1, never the pointwise iteration count - with the readback admitted by the loop's own map correspondence as the documented approximation",
)
check(
    "coreir-strided-scan-discipline",
    "subscan4_example" in coreir
    and "def lane = fold(m, 0, k / 4 + 1," in coreir
    and "subscan4_derives_the_strided_correspondences" in coreir_evidence
    and "subscan4_example_passes_memory_discipline" in read("src/coreir_region.rs"),
    "the strided scan must carry the lane-decomposed contract verbatim with the stride living only in the affine cursor intercepts - no stride-aware machinery anywhere",
)
check(
    "coreir-nontelescoping-recurrence-discipline",
    "avgscan_example" in coreir
    and "shr32one(and32(acc, 255))" in coreir
    and 'accumulator: Some((acc_p, "avgscan".into()))' in coreir
    and "avgscan_derives_the_nonlinear_recurrence_correspondences" in coreir_evidence
    and "avgscan_lowers_the_masked_halved_accumulator" in coreir_x86
    and "mask-dependent" in coreir_x86
    and "register-dependent" in coreir_x86,
    "the average scan must carry the contract's nonlinear recurrence in a register with the mask before the halve exactly as the spec step reads, and the backend must mirror the artifact vocabulary's canonical encoding discipline for the mask and the count-one shift exactly",
)
check(
    "coreir-memory-carried-nonlinear-discipline",
    "avgfilter_example" in coreir
    and "shr32one(and32(acc, 255))" in coreir
    and "def avgfilt = fold(j, 0, k + 1," in coreir
    and "avgfilter_derives_the_memory_carried_nonlinear_correspondences" in coreir_evidence
    and "zext_trunc_survives_simplification_exactly" in read("src/arena_simplify.rs")
    and "zext_trunc_and_mask_bridge_congruent_exactly" in read("src/arena_proof.rs")
    and "and_of_literals_evaluates_exactly" in read("src/arena_simplify.rs")
    and "amber-x86-64-restricted-v21" in read("src/cert.rs"),
    "the memory-carried average filter must close through the v21 trusted-base rules - the byte-mask congruence bridge joining the readback byte with the spec mask without rewriting anything, the and-literal folding cascading the peel base case - the first memory-carried nonlinear recurrence with a machine-checked inductive proof anywhere in the project",
)
check(
    "certgen-exact-length-domain-fallback",
    "audit_with_length_domain_fallback" in certgen
    and "spec_derived_contract" in certgen
    and "exact_length_domain" in certgen,
    "certgen must try the stronger universal contract first and use the exact spec domain only as spec-derived generation-side proof search",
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

# --- Finite optimality evidence invariants ------------------------------
check(
    "optproof-spec-fragment-closed",
    "fn validate_spec_fragment" in optproof
    and "closed register-input bitvector fragment" in optproof
    and "memory_content_is_outside_the_register_input_fragment" in optproof
    and "specification variable" in optproof,
    "optimality specifications must be closed pure register-input bitvectors: memory/recurrences or unbound variables make concrete refutations incomplete",
)
check(
    "optproof-concrete-evaluation-strict",
    "missing inputs are errors rather than implicit" in optproof
    and "self.bv.eval(self.root" not in optproof,
    "audit-side concrete specification evaluation must reject missing inputs, never use the development evaluator's implicit-zero behavior",
)
check(
    "optproof-dag-traversal-shared",
    "HashMap<TermId, Ref>" in optproof
    and "HashMap<Ref, u64>" in optproof
    and "work.push((term, true))" in optproof
    and "work.push((node, true))" in optproof,
    "optimality audit traversal must be iterative and memoized: maximal hash-consed sharing must not become exponential occurrence recursion",
)
check(
    "optproof-bitblast-dag-shared",
    "enum Work" in bv
    and "explicit post-order" in bv
    and "fn encode_children" in bv
    and "self.encoded_child" in bv,
    "bit-blasting shared circuit DAGs must use an explicit post-order work stack; call recursion is not an acceptable audit complexity boundary",
)
check(
    "optproof-enumeration-input-bounded",
    "Mixed-radix odometer" in optproof
    and "limit + 1" in optproof
    and "document.refutations.len()" in optproof,
    "lower-cost enumeration must be iterative and bounded by the supplied evidence size so hostile cost parameters cannot force unbounded audit recursion",
)
check(
    "optproof-immediates-declared-and-representable",
    "uses an immediate outside the declared immediates" in optproof
    and "imm32_signext_representable" in optproof
    and "imm8_signext_representable" in optproof,
    "immediate operands must validate against the finite declared set and encode in canonical minimal-length sign-extended forms, or exact byte cost stops being a function of the audited instruction rather than a producer encoding choice",
)
check(
    "optproof-shift-count-below-width",
    "uses a shift count outside the below-64 canonical discipline" in optproof
    and "fn is_shift_form" in optproof
    and "wrapping_shl" in optproof,
    "shift counts must validate strictly below the operand width: hardware masks counts modulo the width, so larger counts are semantically redundant or share encoding bytes with small counts — either way a noncanonical second form the evidence format must reject, and enumeration must skip them to match validation exactly",
)
check(
    "optproof-unary-operand-canonical",
    "is a unary operation with a nonzero operand field" in optproof
    and "fn unary(op: Binop, dst: u8)" in optproof
    and "operand: 0" in optproof,
    "unary instructions must validate their third wire field as exactly zero: an operand-less instruction with a free field would admit two encodings of the same instruction and break evidence canonicality",
)
check(
    "optproof-correctness-cert-canonical",
    "correctness.serialize() != correctness_text" in optproof
    and "canonical serialized form" in optproof,
    "embedded clausal certificates must byte-equal their canonical reserialization so parser leniency cannot become a noncanonical evidence encoding",
)
check(
    "optproof-correctness-formula-recomputed",
    "validate_identical_certificate" in refine
    and "certificate input clauses differ from the recomputed disequality" in refine
    and "validate_program_correctness" in optproof,
    "archived correctness proofs must be checked against the audit-recomputed disequality CNF, never merely parsed as some unsat proof",
)

print()
if failures:
    print(f"selflint: {len(failures)} rule(s) failing")
    sys.exit(1)
print("selflint: all structural invariants hold")
