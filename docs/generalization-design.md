# Generalization design: from built-in stages to user-defined packages

This document maps the path from the current verifier (which embeds
application knowledge in `src/*.rs`) to a verifier that validates packages
written purely in Amber source, specification, and test data. It follows the
sequencing recommended in the 2026-12-06 review and records the concrete
invariants the redesign must preserve.

## What must be preserved

1. **Artifact-first audit.** `audit()` re-derives obligations from the final
   artifact bytes after checking the binding; evidence is verified against
   the artifact, never against the source. The sign-extension incident showed
   why: only the bytes are what the CPU executes.
2. **Independently checkable evidence.** Answers may be found by search or
   external solvers, but acceptance requires evidence a small checker can
   validate; the solver never enters the trusted base.
3. **Model/hardware agreement as an executable check.** Every target runner
   compares real engine execution against the model. The instruction decoder
   is cross-checked against an independent decoder (iced-x86) so encode and
   decode bugs cannot cancel out.
4. **Versioned invalidation.** `model_release` binds proofs and execution
   receipts to the exact model that produced them; format schemas reject
   stale records outright.

## The six language primitives

| primitive | defines | replaces |
|---|---|---|
| Entry | user-named function: ABI, contract, implementation | Role enum values |
| Contract | pre/post conditions, frame, external effects, termination | hardcoded contract ids |
| Layout | byte offsets, sizes, alignment, endianness of state | `up-le88-v1` exact match |
| TargetProfile | ISA, extensions, ABI, loader model, semantics version | Stage profile tables |
| Test | inputs, region initialization, invocation, expected observations | Copy/Copy64/UpStep allowlist |
| Product | public entries, chosen implementations, distribution, required evidence | gate() stage allowlist |

## Verification language (minimal core)

- fixed-width bitvectors, mathematical lengths/indices
- byte arrays with region permissions; frame rule derives preservation
- pre/post conditions; loop invariants with natural-number variants
- call composition: callee contract substitution, clobber discarding

## Migration stages

1. concrete-fix validation (done): sign extension, infra, WideByte, receipts
2. declare entries (done): parse user Entry/Contract syntax; lower to existing
   enumerative verification where lengths are bounded (keeps current engine)
3. symbolic lengths: loop-invariant verification for variable-length code.
   **Stage 3 is designed as inductive verification of the final byte
   sequence plus independently checked evidence** — see the Stage 3 chapter
   below. It is NOT a research prerequisite: loop invariants and natural-number
   measures are established technique; the Amber-specific work is connecting
   them to final-instruction decoding and independent evidence checking.
4. byte-sum and stateful-header packages added without touching src/*.rs
   (done; filters 0/1/2-rows2/3 migrated as packages with mutation-refuting
   acceptance harnesses; multi-entry composition demonstrated by
   examples/compose-demo.amber; entry resolution is package-scoped through
   an explicit verification context)
5. PNG externalization, split into two independent tracks:
   - **5a (in progress, does NOT wait for stage 3):** for the currently
     supported finite length ranges, remove PNG-specific meaning from the
     verifier. The remaining six built-in entries (`png_idat_span` 12..=28,
     `png_zlib_span` 23..=39, `png_zlib2_span` 36..=44,
     `png_zlib_split_span` 36..=51, `png_zlib3_span` 47..=63,
     `png_zlib4_span` 60..=64) are scalar fixed-length implementations
     verified by concrete length enumeration, same as the migrated ones;
     missing DSL surface or instruction models are added entry by entry.
   - **5b (requires stage 3):** practical variable-length, multi-row,
     stateful PNG processing verified through the general mechanism alone.

## Guarantee classification

Every acceptance result is exactly one of these classes — the word
"verified" is never emitted without its class:

| class | meaning |
|---|---|
| bounded | enumerative proof over a finite length domain (current engine) |
| inductive | a single loop-invariant proof covering every permitted length |
| call | caller verified through callee contracts without inline expansion |
| streaming | per-step safety/termination, cross-call progress, and split-independence, reported as three separate properties |

`verified` itself means: for the fixed artifact, contract, TargetProfile and
model version, execution from every entry state satisfying the preconditions
keeps memory permissions and initialization discipline, stays within the
declared effect footprint, and reaches the contract's exit states. The
initial stage-3 release requires termination for every verified entry;
partial correctness would be a separate future guarantee kind. Memory-safety
obligations are generated automatically at decode time for every
load/store/call/return — writing `ensures true` does not erase them. For raw
FFI pointers, validity of the pointed regions remains a caller precondition
and is reported as such; a verified Amber caller must prove it at the call
site. Guarantee reports distinguish: properties proved inside the entry,
preconditions the caller must satisfy, assumptions about OS/loader/ISA
model, and the range confirmed by hardware execution tests.

## Stage 3 design: inductive verification with independent evidence

### Initial scope

| dimension | initial support |
|---|---|
| targets | current x86-64 Linux and core Wasm |
| memory | caller-provided regions; shared read, exclusive write, initialization tracking |
| control | conditionals, single-entry natural loops, direct call, return |
| call graph | acyclic |
| arithmetic | fixed-width bitvectors; linear relations on lengths/indices |
| execution | single thread; code and external memory do not change underneath |

Allocator/free, recursion, indirect branches, shared mutable memory and weak
memory models follow later, each needing lifetime, termination, closure or
interference rules. Executable code remains real instructions; verification
internals may use logical variables, arrays, function contracts and ghost
state.

### Finite syntax for symbolic lengths

The specification distinguishes: `BV<8>`/`BV<32>`/`BV<64>` (wrapping machine
values), `Nat`/`Int` (mathematical lengths, indices, measures), `Region`
(address space, base, length, permissions, initialization), `Memory`
(byte-addressed state), `Snapshot` (verification-time reference to e.g.
entry memory — `old(memory)` is not a runtime copy), `Seq<Byte>` (a memory
range viewed as a sequence). The correspondence between addresses read by
ISA loads and regions referenced by specification views is checked —
otherwise proving facts about the specification array proves nothing about
the actual loads. Machine integers and mathematical integers are never
silently identified: register width, sign/zero extension, address wrap, and
the x86 zeroing of upper halves on 32-bit writes are all part of the
checked correspondence. Checksum arithmetic is modular from the start;
index arithmetic is not.

### Loop proof obligations

For each natural loop the verifier requires an invariant and a
natural-number measure, and generates:

| obligation | content |
|---|---|
| initialization | entry-to-loop-head instructions establish the invariant |
| preservation | one real iteration re-establishes the invariant |
| memory safety | every load/store access range is legal |
| exit | exit-branch-to-final-store/return establishes the postcondition |
| termination | the measure strictly decreases each iteration |
| progress | outside permitted exit states a valid next transition exists |

The last obligation prevents vacuous correctness through states with no
transition (illegal instruction/memory). Fold equations such as F(0)=0 and
F(i+1)=F(i)+zext32(src0[i]) derive from general fold rules — no
algorithm-specific Rust branching per entry.

### Evidence rules (small checker, free generation)

`verify` may use search, LLMs, invariant inference, external solvers.
`audit` re-derives obligations from final bytes plus approved contract and
checks evidence only. Checker rules added beyond the canonical-DAG
structural equality: typing/binding, equality/branching, linear arithmetic,
memory load/store/range-split/initialization/frame, fold empty-unfold,
loop induction with measure, callee contract substitution. Local
assumptions (invariants, branch conditions) are scoped; unproven lemmas and
global axioms are never accepted. LRAT is not a prerequisite: bit-blasted
CNF proofs are a later addition for hard bitvector obligations, and the
obligation-to-CNF reduction is itself checked. The Rust checker, decoder,
ISA semantics, specification language and obligation generation are in the
trusted base; a later hardening path is a Rocq/Lean reference kernel with
soundness proofs, with the Rust/kernel correspondence remaining a separate
problem (the Islaris comparison: Isla+SMT sit in its TCB, so it does not
satisfy Amber's solver-independence requirement either).

### Call composition

Name resolution moves to package-qualified `EntryId` with an immutable
`VerificationContext` (replacing the thread-local transitional mechanism)
before general calls. A call is verified by checking: (1) the final call
target equals the checked callee's real address/function index; (2) caller
establishes callee preconditions; (3) handed-over regions are consistent
with caller-retained permissions; (4) stack, return address, saved
registers, arguments/results follow the ABI; (5) pre-call knowledge about
everything the callee may clobber is discarded — skipping this makes
composition unsound; (6) the callee postcondition and frame prove the
caller continuation. First acceptance example: a wrapper calling the same
custom callee twice, with the real call instruction surviving in the final
artifact and no inline expansion.

### Streaming

Three separate guarantees, never one "streaming support" item:
per-step safety+termination (ranges, initialization, state invariant,
consumed/produced bounds, always returns); cross-call progress (nonzero
input consumption, output production, or well-founded logical-state
advance when resources suffice); split-independence (same input bytes in
different chunkings yield the same concatenated definite output, terminal
logical state, and normalized error positions — not the same per-call
counts). For CRC-style late-error formats, output-initialized vs
output-definite are distinct, and usability of partial output on error is a
library contract decision. Tests feed the engine-returned state into the
next engine call — never oracle-constructed state.

### SIMD and cross-target equality

SIMD follows working scalar induction: full-width access and transform
under `n-i >= width`, verified scalar tail below; discarded lanes still
count in the access-width obligation, and any padding over-read needs
explicit contract permission. Cross-target equality means both
implementations refine one logical contract; what must be equal (output,
status, consumed, produced, public state, external effects) is defined
explicitly, since a loose contract does not imply equal results.

### Test infrastructure and result taxonomy

Variable-length execution support: the custom model's fixed capacity, the
native runner's single writable guard page, and the core-Wasm single-page
memory all generalize. Acceptance compares final artifact on real engine,
instruction model concrete execution, and independent reference
implementation, at lengths 0, 1, 15, 16, 17, 63, 64, 65, 4095, 4096, 4097
and 1 MiB. Negative proof tests cover: truncated backedge evidence,
non-decreasing measure, one-byte-over read/write, swapped callee/link
target, clobbered saved register, stale artifact/contract/model
certificates. An invariant failure at an unreachable state is a
strengthening problem, not a reproducible implementation bug — the two are
never conflated. Results are at least `verified`, `unproved`,
`unsupported`, `invalid_certificate`, `invariant_not_inductive`, `refuted`.

## Stage 3 implementation order

| step | content | completion condition |
|---|---|---|
| B0 | this document: guarantee classes fixed | bounded/inductive/call/streaming distinguished |
| B1 | EntryId, immutable context, typed logic, Region | name collision, variable capture, bad permission splits rejected |
| B2 | CFG and obligation generation from final code | all edges/exits covered; unhandled cycles rejected |
| B3 | `copy_disjoint` | memory safety, frame, termination independently checked for every permitted length |
| B4 | `byte_sum32` | fold and modular sum proved with no algorithm-specific Rust branching |
| B5 | real-call composition | caller proved from callee contract; ABI and clobber checks |
| B6 | stateful step | local termination, cross-call progress, split independence |
| B7 | SIMD / multi-row | fixed-width blocks, tails, row transitions composed by general rules |
| B8 | FFI and distribution Product | final artifact including adapters/startup/external effects |

B3+B4 passing is the Stage 3 core completion. B5/B6 gate general library
use; B7 is reported separately. The first required deliverable: **copy and
sum executing on inputs beyond 64 bytes, checked by one inductive proof,
passing solver-less `audit` plus real-engine and independent-oracle
comparison** — with the existing bounded engine kept intact throughout.
PNG externalization (5a) proceeds in parallel without waiting for this
order.

### Stage 3 core status (166402a): COMPLETE at the proof-engine level

- B1 done: logic.rs (typed Nat/BV terms, capture-avoiding substitution,
  solver-less linear arithmetic with slack introduction and equality
  solving, general fold rules), region.rs (permissions, initialization,
  hypothesis-scoped splits/accesses, disjointness).
- B2 done: x86.rs (fail-closed final-bytes decoder, dominance-based CFG
  with natural-loop classification, all-edges/all-exits coverage,
  rejection of irreducible/multi-latch/mid-instruction/fall-off shapes).
- B3 done: copy_disjoint_full_audit — memory safety, frame, termination
  and exact prefix extension of the memory invariant, solver-less.
- B4 done: full_byte_sum_audit — initialization, preservation with the
  accumulator fold, memory discharge, loop-exit postcondition matching
  all four output bytes, n=0 bypass, solver-less.  No algorithm-specific
  Rust branching anywhere: the machinery is generic over evidence.
- Done since: audit-pipeline wiring (stage3.rs — decode/CFG/obligation
  enumeration/verdict classification over real toolchain-extracted ELF
  bytes); certificates (cert.rs/certcbor.rs — evidence as independent
  deterministic-CBOR data over a hash-consed term arena, bound by
  SHA-256 to exact artifact bytes, contract lock, and model version —
  the format is specified in CDDL in docs/cbor-format.md and the JSON
  wire format is retired — with stale/corrupt/malformed certificates
  rejected as invalid_certificate before any evidence checking); CLI
  entry points (amber-machine audit-cert and inspect, amber-certgen
  generation side, committed examples/byte-sum-certificate.cbor);
  concrete execution of the
  instruction model (concrete.rs — region-checked guard semantics,
  independent of the bounded engine's fixed CAP arrays, faulting on
  one-byte overruns exactly as the guard pages do); linux-runner
  variable-length guarded mappings (small inputs keep the exact original
  three-page layout); negative matrix applicable pre-B5 (truncated
  evidence, non-decreasing measure named in the report, one-byte output
  overrun refuted, wrong invariant not inductive, dropped pointer
  correspondence unproved, stale artifact/contract/model certificates
  invalid); tests/byte_sum_inductive.py acceptance — certificate audit +
  negative binding + twelve boundary lengths 0,1,15,16,17,63,64,65,4095,
  4096,4097,1MiB compared between instruction-model concrete execution
  and independent oracle locally, with the real-engine leg wired into
  the Linux CI job.
- Remaining for the first deliverable: the real-engine leg must pass in
  CI (linux-runner generalization is exercised only there); copy as a
  real packaged artifact (currently a hand-written fragment — the proof
  is complete but the toolchain end-to-end extraction is sum-only);
  callee-swap and clobbered-saved-register negatives are B5-dependent.
  Then B5 real-call composition.

### B5 decomposition (started at 0c66438..)

Call composition is split into independently checkable increments:

- B5.1 done: decoder vocabulary for direct `call rel32` (targets are
  absolute offsets in the whole linked text — cross-entry calls may leave
  the caller's own span, so validating them against callee spans is the
  audit's compositional obligation) plus `mov r64,r64` / `add r64,r64`
  with exact symexec/concrete semantics — the wrapper needs these to
  re-establish argument registers across calls, since callee-saved
  registers remain forbidden (no save/restore sequence exists) and the
  compositional frame must therefore be *register-precise*: the callee
  contract names exactly the registers it clobbers, everything else is
  preserved by the frame rule.  Interim symexec/concrete arms fail
  closed on `call` until B5.2.
- B5.2 next: whole-text audit structure — decode the linked text once,
  slice per-entry CFGs in text coordinates, validate each call target
  against the callee span, then symexec summary semantics at call sites
  (establish preconditions, havoc exactly the callee's clobber set,
  apply the callee memory/frame postcondition).  The atomic call/ret
  abstraction is sound here because rsp is entirely outside the
  observable vocabulary: no instruction may read or write it (writing is
  already impossible as callee-saved; reading is now rejected too, since
  a read would expose the unmodelled rsp decrease across a call), and
  any write to the return-address memory is outside the callee
  footprint, hence unprovable.
- B5.3 done: certificate chains (format v3).  The composition bundle
  carries the caller's span in the whole text plus one nested
  certificate per callee; the audit recursively verifies each callee
  against the exact bytes it occupies in the same text, then DERIVES
  the compositional effect from the callee's verified contract —
  read/write register extents from its regions, the copy effect from
  its output prefixes, every term required to be a bare ABI parameter.
  Effects are established, never claimed; a verified callee is
  substitutable only up to its own contract.  Negative coverage:
  mutated callee byte invalidates even with honest caller rebinding,
  a callee verified against a weaker contract cannot verify the
  caller, self-similar nesting bottoms out at the depth cap.
- B5.4 done: copy2 acceptance — the real linked copy2-chunked artifact
  (straight-line caller, two fixed 32-byte chunks through true call
  relocations) verifies compositionally end-to-end through audit-cert,
  with the corrupted-callee negative and the three-way execution
  comparison (concrete instruction model / oracle / Linux real machine
  at both guard placements) in tests/copy2_acceptance.py, wired into
  the byte-sum-linux CI job.  Toolchain gaps closed for it: mov
  r64,imm32 (REX.W c7 /0) and add r64,r64 in the source language,
  custom entries as package-scoped call targets, and Op::Add64 in the
  machine dataflow engine.

Soundness fixes the compositional path forced, both fail-closed:
- compositional audits discharge arithmetic no-wrap obligations with
  the same ambient region facts as inductive ones
- the Fourier-Motzkin refutation system carries the non-negativity of
  every natural-sorted atom — without it the integer system is strictly
  weaker than the natural one

Known compositional-shape restriction — RESOLVED since c835424.  The
copy effect instantiated at a call site claims destination bytes equal
the source bytes of the INITIAL memory.  The resolution is exact
provenance tracking, in three parts: copy effects whose source extent
exactly matches an in-scope prefix's output extent chain through to the
initial-memory original (byte-equality chaining, no approximation);
result folds whose ranges are covered by copy prefixes relocate to the
initial-memory source range when their step is a positional memory scan
over the caller's memory object - every free use of the index is exactly
the copied byte address, with no numeric or nontrivial-offset use of the
absolute position - and anything unmatched must be proven pristine under
strict provenance — forward disjointness of copy arguments, disjointness from
byte stores, opaque call shadows, copy-prefix writes and positional-map
writes — with arena layouts (`arena + n` structural offsets) making
disjointness linearly decidable.  Single-permission contracts keep the ambient
separation; read-write regions compose under the strict rule.  Chained
copy-through-buffer shapes are inside the checkable composition
(copy_chain / copysum acceptance).

- B5.5 done (4159dbb, 6325935): integer-result composition.  `Insn::Call`
  instantiates the callee's result template with caller actuals instead
  of havocing the result register; callee effects carry the result
  template and ABI parameter mapping, machine-derived from produced
  callee contracts, never annotated.  Interference is conservative:
  caller writes that may touch memory the result reads fail verification
  rather than approximate.  certgen compositional generation generalized:
  callee-keyed input triggers recursive callee validation before any
  certification; the caller certificate binds the whole linked text and
  nested callee certificates.  Commutative bitvector operands are
  canonicalized so congruence is computation-order-independent.
  Acceptance: examples/sumxor.amber, two aggregations combined in the
  caller, independent audit verified; one-byte-short callee evidence
  refused at generation.
- B5.6 done (c835424, 845c8c6): memory-update chaining, user level.
  examples/copysum.amber copies input into a `scratch len` arena then
  sums the scratch; the result fold relocates through the copy prefix,
  so the caller contract speaks of the original input only.  Strict
  provenance composes read-write regions.  Independent audit verified;
  over-long copy invariant refused at generation.
- B5.7 done (8932c0c, 537ee3e): loops calling verified helpers.  The
  inductive driver installs call contracts into loop-head and body
  states through the same shared mechanism as straight-line code — a
  call inside a loop is the same atomic abstraction.  Two shapes pinned:
  rowsum (audit level — per-row integer results congruent to the
  invariant's nested fold; off-by-one and cursor-less negatives refuse)
  and copyloop (user level — byte-at-a-time copy loop, invariant "i
  bytes copied after i iterations").  copyloop needed one new exact
  rule: adjoining composition of copy prefixes contiguous in both
  memories, the shape loop-carried copy invariants take.  Independent
  audit verified through certgen; one-byte-long invariant refused at
  generation.  rowsum's user-level contract awaits a spec-language
  nested fold, a future extension — the audit-level machinery is proven.

Stage 3's call-composition acceptance is complete: result composition,
memory chaining and loop-carried calls all verify end-to-end, each with
generation-time refusal negatives.

- B5.8 done (e036c67, e3a545a): module and multi-package connection.
  Workspace modules declare inline `spec` contracts for custom entries;
  resolution registers them through the same trusted machinery as flat
  custom packages, so a caller in one module composes verified helpers
  from sibling modules exactly as within one file.  Visibility is
  enforced at resolution — a non-`pub` callee is refused before
  linking.  Contract-set generation emits the approved policy for the
  workspace: custom entries with exact specification text, target
  profiles, the workspace seal binding.  Acceptance:
  examples/mathlib-ws composes mathlib::core::sum32 and
  mathlib::words::xor32 inside app::consumer::sumxor; compositional
  certgen through the workspace validates two cross-package callees
  with independent audit, and corrupted callee evidence is refused at
  generation with no certificate emitted.
- B5.9 done (ed68fef): common CLI test declarations for custom
  entries.  Workspace modules declare `test` blocks with corpus files;
  the common `test` command audits the prover proof and runs every case
  through the model, checking results against declared expectations.
  Bounded verification executes custom calls by inlining the callee
  through a continuation stack — register and memory state flow through
  untouched, so the composed artifact verifies with obligations derived
  from the approved policy itself, never annotations.  Acceptance: five
  corpus cases pass through the common CLI; a wrong expectation fails
  with the exact diff.
- B5.10 done (b0c28db, 5100f12): arbitrary C export.  Workspace modules
  declare `export entry as symbol` for whichever registered entries they
  choose; the component linker is parameterized by the export set
  instead of the hardcoded Up ABI (the P2 profile keeps its exact
  byte-stable layout).  Resolution requires a native provider per export
  and rejects duplicate symbols.  The approved export set is release
  policy carried in the contract set; verification of shared and static
  component layouts reproduces artifact bytes against exactly those
  exports.  The `header` command emits C prototypes derived from each
  export's contract ABI.  Acceptance: both library formats verify and
  audit, the generated header compiles into a C client whose results
  agree with an independent oracle end to end (Linux/CI), tampered
  export tables are refused at verification.

Self-review passes after stage 6 removed the test command's
certificate-audit branch (the standard prover-proof path is strictly
stronger once inlining covers custom calls — the certificate path could
certify against a spec text differing from approved policy without
detection), tightened export policy validation against missing entries
and duplicate symbols, and pinned that mutated workspace artifacts
never verify.  Composition remains native-first: wasm implementations
of custom entries verify independently, but cross-entry calls are
modeled for the native target.

Later passes caught two further defects classes.  The component shared
library's SysV hash table was hardcoded for exactly four exports — a
custom library with any other count chained symbol indices past its own
symbol table, so a real dynamic linker could never have resolved the
exports even though byte-reproducing verification passed; the chain now
links exactly the exported symbols (byte-identical for four), the
soname derives from the workspace stage, and the acceptance harness
runs the C client under the real dynamic linker on Linux, the evidence
byte-level audit cannot supply.  And the custom corpus driver validated
case lengths against the arena capacity instead of the entry's contract
bound (tighter contracts would have tested unverified lengths) and
executed previous-buffer entries against silent zeros; cases now must
fit the declared bound and previous-dependent entries are refused
precisely until the corpus shape carries previous data.  The spec
language enforces max_len <= 64 at parse time, so every contract fits
the composite memory arena by construction.

The 0.1 roadmap is complete: users define packages of verified entries
in one contract language, compose them across modules, test them
through the common CLI, and ship them as verified C libraries.


## Current hardcoded knowledge inventory (must all move out)

- contract ids and meanings: source.rs contract_definition()
- role lists per stage: common.rs roles()
- obligation derivation per role: machine.rs derive() including length
  enumeration (PNG_ZLIB_MIN_LEN..=MAX_LEN) and per-role expected output
  expressions in bits.rs/evidence.rs
- instruction gates per role family: native.rs decode()/instruction()
- test drivers: workspace_test.rs plus Python/JS runner branches
- export allowlists: workspace.rs

## The crux: specification expressions for expected behavior

The verification engine compares, for each obligation, the artifact's
*actual* symbolic output expression against an *expected* expression.  Today
every expected expression is built by hand-written Rust in `bits.rs` /
`evidence.rs` using the `Bv` bitvector term algebra:

- atoms referencing input/previous/output bytes at concrete indices
- width-32 arithmetic (add, sub, xor, masked and, logical shifts)
- comparisons (`ult32`, `ule32`) and `select32` for dataflow validation
- truncations/extensions connecting the width-8 and width-32 domains
- folds over the input length (CRC recurrences, filter reconstructions)

The semantic content of a contract *is* a family of such expressions,
indexed by concrete length.  A user-facing specification language therefore
needs exactly the expressive power of this algebra plus bounded iteration:

```
spec byte_sum(output, input, len):
    # output[0..8) = little-endian sum of input[0..len)
    for i in 0..len: acc = acc + zext32(input[i])   # bounded fold
    output[j] = trunc8(acc >> (8*j))  for j in 0..8
    output[j] = 0                     for j in 8..16
    output[j] = output0[j]            for j in 16..64   # frame/preservation
```

Design constraints carried over from the current engine:

1. **Finiteness.**  The DSL evaluates to concrete `Bv` DAGs at each concrete
   length; there is no symbolic-length quantifier in the expression language
   itself.  Symbolic lengths enter only later through loop-invariant
   verification (migration stage 3), never through the expression language.
2. **No user-defined recursion.**  Bounded folds with a declaratively
   visible trip count keep evaluation total and the checker small.
3. **The same canonical DAG.**  Lowering must produce the identical
   canonical form the evidence checker already verifies, so the structural
   equality rule and its documented incompleteness carry over unchanged.
4. **Regions and frame.**  Byte-range assignments double as frame
   declarations; unmentioned output prefixes must be declared preserved or
   zero-filled explicitly, matching the current exact-output discipline.

## What changes in the verifier (and what does not)

| component | change |
|---|---|
| lexer/parser for `.amber` | add `contract` blocks with spec expressions |
| lowering | new: spec expressions -> `Bv` families per length |
| evidence generation | unchanged: consumes `Bv` DAGs as today |
| evidence checker | unchanged: structural equality on canonical DAGs |
| decoders / instruction models | unchanged |
| runners | unchanged initially; oracle derivation later generated from specs |

The instruction allowlist per entry moves from hardcoded role families into
package declarations: each entry names the instruction forms it uses, and
the decoder gates on the declaration rather than on `Role` membership.  This
keeps the minimality property (no instruction is accepted beyond what the
entry declares) while removing the application registry from the verifier.

## Milestone acceptance tests

1. **byte-sum**: variable-length checksum package; proves folds, length
   indexing, cross-target equality; added without touching `src/*.rs`.
2. **stateful header parser**: partial-input state machine with a custom
   Layout; proves user-defined state representations and streaming.

Only after both pass is PNG migrated, as migration stage 5.

## Spec-to-audit contract translation (first slice implemented)

Implemented in `src/spec_audit.rs` and wired into `amber-certgen custom`:
evidence-only input JSONs derive bindings, regions, postconditions and
copy-shape memory facts from the source spec, reproducing the committed
byte-sum and copy-disjoint contracts byte-for-byte.  The symbolic-length
copy range `output[0..len] = input` is the canonical copy declaration;
fixed enumerations still translate for backward compatibility.  The
hand-written contract input remains as the all-or-nothing escape hatch.
The derivation rules below are the implemented behavior.

The usability roadmap item: one contract drives both bounded and inductive
verification, so users never double-manage a surface `spec` and an audit
contract JSON.  Exploration against the committed byte-sum artifacts
established that the audit contract IS a mechanical translation of the spec
for the byte-processing fragment; the derivation rules are:

**ABI and regions.**  `output-input-len` fixes SysV bindings
`rdi=dst, rsi=src, rdx=n` (registers 7/6/2); `input-len` is the
integer-returning `(input,len)` shape, and `output-input-previous-len`
adds the initialized previous-row region.  Input memory is read-only and
initialized over exactly the extent the output rules consume (a scaled
`len*k` copy consumes `len*k` input bytes, plus any declared slack).
Output memory is write-only uninitialized; fixed-position translations
require every byte of the write prefix to have exactly one meaning, with
gaps and overlaps rejected rather than weakened away.  A scratch arena is
read-write uninitialized memory physically rooted at `src+n`; layouts
whose input extent or positive slack overlap that arena are rejected at
spec parse time.

**Expression translation.**  spec expressions map onto audit terms:
`input(i)` becomes `Load8(mem0, addr)` with `addr = src + i` as a natural
term; arithmetic maps onto the wrapping bitvector operators; `len` is the
natural `n` (`Len32` via `NatToBv`).  Index expressions are the affine
fragment with checked arithmetic; overflow, negative scales, and divisors
outside the positive-constant fragment are precise errors.  The surface
width discipline is checked before arena construction: `zext32` consumes
a byte, `trunc8` consumes a width-32 value, arithmetic/comparison/select
operands are width 32, and fold accumulators are width 32 exactly as the
bounded evaluator requires.  Derived terms are closed over the ABI's
contract variables - `acc`, loop-local variables, or memory bases absent
from the ABI cannot become invented ambient inputs.

**The fold domain shift.**  This is the one non-obvious rule.  A fold is
memory-indexing only when its variable occurs as the whole position of an
input read, `input(i)`.  Such a fold iterates an address variable `j`
over `[src+low, src+high)`; because `j = src + i`, that whole-position
occurrence becomes exactly `Load8(mem0, j)`.  If the same variable also
occurs inside composite or non-positional arithmetic, the translation
rejects the shape rather than shifting that arithmetic occurrence by
`src`.  Logical folds (rows, lanes) are unshifted, and resolution is
lexically scoped: same-named nested folds shadow as the surface language
specifies, while the internal memory binder is freshened whenever a
logical binder would otherwise capture it.  Bare value uses of the
iteration variable (`iter32`) do not translate under this correspondence
and are out of the first slice.

**Recurrence names.**  Fold terms carry a recurrence key used for
structural equality, not semantics.  Derivation: the `def` name plus the
accumulator width (`sum` at width 32 gives `sum32`), which reproduces the
committed artifacts exactly.

**Copy shapes.**  An explicit contiguous `output[0..len] = input` rule
translates to memory-prefix facts rather than per-byte equations, because
positional byte obligations cannot match writes inside a symbolic-length
loop.  Fixed enumerations are deliberately not promoted: they remain
per-byte obligations unless the user wrote the explicit copy shape.

**Failure discipline.**  Every unsupported form errors precisely; the
hand-written-contract path (custom evidence input) remains as the escape
hatch, and the derivation never guesses.

## PNG spec-translation migration analysis (2026-12-09)

Exploration of the next spec-to-audit translation step established the
dependency structure for migrating PNG filter semantics into the spec
language.  The ordering below is by intrinsic complexity, simplest first.

**filter1/up is the correct first target**, not avg or paeth: the up
reconstruction `output[k] = input[k] + previous[k]` has no recurrence
(the byte at position k depends only on inputs at position k), no lane
structure, and no selection logic.  avg adds the lane recurrence through
already-written outputs; paeth adds the absolute-difference selection
arithmetic on top.  Migrating up first exercises every piece of the
translation machinery the harder shapes also need, with none of the
recurrence questions.

The required extensions, in dependency order:

1. **output-input-previous-len ABI bindings in spec_audit::derive** -
   mechanical: the Abi variant already exists in the spec language; the
   audit bindings follow the same register discipline as output-input-len
   with the third argument region.

2. **Previous-region reads** - `previous(k)` translates to `Load8(mem0,
   prev + k)` under the same domain shift as input, with the previous
   region declared read-only initialized at length n.  No new Term
   machinery.

3. **Length-dependent write prefixes for map shapes** - the output
   region length becomes n rather than a constant prefix.  The region
   representation already supports this (copy shapes use it); the
   derivation currently rejects non-copy length dependence and must
   instead recognize the map shape.

4. **Generalized memory facts** - THE deep piece.  `MemoryFact` today is
   a pure copy fact (dst/src/len).  The up-filter postcondition is a
   pointwise map: bytes [dst, dst+n) at position k equal
   `trunc8(zext32(input(k)) + zext32(previous(k)))`.  The audit contract
   needs a map-fact variant carrying the per-position expression with
   the position variable bound.  Everything that consumes copy facts -
   provenance chaining, compositional substitution, adjoining
   composition - must either generalize to map facts or explicitly
   restrict to copy-shaped facts with precise errors.  This is surgery
   in the inductive proof engine (proof.rs, region.rs, stage3.rs) and
   should land with the up-filter loop invariant as its first consumer,
   exactly as copy facts landed with copy_disjoint.

5. **No conditional Terms needed for the up shape** - the positional
   select-guards in the current spec drafts
   (`select32(ult32(const32(k), len32), value, output0(k))`) are the
   bounded-enumeration encoding of what a length-prefix map fact says
   structurally.  The spec surface for the inductive path should use
   the ranged-map form (`output[0..len] = trunc8(add32(zext32(input(k)),
   zext32(previous(k))))` with the map variable explicit) rather than
   per-position guarded equations, and the guards compile away.  The
   conditional-expression fragment (select32/ult32 in the Term language)
   is thereby deferred until a shape genuinely needs it - row-edge
   behavior in multi-row filters is the known candidate.

The rowsum nested-fold extension (B5.7's outstanding user-level
contract) is independent of this ordering and smaller: inner fold
ranges depending on the outer iteration variable (`fold(j, 4*k,
4*k+4, ...)`) require the index-term translation to scale-shift outer
fold variables, with no new memory-fact machinery.

## Rowsum end-to-end: the division decision (2026-12-09)

The nested-fold spec-to-audit translation now derives rowsum's two-level
contract structure (recurrences rowsum32/sum32, step variables k/j,
inner range src+4k .. src+4k+4, outer range unshifted 0..n - the shift
applies only to memory-indexing folds, since non-memory folds iterate
logical units).  End-to-end certificate generation for a rowsum package
is blocked on one language-design decision, and the analysis is recorded
so the decision is explicit rather than accidental.

The artifact's length argument is a byte length - bounded evaluation
defines `len` as the input byte count, and the input region length is
derived as len plus the additive slack.  A rowsum fold therefore needs
row count `len/4` as its upper bound.  Two honest paths exist:

1. **Constant division in the Term language** - a NatDiv-by-positive-
   constant variant.  Constant division stays inside linear integer
   arithmetic (it is inverse scaling; divisibility-side conditions are
   dischargeable), so the linear normalization extends without leaving
   the decidable fragment.  The cost is real: a new variant in the
   trusted checker, its normalization rules, and the certificate wire
   format.  The benefit is generality - every strided rowsum-like shape
   (rows of 4, scanlines of bpp*k, tile widths) needs exactly this.

2. **Scaled input-length declaration** - surface syntax declaring the
   input region as scale*len bytes, with len re-interpreted as row
   count.  This avoids the Term extension but breaks the uniform
   len-is-bytes semantics: bounded evaluation, ABI conventions, and
   every existing spec treat len as the byte length.  The inconsistency
   cost is higher than the trusted-base cost of path 1.

Path 1 is the design-conformant direction and is now IMPLEMENTED at the
language and translation level: Term::NatDiv(scale, term) carries floor
division by a positive literal constant, with well-formedness rejecting
zero divisors and non-natural operands.  Linear normalization treats the
quotient as an opaque atom - sound, since the atom key is the structural
term: identical quotients decide equal (the shape contract/evidence
agreement takes), distinct divisors never unify.  The certificate wire format round-trips the variant, the proof-engine term rewrites recurse
into it, and spec_audit translates Index::Div - the rowsum derivation
test exercises the true len/4 row-count shape.  What remains for the
end-to-end rowsum certificate is generation-side only: the package
(spec + assembly implementation in the call-composition layout rowsum's
proven audit machinery uses), the loop evidence, and the harness - no
further trusted-base or translation work.

## The shift-division correspondence gap (2026-12-09, diagnosed)

The rowsum certificate generation reaches the evidence reasoning and
fails initialization for a precisely diagnosed reason - the debug trace
(AMBER_DEBUG_PROOF) shows the callee evidence fully verifies while the
caller fails before its first fact:

```
bound Lt(NatLit(0), NatDiv(4, Var("n", Nat))) => Unknown under []
```

Two compounding gaps, both rooted in the division the strided shape
needs:

1. **shr destroys nat tracking** - symexec executes `shr edx, 2` as a
   bitvector term and the register's natural-number correspondence is
   lost.  The loop-head arrival hypothesis extraction therefore finds
   nothing: the caller's hypotheses are empty (`under []`) where the
   callee's carry the nonzero-test fact.  Without the hypothesis the
   entry bound `0 < len/4` is simply unprovable.

2. **the correspondence itself is nonlinear** - even with hypothesis
   extraction, the needed fact is `BvToNat(BvShr(zext32(len), 2)) =
   NatDiv(4, len)`, true exactly because len fits in 32 bits.  This is a
   bitvector-nat correspondence theorem, not linear arithmetic.

Every implementation variant routes through the same gap: byte-countdown
arithmetic is linear but either non-terminating for non-multiple lengths
(breaking the floor semantics len/4 gives) or re-introduces the
correspondence at the exit reasoning (4i = len does not yield i = len/4
in linear arithmetic); masking with and-imm has the same nonlinear
correspondence.

The design-conformant resolution is a symexec nat-correspondence rule:
executing `shr r32, imm` on a register whose nat value is PROVABLY below
2^32 sets the nat to NatDiv(2^imm, value).  Soundness requires the
in-range premise - for rowsum len <= 64 by the spec length constraint,
so the premise must come from binding-time range information the length
declaration already provides.  This is trusted-base work (symexec is in
the audit path) and lands with the rowsum initialization as its first
consumer and sensitivity tests for out-of-range rejection.

## Rowsum end-to-end: COMPLETE (2026-12-10)

The rowsum nested-fold certificate now generates, audits independently,
and ships with a regression harness (tests/rowsum_certgen.py, five
checks: emission, independent solverless audit, corrupted-measure
refusal, off-by-one-invariant refusal, corrupted-certificate refusal).
The resolution took a different - and strictly stronger - shape than
the diagnosed plan:

1. **Unconditional shift-division correspondence via 64-bit shifts.**
   The 32-bit path needed a range premise (len < 2^32) because the
   truncating shift loses high bits.  A full-width `shr r64, imm` needs
   no premise at all: the tracked natural is the exact value of the
   64-bit register by construction, always below 2^64 by typing, so
   logical shift right by imm is exactly floor division by 2^imm.
   Propagation fires only when the source register already carries an
   exact nat correspondence - it never invents one.  The rowsum artifact
   uses `shr rdx, 2` for its len/4 row count; decode/execute support
   spans x86, symexec, concrete, machine, and the custom vocabulary.

2. **Division axioms in linear decision.**  Every quotient atom
   floor(x/k) injects its defining inequality k*floor(x/k) <= x as a
   hypothesis - exactly what gives the opaque atom meaning, sound
   because the atom really is floor division.  Strided access
   obligations (4i+4 <= n from i < n/4) decide through it.  An
   important negative result informed the shape: naive injection
   regressed trivial bounds because the elimination machinery rewrote
   the length variable away - the axioms only become productive
   together with (3).

3. **Generalized slack elimination.**  The invertible rewriting
   x := low+slack(+1) now fires for division atoms as well as variables,
   using structural subterm replacement (composite atoms cannot use the
   variable substitution channel).  Soundness is the same invertibility
   argument - nothing about the variable case was special.

4. **Generalized equality elimination.**  Exit arithmetic of a strided
   loop is an equality over division atoms (len/4 - (i+1) = 0).  The
   elimination now solves for any unit-coefficient atom - variable or
   quotient - keyed through an atom table so exact original terms
   rebuild and rewrite structurally.  With len/4 := i+1 rewriting the
   postcondition fold, the one-step expansion congruence matches the
   machine-composed accumulator shape exactly.

5. **Left-nested canonical addition.**  Machine cursor arithmetic is
   inherently left-nested ((src+4i)+4); the spec translation now
   reassociates x+(a+b) into (x+a)+b so structural congruence compares
   identical shapes instead of linear-equal-but-different ones.

The audit chain this completes: initialization (1+2), row memory access
inside the strided region (2+3), per-row callee composition, loop-exit
result congruence over a nested fold (4+5) - all solverless, all in the
small trusted base, all regression-pinned.  Every arithmetic extension
is sound-by-invertibility or sound-by-definition; none is a heuristic.

## Up-filter migration: COMPLETE (2026-12-10)

The first PNG filter semantics migrated into the spec language end to
end - exactly in the dependency order this document laid out:

1. output-input-previous-len ABI bindings and previous-region reads had
   landed earlier; this slice added the remaining three pieces.
2. **Ranged-map spec surface**: output[0..len] = map(k, expr) binds the
   position variable exactly like a fold binds its iteration variable -
   textual substitution before lowering, so bounded evaluation validates
   semantics per concrete position.  The per-position guarded equations
   of the PNG spec drafts compile into this form, never the other way
   round; the select32/ult32 conditional fragment stays deferred.
3. **Length-dependent write prefixes**: the map shape's output region
   length is n, derived exactly like the copy shape.
4. **Generalized memory facts**: MapFact carries positional content -
   byte dst+k equals expr with the position variable bound.  The
   design's restriction discipline is STRUCTURAL: MapFact is a parallel
   type rather than a MemoryFact variant, so copy-only machinery
   (provenance chaining, adjoining composition, fold relocation) never
   encounters a map - restriction by type, not by runtime check.  The
   verification rules mirror copy exactly: identical-summary with
   positional congruence, extension by the newest write carrying
   expr[var := len-1], vacuity at provably-zero length.  The position
   variable is a binder local to the content expression.  The audit
   enforces that hygiene explicitly rather than by naming convention:
   crossing substitution shadows a same-named outer iteration variable,
   a binder escaping into its own footprint or ambient hypotheses is
   rejected as malformed rather than given a capture-prone reading, and
   content mentioning the evidence's own iteration variable is invalid
   because the footprint and content would otherwise instantiate that
   variable at different counts.

The end-to-end chain, all solverless in the audit:
examples/up.amber (spec + x86-64 implementation, encoding self-verified)
+ examples/up-evidence.json (hand-written loop invariant with the map
fact) -> certgen validates and emits -> audit-cert independently
verifies: "all obligation classes discharged solver-less".  The
regression harness tests/up_filter_certgen.py pins five checks:
emission, independent audit, corrupted-measure refusal, wrong-positional-
content refusal (the subtraction map never verifies for the additive
loop - content is verified, not shape-checked), corrupted-certificate
refusal.

One design correction surfaced in implementation: the up loop needs no
division or stride arithmetic at all - positions are byte-exact - so
the certificate exercises none of the rowsum arithmetic machinery; the
two shapes are independent validation of the generalized pieces.

## Lane-recurrence foundation: output readback (implemented)

The remaining filters (sub/avg/paeth) read their own already-written
output positions - the lane recurrence.  Two trusted-base pieces are now
in place, each with focused positive tests:

1. **Map-prefix forwarding in load resolution** (symexec read_byte): an
   address provably inside a summarized map prefix forwards the
   positional content with the position variable bound to the exact
   offset (address - dst), never eagerly unfolded further.  This is the
   output readback: a filter reading output(k-bpp) receives exactly the
   content the invariant establishes there.  The forwarding sits behind
   exact store-to-load forwarding and copy-prefix forwarding in the
   newest-first resolution order, and shares their discipline:
   undecidable aliasing is unsupported, never a guess.  Focused test:
   a read at dst+5 inside [dst, dst+n) forwards the content with the
   position bound to (dst+5)-dst exactly.
2. **simplify now iterates to a genuine fixpoint** (implemented): the
   bottom-up pass formerly applied the local rules exactly once per
   node despite the comment promising a fixpoint, so multi-step chains
   like trunc8(zext64(add32)) stuck at intermediate forms depending on
   how the input happened to be wrapped - shape-dependent simplification,
   exactly the brittleness congruence checking cannot afford.  Every
   rule is semantics-preserving so any iteration count is sound; the
   fuel bound guards only against a rewrite cycle.

**Truncation distribution - RESOLVED, landed (2026-12-10)**: the
distribution rewrite plus two companion pieces make width-8 lane
arithmetic congruent with trunc-over-fold evidence shapes, WITHOUT
needing fold-truncation fusion - the width-32 fold stays identically
present inside trunc8 on both sides, so fold identity is exact.  The
companions: trunc-wrapped fold unfolding in congruence (the fold only
ever appears underneath a trunc in lane shapes, so bare-fold unfolding
never fired) and congruence recursion on the simplified forms rather
than the originals (constructor-matched recursion is meaningful only
after the collapse).  byte_sum verifies through the new path;
344/344 green at landing.

**sub is migrated end-to-end (2026-12-10)**: the first lane-recurrence
filter verifies through the production pipeline.  The chain:

- examples/sub.amber: output[0..len] = map(k, trunc8(lane)) where
  def lane = fold(j, 0, k+1, const32(0), add32(acc, zext32(input(j))))
  - the positional content IS the prefix-sum fold, position-dependent
  fold range and all.  The bpp=1 sub machine carries the lane in a
  register (accumulator-style, exactly the byte_sum discipline), so no
  output readback is exercised at bpp=1; the map-prefix forwarding
  remains infrastructure for bpp>1 lanes and memory-readback machines.
- spec_audit derives the map fact exactly: trunc8 of the lane fold,
  low src, high (src+k)+1, recurrence key from the def name.
- The machine invariant carries the width-32 accumulator fold and the
  positional map fact; the extension obligation closes through the
  lane-arithmetic chain - write value collapses to width-8 lane
  addition, the positional content unfolds once inside its trunc, and
  congruence recursion on the simplified forms aligns the accumulator
  fold with the content fold prefix.
- certgen validates and emits; audit-cert independently verifies.  The
  harness tests/sub_filter_certgen.py pins the same five checks as up,
  with the subtraction-fork mutation as the content sensitivity witness.

Two implementation details surfaced, both now regression-pinned:

1. Folds in map position expressions must be named through defs (the
   recurrence key discipline) whose bodies may mention the position
   variable; bounded evaluation expands definition references ahead of
   positional binding exactly as fold-step lowering already did.
2. The derived recurrence key for a def-named fold is the def name
   with a width suffix (lane -> lane32); evidence must use the same
   key for congruence.

The remaining lane chain, in dependency order:

1. **Positional content as a fold**: the lane content at position k is
   a recurrence over positions - content(k) = fold of step over the lane
   prefix - and the existing one-step fold expansion (unfold_step_once)
   is exactly the shape the extension rule needs: the write value at
   position i combines input(i) with the forwarded content(i-1), and the
   positional content expr(i) unfolds once at its upper end into the
   same combination.  No new congruence machinery should be needed, but
   the interaction (fold-shaped expr inside MapFact, congruence through
   the forwarding substitution) is untested and is the central risk.
2. **Row-edge behaviour**: at position 0 the lane read at k-1 falls
   outside every established prefix, so a machine must handle the first
   position specially - peeled initialization (invariant starts at i=1)
   or guarded arithmetic.  Peeling means initialization executes the
   peeled byte before reaching the loop head; the evidence shape is
   heavier but needs no new term fragment.  The conditional/select
   fragment stays deferred until a real shape forces it.
3. **sub first, not avg**: PNG sub (Recon(x) = Filt(x) + Recon(a)) is
   the simplest lane shape - pure addition, no division - and its
   positional content is a width-8 accumulator fold.  avg adds the
   halving division on top; paeth adds selection.  sub is the correct
   first lane consumer.

## avg filter: machine design analysis (2026-12-10)

The avg derivation chain is now open: shr32one translates to BvShr(_, 1)
(the constant-shift form it always was), and the derivation test pins
the shifted lane fold shape.  The spec uses the machine-matching byte
extraction: the lane step is add32(zext32(input(j)),
shr32one(and32(acc, 255))) - and32 isolates exactly the byte the
machine's `and eax, 255` isolates, so machine and evidence share
structure rather than needing a mask/zext-trunc conversion rewrite.
Why and32 rather than zext32(trunc8): they are mathematically identical,
but structural congruence is what the checker compares.

The machine design went through these constraints, empirically probed:

1. The width-32 lane sum input + floor(byte/2) reaches at most 382, so
   the recurrence fundamentally needs byte extraction before halving -
   keeping the lane untruncated is WRONG for PNG semantics (floor of
   the true byte, not of the width-32 intermediate).
2. movzx r32, r8 (register-direct byte extraction) is outside the
   assembler vocabulary; mov byte [rdi], cl likewise (only al stores).
3. and r32, imm8 is therefore the extraction instruction - but it has
   NO decoder/symexec/native support yet.  This is the next bounded
   instruction-vocabulary extension: decoder arm (83 /4 and possibly
   the 25 accumulator form), symexec step producing BvAnd (which
   simplification already understands), native op, assembler form.
4. shr eax, 1 assembles to the d1 short form - the decoder now accepts
   d1 /5 as Shr32/Shr64 with imm 1 (semantically identical to c1
   imm 1), which real assemblers prefer for count-1 shifts.

The machine shape, exactly as analyzed:

  xor eax, eax; test rdx, rdx; jz done
  again: and eax, 255; shr eax, 1; movzx r8d, byte [rsi];
         add eax, r8d; mov byte [rdi], al; inc rsi; inc rdi; dec rdx;
         jnz again
  done: ret

**avg is migrated end-to-end (2026-12-10)**: the certificate validated
and emitted on the first certgen attempt, and audit-cert independently
verifies solver-less.  The machine-matching design paid off exactly as
predicted: no width-collapse was needed anywhere in the extension
congruence - the width-32 fold step compares structurally through the
BvShr/BvAnd positions, and the accumulator fold aligns with the content
fold prefix through the same lane-arithmetic chain sub exercised.  The
harness tests/avg_filter_certgen.py pins the five checks, with the
unshifted-lane mutation as the content sensitivity witness: evidence
claiming the sub recurrence never certifies the halving machine.

Instruction-vocabulary additions, all with exact semantics:

1. Insn::And32Imm (81 /4 id): decoder, symexec step producing BvAnd,
   concrete execution.  The 83 imm8 form was deliberately not decoded
   for the byte-extraction use - it sign-extends, so 0xff would be the
   identity mask; the assembler emits the 81 imm32 form for mask 255.
2. shr d1 /5 one-bit short-form decode for both widths (semantically
   the c1 form with count 1 - real assemblers prefer the short form,
   and the artifact carries it).

The PNG filter migration status: up (positional), sub (lane recurrence
bpp=1), avg (lane recurrence with halving) all verify end-to-end.
paeth remains - absolute-difference selection arithmetic, needing the
conditional/select fragment or a selection-shaped formulation; the
rows2 multi-row shapes and bpp>1 lanes are the other open axes.

## rows2 full-stream migration: architectural gap analysis (2026-12-10)

With up/sub/avg single-row filters migrated, the remaining PNG target is
the rows2 family: the full-stream artifacts (avg-avg-rows2-stream.amber
and kin) are complete PNG file processors - header validation, IHDR/IDAT
CRCs, zlib framing, two scanline rows with filter reconstruction - today
verified by the bounded pipeline over length 60..=64 with per-position
select32/ule32 guard expressions.  Inspection of the avg-avg machine
established what the inductive migration actually requires; the gaps are
architectural, not incremental:

1. **Sequential loop composition in one entry.**  The machine runs the
   IHDR CRC byte loop, then the scanline/IDAT loops, then the deflate
   CRC loop - several independent loops in sequence, each needing its
   own invariant, with the post-state of one feeding the pre-state of
   the next.  Stage 3 today verifies entries with a single loop shape
   (optionally around a call); there is no machinery for sequencing
   multiple invariants through one control-flow graph.  This is the
   largest single gap and it is generation-and-audit-deep: evidence
   must name loop heads in order and the audit must chain them.

2. **Branch merging.**  The machine branches on scanline parity
   (`scan_parity_even`) and rejoins.  Symbolic execution today is
   straight-line plus one back-edge; merging paths at join points with
   distinct-but-mergeable state is a new symexec capability (or the
   machines must be written branch-free, a generation-side constraint
   worth considering first - it trades machine size for verifier
   simplicity, the correct direction for this architecture).

3. **CRC bitwise recurrence congruence.**  The spec encodes each CRC
   byte step as repeat32(8, bit-step) and the machine unrolls exactly
   those 8 bit steps inline (neg/and/shr/xor chains).  Verification
   needs no inner-loop invariant - the bits are straight-line - but
   the congruence must unfold the bounded repeat exactly and compare
   the bitwise chains.  Bounded-repeat unfolding is a mechanical,
   fuel-bounded congruence rule; the risk is DAG size, not soundness.

4. **The conditional fragment becomes mandatory.**  Header validation
   is genuinely conditional dataflow (select32 on byte equalities);
   unlike the positional guards it does not compile away structurally.
   Select32/Ule32 terms in the audit algebra, their congruence rules,
   and their interaction with the linear fragment are trusted-base
   work with focused positive and negative tests.

   Conditional fragment implementation (2026-12-11): the audit logic now
   carries width-checked `BvUlt`, `BvUle`, and `BvSelect` terms.  The
   comparisons materialize numeric zero/one at the operand width; select
   branches share one bitvector width while its condition is nonzero at
   any bitvector width.  The terms are wired through substitution, free
   variables, display, wire encoding, simplification, congruence,
   normalization, empty-fold rewriting, and the bitvector bridge.  The
   spec-surface `ult32`, `ule32`, and `select32` forms translate into
   those exact terms; `signbit32` and `nonzero32` remain precise
   rejections.  This is an additive wire-variant extension inside format
   v4 rather than a format bump: old format-v4 certificates are unchanged,
   and an old checker rejects a certificate using the new variants as
   unknown certificate data instead of silently changing its meaning.

   The stage-3 x86 vocabulary now decodes register-direct `cmp r32,r32`,
   `test r32,r32`, `cmovae`, `cmovnz`, and `cmovs`.  Symbolic state tracks
   ZF as before plus SF result provenance and a CF-clear bitvector term.
   `cmp` constructs CF-clear as exactly `right <=u left`; `test` clears CF;
   arithmetic writers either update the provenance exactly or fail closed
   by making it unknown, and inc/dec preserve CF per the ISA.  A true
   32-bit cmov zero-extends its source, while a false cmov preserves the
   whole 64-bit destination; the symbolic result is therefore
   `select(cond, zext32(src), old_dst64)`.  Focused tests cover the three
   conditions, high-half preservation, unknown-carry rejection, malformed
   select widths, spec translation, and exact decode.

5. **Row-structure lane arithmetic.**  Two scanline rows compose the
   filter lanes across the row boundary: the vertical (up) and lane
   (sub/avg) recurrences telescope into strided folds over a flat
   memory layout - the rowsum division machinery applies, now with
   lane state carried across rows.  bpp>1 lanes (spec-surface design
   for multi-accumulator or strided lane folds) is the independent
   smaller axis sharing the peeled-initialization machinery.

A profitable decomposition order, simplest-consuming-first: (a) CRC
inductive verification as a standalone shape - one byte loop, no
branches, exercises repeat unfolding - (b) branch-free machine design
study for the stream shape, (c) sequential-loop composition machinery,
(d) the conditional fragment, (e) full rows2 migration.  The bpp>1
single-row lane shapes can proceed in parallel on the spec-surface
axis and are the first real consumer of map-prefix forwarding.

Progress on the bpp>1 axis: the strided lane spec shape IS surface-
expressible today - `fold(m, 0, k/bpp + 1, const32(0), add32(acc,
zext32(input(k - m*bpp))))` telescopes output[k] = input[k] +
output[k-bpp] exactly, edge positions included - and exposing it
immediately surfaced a derivation FIDELITY bug, now fixed: the
memory-indexing classification fired on ANY memory-index mention of
the fold variable, but the src shift is exact only when the variable
IS a byte position (the whole-index use).  A stride count m lives in
logical units; shifting it rewrote scaled index arithmetic to
(src + m)-scaled forms - a different value than the spec declares.
The classification now requires whole-index use; composite-only uses
translate logically, which is faithful for every usage (positions map
to addresses at the read: input(p) is Load8(src + p)).  The same fix
corrects affine composite shapes input(i + 7) - previously off by an
entire src under the memory classification.  Both directions are
pinned by focused tests.  Note the pre-fix verified contracts never
contained such shapes: the certgen examples all use whole-index
positions, and the composite shapes live only in legacy stream
examples outside the spec-derivation path - so no issued certificate
carried a mis-translated contract.  Remaining bpp>1 work, dependency
order: (1) RESOLVED - the spec indexes edge-forward:
input(k - (k/bpp)*bpp + m*bpp) derives faithfully (pinned test), the
upper-end unfold peels exactly input(k) since edge + (k/bpp)*bpp = k,
and the remainder fold is lane(k-bpp) up to index arithmetic - no
reversed-unfold rule needed.  The backward-indexed shape would unfold
at the edge end and force re-association through the sum, so
edge-forward is the load-bearing spec design choice.  (2) peeled
machine shape copying the first bpp positions straight-line,
invariant whose iteration count starts at bpp; (3) the readback write
output[k] = input[k] + forward(output[k-bpp]) - the first real
consumer of map-prefix forwarding.

The verification-side arithmetic the edge-forward join requires, all
inside the existing division-atom discipline: edge(k-bpp) = edge(k)
because (k-bpp)/bpp = k/bpp - 1 exactly for positive strides, and the
unfolded remainder bound k/bpp = (k-bpp)/bpp + 1 is the same identity.
RESOLVED, same day: the floor-shift rewrite
floor((x - s*c)/s) = floor(x/s) - c is exact for the logic's partial
natural subtraction: for positive stride the two sides are defined on
exactly the same domain (x >= s*c iff floor(x/s) >= c), provided the
subtraction is a positive multiple of the stride.  It now fires in
simplify - which required
extending the bottom-up pass to descend into Nat arithmetic nodes at
all, a pre-existing gap.  Both join identities - (k-4)/4 + 1 = k/4
and edge(k-4) = edge(k) - now decide exactly under the readback
positivity hypothesis k >= 4, pinned by focused tests.  The discharge
audit they forced closed a real soundness gap in the arithmetic
decision boundary: linear normalization treats natural subtraction as
integer subtraction, but before the fix the unguarded equality
(x-1)+1 = x decided True with no hypothesis even though the
subtraction is meaningless at x = 0.  `NatCmp::decide_under` now
collects every natural subtraction in the compared terms and requires
the guard subtrahend <= minuend to decide True first; guards recurse
structurally into nested subtractions, and an undischarged guard is
Unknown in BOTH directions (neither equality nor refutation is
meaningful otherwise).  The raw `LinearForm::equal` remains exactly
that - a raw normalization - with its contract documented.  This is
systematic rather than ad hoc: every machine/invariant use of a
natural term reaches the arithmetic boundary for equality,
membership, access-legality, measure or fold-range reasoning, so its
subtractions are guarded at the point of use; invariant hypotheses
themselves are re-proven at arrivals, never merely assumed.  The
semantics is pinned explicitly: natural subtraction is exact and
partial, never saturating (monus).  Consequently an established
hypothesis containing a subtraction carries the subtraction's
definedness with it, so integer-linear use of that hypothesis is
sound; an unguarded subtraction in the query remains undecided.

The lane guards need one further exact division fact: k >= 4 implies
floor(k/4) >= 1.  The decision procedure previously injected only the
lower quotient axiom k*floor(x/k) <= x; floor division is the
conjunction of that with the strict upper bound
x < k*(floor(x/k)+1).  Both bounds are now injected for every
quotient atom.  The consequence is the right decision shape for the
lane identities: with no positivity hypothesis they are Unknown (the
subtraction k/4 - 1 is not meaningful at small k), and under k >= 4
they are True.  Focused tests pin both the positive and negative
subtraction-guard discipline; byte_sum, certgen_custom, sub and crc32
acceptance harnesses all remain green.

Length-domain contracts, same day: the peeled machine shape exposed a
contract fidelity gap that had been invisible because every certified
machine so far is correct for every natural length.  A bpp>1 lane is not:
the straight-line edge peel writes positions 0..bpp-1, so the symbolic
proof needs len >= bpp (or a more expressive empty-or-large disjunction).
The audit contract therefore now carries an optional explicit
`length_domain` (contract version 2): min/max bounds plus stepped domains
characterized exactly in the linear-with-division fragment as
len = min + step*floor((len-min)/step).  Domain-free contracts remain
byte-identical version 1; domain-carrying contracts must use version 2 so
an older checker rejects them rather than silently dropping assumptions.
The stage-3 audit threads the domain as ambient hypotheses through
initialization, preservation, exits, bypasses, memory safety, arithmetic
obligations and loop-free compositional paths - they are caller-domain
facts, not evidence obligations.  Spec derivation emits the domain exactly
when the symbolic proof may depend on it (nonzero minimum or nontrivial
step); a length-0-based unit-step machine that proves the stronger
universal statement keeps the stronger contract.  Finite maxima are
proof-search dependent rather than syntactic: certgen first tries the
universal-natural statement and retries with the exact declared min/max/
step domain only when that stronger audit fails.  The narrow forward
counter is the canonical consumer - its low-width increment cannot be a
mathematical natural correspondence once the counter wraps, while the
declared small length domain makes the no-overflow guard exact.  The
bpp>1 peel needs no divisibility at all: positions k >= bpp satisfy the
edge recurrence for every length, so len >= bpp suffices.  Focused tests
pin both the derived domain and the discharge of the strided floor-shift
guard from len >= 4.

The first readback probe then isolated the remaining verifier gap precisely.
The width half already holds: trunc8(zext32(input) +32 zext32(trunc8(lane)))
is congruent to trunc8(zext32(input) +32 lane), pinned as a modular-arithmetic
test.  The full positional join does not yet close because map-prefix
forwarding substitutes the RAW natural position `(dst + (i-4)) - dst` through
the entire lane fold.  That position is linearly equal to `i-4` under the
readback guard, but the unreduced dst-cancellation noise is duplicated into
every quotient and memory index inside the fold, so structural congruence
cannot align the unfolded recurrence even though each nat position is in the
decidable fragment.  The next trusted-core piece is therefore hypothesis-
directed natural-position normalization at the map-forwarding boundary:
produce the guarded canonical position before substitution, rather than
teaching fold congruence to see through copies of the same arithmetic noise.
This is a normalization/computation problem, not a missing solver.

Progress on (a), same day: repeat32 now translates by substitution
unrolling (concrete parse-bounded counts expand into nested rounds at
term level, with the eval shadowing discipline: acc inside the repeat
body is the round accumulator, so outer fold accumulators survive only
in the init position; bodies containing nested folds are rejected
because substitution would capture).  neg r32 joined the audit
vocabulary - exactly BvSub(0, x), bit-identical to the sub32(const32(0),
x) translation, so the CRC mask idiom and(neg(x & 1), poly) compares
machine-matching.  And the derivation probe established fixed-position
outputs are ALREADY inside the translation slice: the CRC spec shape
(length fold, final xor, per-byte truncation at constant positions)
derives its positional postcondition today - the standalone CRC machine
needs no new derivation machinery, only the machine, the evidence, and
the bitwise congruence doing its structural work.

Progress on (a), completed: the standalone CRC32 package now certifies
and audits VERIFIED solverlessly end-to-end (spec with repeat32-unrolled
bit steps, 8-round unrolled machine loop, hand-written fold invariant).
The verification exposed and closed three deep infrastructure gaps,
each sound in isolation and composable:

1. **Term sharing and memoized simplification.**  The unrolled bitwise
   chain is a DAG - each round's mask references the round accumulator
   twice - and the naive tree traversal was exponential in the unroll
   depth (step 24 of 50 cost seconds; later steps did not finish).  The
   core term representation now shares subterms by reference-counted
   pointer, and one simplification pass memoizes on pointer identity:
   shared subterms simplify exactly once per pass, linear-in-dag instead
   of exponential-in-depth.  Pointer keys are valid because the pass
   inputs outlive it; the memo drops with the pass.  Commutative operand
   ordering keys are memoized structural hashes for the same reason -
   the per-node subtree stringify was quadratic in the first place.
   Full-machine symbolic execution of all 50 CRC steps now completes in
   tens of milliseconds.

2. **Linear-form ordering and hypothesis-equality rewriting.**  The
   commutative canonicalization orders operands by structural hash, and
   arithmetic-congruent-but-structurally-different naturals embedded in
   the bitwise chains (fold bounds, load addresses, the unfolded
   high-1 substitutions) cascaded into divergent operand orders - the
   exact same bits arranged differently on the two sides, unmatchable by
   constructor-wise recursion.  Two mechanisms close this, at different
   levels: natural subterms hash by their LINEAR FORM (exact for the
   decidable fragment), so arithmetic congruence representation
   coincides inside ordering; and the exit comparison rewrites both
   sides under the path's hypothesis equalities before comparing - the
   machine accumulator is phrased in the loop counter i, the
   postcondition fold in the length n, and only the exit equality
   n = i+1 joins them.  The rewriting is the same lossless linear
   algebra the decision procedure already used internally, lifted to
   term level; sound because the equality holds on the path.

3. **Two-phase congruence with raw-form matching.**  Truncation
   distribution (needed for the width-8 lane arithmetic of sub/avg) is
   actively harmful to width-matched bitwise chains: the output byte
   compares trunc8 of a width-32 chain against trunc8 of a width-32
   fold, and distributing the trunc inward blocks at shift positions
   (trunc does not commute with logical shift right - bit w-1 differs),
   leaving differently-collapsed shapes no recursion navigates.  The
   congruence now tries constructor-matched recursion on the RAW forms
   before the normalized forms: the trunc-trunc case recurses into the
   width-32 positions, where machine-matching design makes the chain
   and the one-step fold expansion bit-identical in shape.  The output
   comparison additionally refrains from pre-simplifying write values
   (the congruence normalizes internally when the collapsed forms are
   the matching ones), and a trunc-of-zext collapse - the low bits of a
   zero-extension are exactly the low bits of the extended value, an
   exact bit-level identity - strips the register-file width wrappers
   without touching anything else.

The negative space is pinned by the harness: the wrong polynomial
(CRC-32C's 2197175160 in place of the reflected 3988292384) refuses at
generation - bitwise content is verified, never shape-checked.


## rows2 branch-free machine design: parity merge eliminated (2026-12-10)

The branch study is now conclusive.  Mechanically classifying every x86
control-transfer target in all sixteen `*-rows2-stream.amber`
implementations gives the same shape: backward targets are exactly the
natural loop heads (`adler`, the row loops, `row1_filter_ptr`, `zero`,
and family-specific row cursor/copy heads); forward targets are exactly
their loop-exit blocks plus one additional merge, `scan_parity_even`.
There is no other join-point merging problem in the rows2 machines.

That sole non-loop merge is not architecturally necessary.  It exists
only to materialize `r11 = 1` when the scanline count is even and
`r11 = 0` when odd.  The branch-free shape is the exact bit inverse:

```text
mov rcx, r8
and ecx, 1
mov r11d, 1
xor r11d, ecx
```

so `r11d = 1 xor (r8d & 1)`.  Every instruction is already inside the
supported exact x86 vocabulary.  A focused symbolic-execution test pins
the zero-extended bitvector meaning; no select/cmov/conditional term is
needed for this piece.  All sixteen rows2 x86 implementations now use
this branch-free shape; `scan_parity_even` no longer exists, and the
approved contract-set native forms were mechanically re-derived.  The
filter2 acceptance harness verifies both targets, native/wasm/model/
oracle execution agreement, and mutation refutation against the
branchless shape.  Therefore rows2 need not build general join-point
state merging for the parity branch.  Branch merging remains useful
future infrastructure, but it is no longer on the critical path.  The
next rows2 dependency is evidence for its sequential loops.

Sequential composition now has its first endpoint-exact checker primitive:
paths between different loop heads are classified as directional
`Transition { from, to }` edges, distinct from preservation of either
loop.  The established single-loop `PathKind` is unchanged.  A minimal
two-loop machine fixture pins the distinction: `head1→head2` is the edge
that must close loop 1 and initialize loop 2, while `head2→head1` is
never guessed as a backwards composition.  The remaining composition work
is to carry per-loop evidence across exactly those transitions.  The
binding rule is now fixed as well: an ordered evidence bundle corresponds
to loop heads in program order, `usize::MAX` resolves to the head at that
position, and any concrete head must match exactly.  Resolution returns a
head-keyed map, so a transition can select source and destination
invariants without order guessing.  The audit driver is now organized
around that map: every loop-cut path is classified endpoint-exactly,
preservation and termination are checked per loop, entry initialization
uses a fresh entry state, and a transition executes from the source
invariant then must establish the destination invariant at iteration
zero.  Final exits and bypasses share the same contract-goal checks as
before.  Multi-loop evidence plumbing is now wired end to end.  `EntryAudit`
carries the first bundle plus ordered `additional_evidence`; certificate
format 4 carries the same ordered tail as optional wire evidence, with
empty tails omitted so single-loop certificates keep their compact shape.
Custom certgen input accepts the same field.  Format 4 is a deliberate
version bump, and the committed example certificates were reissued.

The rows2 specification then exposed a representation-scalability problem
rather than a logical one: its validity chain is a deep DAG reused by every
output byte.  Transparent tree expansion duplicated that DAG until the
wire probe was hundreds of megabytes.  Spec derivation now memoizes only
context-independent top-level definition references; expansion inside
fold/map binders remains context-sensitive and uncached.  The rows2 output
contract is a small shared DAG internally (17 outputs, about 1.6k nodes).
Certificate format 5 makes the wire form hybrid: terms whose tree-expanded
size stays within the small bound keep the original tree JSON shape, while
larger shared terms serialize as a topological child-index DAG.  Decoding
enforces nonempty nodes, in-bounds roots, strictly prior child references,
and the same local sort discipline as the tree form.  This is a transparent
representation change, not a new logical constructor, so contract versions
are unchanged; older checkers reject the unknown wire variant fail-closed.
The rows2 probe contracts shrink from roughly 540 MB tree-expanded JSON to
about 1.07 MB, and committed example certificates were reissued as format 5.

For the filter2 vertical slice, the row-copy loops are now removed rather than
proved as symbolic-length maps.  Width is bounded to 1..3 by the length domain,
so the six possibly nonzero output bytes are constructed straight-line with the
same nested unsigned-select shape the spec already declares.  The one dynamic
row1 source address is `input+49+k-width`; the machine computes its base once
as a full-width pointer subtraction.  That required adding exact register-direct
`sub r64, r64` to the artifact decoder, concrete executor, native model, and
symbolic executor.  Its natural correspondence is the full-width difference
under an explicit no-underflow obligation; no 32-bit fit condition applies.
Zero-extension of a bitvector select condition also canonicalizes away, since
zero-extension exactly preserves zeroness.  The resulting filter2 machine is
4088 bytes, decodes completely, and has only three natural loops: IHDR CRC,
data CRC, and Adler accumulation.  The acceptance harness remains green on both
targets, native/wasm/model/oracle execution agreement, and mutation refutation.
This is a semantics-preserving implementation simplification, not an audit
shortcut: every byte of the straight-line select construction remains in the
decoded artifact and must still match the derived postcondition exactly.

The first real composition fixture is two independent count-down loops.
Its proof exposed the load-bearing rule of sequential composition: every
piece of state needed later must be framed explicitly in the source loop
invariant.  The first invariant must carry `rcx=m` for the second loop's
entry counter, and both invariants must carry `eax=0` for the final
register result.  These are not verifier gaps - the assume side of a loop
intentionally forgets all non-invariant state.  The focused test verifies
the composition, rejects a destination invariant over the wrong parameter,
and rejects omission of the cross-loop frame fact.

Correlated sequential loops expose a second structural fact: path
enumeration can contain impossible combinations, such as bypassing the
first count-down loop because `n = 0` and then entering the second loop
because `0 < n`.  These paths are not evidence failures.  The audit now
skips a path only when one hypothesis is decidably false under the other
hypotheses in the solverless linear fragment.  This is deliberately
partial - a missed contradiction simply retains the conservative proof
obligation - but every skip is sound, because the remaining hypotheses
exactly imply the negation of the skipped hypothesis.

The first end-to-end sequential-loop package is `examples/twoloop.amber`.
It is intentionally data-trivial (a constant zero result) so the
certificate isolates control-flow composition: two count-down loops over
the same ABI length, ordered format-4 evidence, source-loop framing of
the length register, exact transition initialization, independent
termination measures, independent audit, and negative tests for missing
frames/evidence, wrong heads, corrupted measures, and corrupted
certificates.

## Write-chain map extension: peeled initialization (implemented)

The bpp>1 lane shapes (sub/paeth read output[k-bpp]; the first bpp
positions have no prior lane byte, PNG semantics treat them as zero) need
peeled initialization: straight-line code ahead of the lane loop writes
the edge positions one at a time, THEN the loop carries the lanes.  The
map extension rule needed a third base: the planted-prefix scan assumes
a summary already in scope (the loop case), but at initialization nothing
is in scope yet.

The write-chain rule walks the writes backwards from the newest: each
must carry exactly the positional content at exactly the next position
down, terminating at the vacuous length-zero base.  Termination is
structural on the write list - every recursion consumes one write - so
the rule never loops on symbolic lengths.  Every step requires an EXACT
positional equality and content congruence; a gap, a corruption, or an
intervening unrelated write ends the chain in Unknown, never in a wrong
True.  The focused test pins the three shapes: three chained writes prove
length 3 from scratch, the chain never skips the newest write, and one
corrupted byte anywhere breaks it.

This is the last verifier mechanism the bpp>1 lane migration needs; the
remaining work is generation-side: the peeled machine shape, evidence
whose iteration count starts at bpp, and the row-edge spec surface.

## bpp=4 strided lane verification: completed (2026-12-10)

The first bpp>1 lane package, `examples/sub4.amber` with
`examples/sub4-evidence.json`, now certifies and independently audits
`Verified` solverlessly.  The spec is edge-forward:
`lane(k) = fold(m, 0, k/4+1, 0, acc + zext32(input(k - 4*(k/4) + 4*m)))`,
so the upper-end unfold peels exactly `input(k)` and the remainder is the
lane four bytes earlier.  The machine peels the first four output bytes
straight-line and then executes the memory-readback recurrence
`output[i+4] = input[i+4] + output[i]`.  The peel deliberately reads all
four input bytes into registers before any output store: interleaving
loads and stores makes later input loads alias the newer output writes,
correctly unsupported in the exact memory model.  The length-domain
contract (`4..=64`, version 2) supplies `len >= 4`; no divisibility
assumption is needed.

Four trusted-base pieces were needed beyond the write-chain base rule:

1. **Literal natural folding and fold/load descent.**  Simplification now
   evaluates literal addition, scaling and division exactly, and literal
   subtraction exactly when the mathematical difference exists.  A
   negative literal subtraction remains the same partial term rather than
   silently saturating.  The bottom-up pass also descends into `Load8`
   addresses and fold bounds/init/step bodies.  Without this, the peeled
   edge positions never reduced `floor(((0+4)-1)/4)` to zero, so even the
   one-element edge fold could not unfold.
2. **Deep hypothesis-directed natural normalization.**  The existing
   exact `normalize_nat_under` boundary rule is now available bottom-up
   as `normalize_nats_under`.  It canonicalizes linear position noise such
   as `((i+1)+4)-1` before the floor-shift rewrite, enabling
   `floor((i+4)/4) = floor(i/4)+1`.  Every candidate is still adopted only
   after semantic equality - including subtraction guards - decides True
   under the hypotheses.  Fold step bodies are normalized with any
   hypothesis mentioning the bound natural index excluded, so an outer
   equality cannot capture a recurrence binder.
3. **Equality rewriting is part of congruence.**  The term-level exact
   linear equality rewriting previously applied only to byte-level exit
   comparisons is now applied to both sides inside `terms_congruent_under`.
   This joins the machine's iteration-counter phrasing with the contract's
   length phrasing on loop exit (`n = i+5` for sub4), including inside the
   positional lane fold.  Inequalities remain assumptions for the decision
   procedure, never rewrite rules.  Equality rewriting and deep natural
   normalization are boundary operations: they run once when a comparison
   is entered, not again at every constructor recursion.  Only arithmetic
   manufactured by a fold unfolding is re-prepared before re-entry; this
   preserves the joined basis without the quadratic repeated traversal
   that made the wide CRC chains impractical.  Deep normalization itself
   is pointer-memoized over the shared term DAG; the unrolled bitwise
   chains are DAGs, and tree recursion would revisit shared rounds
   exponentially.  Memo contexts are split whenever a fold binder filters
   an outer hypothesis, preserving the capture discipline exactly.  The
   normalized fallback is division-directed: chains with no `NatDiv` cannot
   benefit from the floor/edge joins and keep the raw wide-bitwise fast
   path.  This affects only completeness heuristics; every normalization
   actually applied is still proved exactly under the hypotheses.
4. **Dynamic write-before-read provenance.**  Static region initialization
   cannot express lane readback: the output is uninitialized at entry, but
   positions read by the machine have already been written.  Load
   resolution therefore records whether a byte was proven to come from the
   execution's own writes, either directly or inductively through a copy or
   map summary.  Access checking treats only those reads as
   write-before-read inside a writable region; fallthrough reads of initial
   memory still require ordinary read permission and an initialized region.
   This does not permit inspecting arbitrary uninitialized output memory.

The regression harness `tests/sub4_filter_certgen.py` pins the positive
certificate and independent audit, the version-2 length-domain map
contract, refusal of a corrupted measure, refusal of a wrong lane stride
(positional content is verified rather than shape-checked), refusal of a
semantically dead but uninitialized output read, and refusal of a
corrupted certificate by the independent checker.  The harness is wired
into the CI byte-family leg.

## Machine-matching canonicalization repair (2026-12-10)

The first bpp=4 implementation exposed a CRC32 performance regression.
Two exactness-preserving canonicalization rules now keep the wide bitwise
fast path intact:

1. Simplification descends into fold bounds and initial values, but not
   into a still-bound fold step body.  Evidence and machine code are
   deliberately written in machine-matching raw form; canonicalizing the
   body under the binder destroys that alignment without adding power.
   Once the recurrence is unfolded, the exposed step body is simplified
   as an ordinary term.  Congruence can still compare open fold steps
   explicitly when comparing two recurrences.
2. Commutative operand ordering is constructor-first, with the structural
   hash only as a same-constructor tiebreak.  CRC rounds pair a shift with
   a mask; content-dependent ordering allowed that pair to alternate
   `(Shr, And)` and `(And, Shr)` from round to round as the mask DAG grew.
   Constructor rank gives one stable order while reordering remains
   semantics-preserving because the operators are commutative.  Focused
   tests pin both the stable shift/mask order and preservation of the raw
   bound fold step.

With those rules the CRC32 certificate again generates and audits, but
the remaining 113-second generation cost exposed the final orientation
gap: congruence itself now understands that addition, xor and conjunction
are commutative.  It may try both operand pairings, preferring the one
whose immediate constructors already agree so positive machine-matching
searches do not pay for the doomed orientation.  Subtraction remains
ordered.  This is exact - bitvector addition/xor/and are commutative in
every width - and a focused test pins both the nested CRC shift/mask join
and rejection of the wrong polynomial.  CRC32 generation drops to 31
seconds and independent audit to 29 seconds on the Windows development
host.

## Conditional-chain scaling and the rows2 evidence frontier (2026-12-11)

The branchless `filter2_rows2_stream` audit exposed three scaling and
exactness questions beyond the crc32 shapes, answered without weakening
any check:

1. Fold congruence is alpha-invariant and recurrence-key insensitive.
   Binder spellings and definition names carry no semantics - the
   low/high/init/step fields fully determine a fold.  The nested Adler
   recurrence (`b_fin` stepping through `aj` while the machine
   accumulator matches `a_fin`) is the load-bearing case: same range,
   same initial value, alpha-equivalent steps, different keys.  The
   inverse refolding rule is correspondingly stricter than key matching:
   it requires the accumulator's step body to be alpha-equivalent to the
   recognized step, and it extends a half-open range only when the
   accumulator endpoint is provably ordered (`low <= high`).  The
   byte-consumed address template instantiates its step variable through
   sorted capture-avoiding substitution, including inside nested folds;
   uninstantiated nested addresses are not a next-step shape.  Unfolding
   alpha-renames binders before substitution so range-bound variables
   cannot be captured.
2. Truncation distributes over select exactly: the choice is made on
   the untruncated condition, so truncating the result equals selecting
   among the truncated branches.  Machine cmovs build width-64 selects
   whose low32 projection is the spec's width-32 validity chain; only
   this homomorphism exposes it.  The same narrowing discipline as the
   ring operations prevents oscillation.
3. Write-log provenance is region-indexed.  Distinct contract regions
   are disjoint allocations - the ambient domain condition copy
   provenance already relies on - so a write provably inside one region
   cannot alias a read provably inside another.  Region membership is
   decided once per store and once per load rather than by
   per-(load, write) linear arithmetic; rows2's validation paths needed
   millions of decisions before the indexing, thousands after.

The remaining frontier is structural, not semantic.  At the first
inter-loop transition the machine and spec validity chains already agree
in shape exactly: 109 nested selects, 55 unsigned-less-than and 55
unsigned-less-equal comparisons on each side.  The divergence is purely
in natural arithmetic inside memory indices: machine cursors count in
unit increment/decrement steps (`(src+33)+1)+1)...`, `(n-45)-1)-1).../2`)
while spec arithmetic phrases the same positions as constant offsets
(`src+49`, `n/2-29`).  Two exact canonicalizations close the join:
literate natural add/sub chain flattening (guards are invariant since
`(x-a)-b` is meaningful exactly when `x-(a+b)` is) and the pre-existing
floor-division distribution `floor((x - stride*c)/stride) = floor(x/stride) - c`
which fires once the chain is flattened.  Congruence itself carries a
fuel budget; exhaustion is inconclusive, never wrong, since congruence
is a positive-only proof device.

## Rows2 frontier after congruence memoization (2026-12-11, precise)

With pointer-pair memoized congruence and memoized empty-fold rewriting,
`filter2_rows2_stream` certgen runs to completion in about a minute.
Exactly one proof fact remains unproven; everything else passes:

- Preservation of the crc2 (head 3) and adler (head 5) invariants,
  including the reg11 validity chains: congruent.
- Loop-exit paths, all natural register facts, bounds, measures: decided.
- FAILING: Transition { from: 3, to: 5 } (crc2-exit to adler-head)
  initialization of bv fact reg11 - the 109-deep nested-select validity
  chain.

Token-level diff of the failing pair (actual 126558 tokens vs expected
3658): the chains are IDENTICAL for their first 2333 tokens and the
select/comparison skeletons match exactly (109 selects, 55 ult, 55 ule
on each side).  Two structural divergences remain:

1. CRC trailer comparison links: the machine side carries the crc
   recurrence as a bitwise-unrolled chain (`3988292384 & (0 - (1 & ...`,
   the branchless low-bit CRC round nested per bit) while the spec side
   carries `trunc(dcrc_fin32(mem0, 0, n-41))` - the folded recurrence.
   This is where the 34x size ratio comes from: the unrolled chain is
   replicated across the trailer comparison links in the tree
   representation.  `fold_congruent` never fires here because it only
   handles TOP-LEVEL folds (the chain head is a select); the deep
   one-sided fold unfolding inside congruence_deep is the mechanism that
   must join these positions, and it currently does not.  Open questions
   for the next step, in order of likelihood: (a) whether the transition
   start state seeds the crc register with the invariant's fold term or
   re-executes the final loop iteration and wraps it in one more bitwise
   round level, (b) whether unfold_step_once's high-bound substitution
   instantiates the exit count correctly (c vs n-41), (c) whether
   prepare_unfolded's natural normalization scrambles the bitwise step
   structure before the recursive match, (d) fuel.
2. Scanline-length comparisons: machine compares trunc32(entry_r8)
   directly while the spec builds the same value as BV32 arithmetic
   (11 + (nat2bv(n) - 56)).  Six occurrences - minor in size but the
   same class of problem: bitvector values whose natural correspondences
   are pinned by the invariant's nat facts need a bridge rewriting
   bitvector register leaves to nat2bv of their correspondence (or the
   inverse) before structural congruence.  Only six positions, so a
   targeted canonicalization suffices once the CRC fold join lands.

Important caveat: semantically, at the adler head r8 carries n-56 while
the scanline length is n-45 - the divergence positions may involve
DIFFERENT machine values than first assumed, and the comparison contexts
(byte positions, operand order) must be read link-by-link before
concluding any single rewrite suffices.  The evidence generator is
untrusted input: if a link is semantically inconsistent rather than
representationally divergent, the fix belongs in evidencegen, not in
the congruence machinery.

## Bridge design for the scanline divergence (2026-12-11, precise)

Link-level comparison of the failing positions shows the two sides are
the SAME comparison against the SAME memory byte: machine
`trunc32(entry_r8) <u zext(mem0[src+36])` vs spec
`(11 + (nat2bv(n) - 56)) <u zext(mem0[src+36])`.  The values are
semantically equal: at the crc2 head the invariant pins reg8 to n-45,
and 11+(n-56) = n-45.  The divergence is purely representational, but
naive rewriting does not reach it:

1. `rewrite_readbacks` only fires on `BvToNat` wrappers.  The leaf here
   is `Trunc(Bv32, reg)` inside a bitvector comparison - no readback.
2. The exact trunc bridge is sound: if a register's value corresponds
   exactly to natural N, then trunc32 of it equals `nat2bv32(N)` because
   nat2bv is inherently modular - no side conditions.  Width-safe nat2bv
   distribution over bv add/sub then joins 11+(nat2bv(n)-56) with
   nat2bv32(n-45) through natural linear normalization.
3. BUT the correspondence cannot be read off the LIVE register state:
   the chain embeds the crc2-HEAD variable entry_r8, while the
   transition execution has since decremented register 8 eleven times.
   The needed correspondence is the SOURCE invariant's nat fact (crc2
   head: reg8 = n-45), which the transition validation assumes.  The
   correct implementation is therefore a hypothesis-carried bridge:
   when validating invariant bv facts, collect the register nat
   correspondences in scope (the invariant being instantiated, whose
   variables the chain embeds) and rewrite bitvector leaves
   Trunc(Bv32, var) / bare head-variable leaves to nat2bv32 of their
   correspondence BEFORE structural congruence - the inverse direction
   of rewrite_readbacks, keyed on head variables rather than live
   register values.

The CRC-fold positions (the 34x replication) are separate and larger:
congruence_deep's one-sided fold unfolding must join a bitwise-unrolled
round chain against dcrc_fin32 deep inside the select spine.  Check in
order: whether the transition seeds the crc register with the fold term
or re-executes one final round level, whether the unfold high-bound
substitution (c -> n-41) is correct, and whether prepare_unfolded
scrambles the step structure.  Both fixes are additive proof power;
neither weakens any check.


## Session frontier 2025-12-10 (late): exit-goal cost structure precisely characterized

State: ALL loop obligations pass. Only the final contract check (output byte 0)
is open. Chain analysis after the seed-side bridge wiring:

- Both sides now share the variable basis (42+c / 57+a, both semantically n at
  the respective exit edges) - the basis mismatch is RESOLVED.
- The machine chain (287k chars) embeds bitwise-unrolled crc rounds: the rows2
  epilogue validates the trailer by advancing the crc state over the 4 trailer
  bytes (classic residue validation), i.e. 4 byte steps x 8 rounds = 32 nested
  rounds around the seed fold.
- The expected chain (9.8k chars) carries dcrc_fin32 folds. During congruence
  the fold side unfolds step-by-step, so the join is a round-chain-vs-round-chain
  descent - semantically sound (proven by focused tests) but expensive.

Cost measurements (release):
- 1 byte step join: 1.67 s. 4 nested byte steps: 36 s. Scaling ~n^2.4, NOT
  exponential - the proof is within reach, the cost is the only blocker.
- Root causes identified: (a) per-node full simplification of both subtrees in
  terms_congruent_core_uncached, (b) raw and simplified phases explore
  overlapping pointer-distinct pair spaces, (c) unfold-generated spec terms are
  fresh pointers so memoization does not dedupe across nesting levels.

Mitigations now committed:
- Congruence cache retention across an exit state's byte comparisons (the
  arrival basis is fixed for all bytes - resetting per byte rederived every
  checksum join from scratch). Soundness discipline documented on
  terms_congruent_within_fixed_hypotheses.
- Proof tests 25/25 green including the residue-scale nested join test.

Promising next-step designs, in priority order:
1. REFOLDING: after canonical simplification both the machine rounds and the
   evidence step body should be structurally identical modulo the accumulator.
   Detect step-body-shaped applications around a fold and collapse them to the
   extended fold - the join then reduces to nat arithmetic, linear cost. This
   is the inverse of unfold_step_once and eliminates the descent entirely.
2. If refolding is hard, dedupe congruence pairs STRUCTURALLY (hash-consed keys)
   rather than by pointer, collapsing the raw/simplified/unfolded pair spaces.
3. Verify whether simplify-per-node can be hoisted: simplify both chains once
   at the top level; recursion then operates on canonical forms (the comments
   claim raw-phase is needed for trunc-width alignment - check whether that
   still holds with the current canonicalization rules).

A certgen run with the cache-retention build was in progress at session end
(much longer than the 2-minute default-fuel failure - deeper progress). Check
target/filter2-cert.json / target/f2cn.err for the outcome.


## Refolding implementation frontier (updated)

The refolding infrastructure is implemented and committed: template
collection canonicalizes the fold step body, the direct-only structural
matcher uses hole-aware orientation at commutative positions, capture of
the memory index is opaque with semantic verification against the
high-substituted template address, and the pass iterates to a fixpoint.
Single-step collapse is proven by the regression test in milliseconds.

The open blocker is nested (multi-step) collapse, pinned exactly by the
round/step-parameterized regression test (`AMBER_TEST_ROUNDS`,
`AMBER_TEST_STEPS`): even at one round times two steps the inner step
application never collapses.  Established facts:

- the inner step chain inside the nested input is construction-identical
  to the single-step chain whose collapse passes (verified on complete
  small-chain dumps: same canonical center `xor(zext(byte), fold)`, same
  mask-first canonical rounds, same byte addresses);
- the only successful template matches in the nested run are the outer
  step positions, which capture the inner round chain as the
  accumulator - correct structure, not yet a fold;
- the failure is not cost (fails identically at one round), not the
  match cache (fails identically with the cache disabled), and not the
  commutative ordering (the center-orientation fallback demonstrably
  works in the single-step case with the same flipped orders).

The most plausible remaining suspect is in the walk/memo interaction:
the memo stores pre-collapse rebuilds and the hit path returns them
without re-attempting collapse, so a re-walk of a captured chain whose
inner nodes were already memoized in an uncollapsed state can never
collapse - the recursion sees memo hits all the way down.  The fix
direction: memoize collapse results (not just rebuilds), or make the
hit path re-attempt the collapse on the memoized rebuilt node.  Once
nested collapse fires, certgen's byte-0 residue join reduces to natural
arithmetic and the certificate should follow.

## Resolution: the certificate is emitted (2026-12-11)

The frontier closed.  In order:

1. **Nested collapse blocker - dangling-pointer cache keys.**  The match
   cache keyed on raw pointers while its keep-alive owners held Term
   copies, not the keyed allocations; ephemeral walk nodes were dropped,
   their memory reused, and stale negative entries poisoned later
   matches.  Clearing the cache per top-level match restored nested
   collapse: the one-round two-step regression passes in milliseconds.
2. **Template collection blowup.**  `collect_fold_templates` recurred
   without a visited set, tree-exploring the DAG exponentially; a
   pointer-keyed visited set made it linear (100s -> 9ms at three
   steps), and memoized structural equality fixed the same tree
   expansion in the simplifier fixpoint convergence check (321s ->
   119ms on the nested four-step chain).
3. **The crc2-binder exit state was never a congruence problem.**  It is
   the zero-count bypass of the trailer loop: the machine reaches the
   `jz adler_done` edge with the scanline count as a chain of unit
   decrements, and the taken branch pins the chain to zero - n = 56,
   contradicting the length domain 60 <= n.  The path is unreachable,
   but the linear arithmetic's equality decision only recognised
   nonzero constant differences, so the state survived pruning and its
   109MB composed output terms drowned the search.  Integer trichotomy
   (a != b iff a < b or b < a, both directions through the
   hypothesis-combining inequality machinery, exact once subtraction
   guards are discharged) plus sign analysis for the slack-rewritten
   forms refutes the bypass before generation.  The state never reaches
   congruence at all.
4. **Certificate.**  `amber-certgen custom filter2_rows2_stream`
   validates the evidence and emits the certificate; the independent
   `amber-machine audit-cert` re-derives every obligation from the
   extracted body bytes and re-audits solverlessly.  The regression
   harness `tests/filter2_certgen.py` covers the positive audit, the
   fast measure-corruption negative, and the corrupted-certificate
   negative.
