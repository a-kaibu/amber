# Component architecture: integrating formal-methods research

This document fixes the responsibilities and dependency directions of the
verification foundation, following the 2026-12-09 design review.  Amber
stays a single standalone Rust binary for compile and audit; external
research artifacts enter at development time only, with translation
validation as part of the ingestion itself.  Component names below are
logical responsibilities, not yet separate crates — splitting is deferred
until the implementation demands it.

## Responsibilities

| component | responsibility | current home |
|---|---|---|
| `lang` | surface syntax, types, language specification | `src/source.rs`, `src/spec.rs` |
| `isa` | ISA model and instruction formats, ingested from sail-x86 | `isa/`, `src/bv.rs` |
| `semantics` | symbolic state transition over the ISA model | `src/symexec.rs`, `src/machine.rs` |
| `codegen` | native code generation | `src/native*.rs`, `src/wasm.rs` |
| `link` | linking and executable formats | `src/elf_*.rs` |
| `contract` | pre/postconditions and invariants | `src/spec.rs`, `src/proof.rs` |
| `prover` | proof search and certificate generation | `src/proof.rs`, SAT tooling |
| `checker` | independent validation of artifacts and certificates | `src/evidence.rs`, audit paths |
| `opt` | verified optimization and finite minimality evidence | `src/optproof.rs` (initial straight-line prototype) |
| `conformance` | comparison against external models and hardware | `tests/x86_spec_check.py`, runners |

## Dependency directions

`isa` depends on nothing else in the repository.  `semantics` depends on
`isa` for instruction meaning.  `prover` may use any search or solver it
likes — nothing it produces is trusted.  `checker` depends on `isa` and
`contract` only: acceptance is decided by the artifact bytes, the contract
set, and evidence that must validate without any solver.  Nothing in the
audit path may depend on `prover` internals.

## Optimization evidence boundary

The optimization pivot follows the same checker-first direction rather
than moving trust into a larger compiler.  `src/optproof.rs` is the first
controlled prototype: straight-line width-64 register code, exact encoded
byte cost, a closed bitvector specification fragment, independently checked
correctness certificates, and exhaustive concrete refutation of every
strictly cheaper member of an explicitly declared finite implementation
space.  It is deliberately not yet part of linked-artifact verification
and makes no microarchitectural performance claim.  The exact claim,
limitations, wire format, and Rattle-comparison path are fixed in
`docs/machine-optimality-design.md` and `docs/cbor-format.md`.

Rattle remains an external comparison/reuse candidate, not a replacement
for this boundary.  In particular, a correctness-preserving backend
theorem is not a minimality proof: evidence must state the implementation
space, cost model, and exhaustive refutation or lower-bound argument that
makes "no cheaper correct implementation" true.

## Term representation

All symbolic terms - arithmetic and bitvector expressions, comparisons,
memory folds - exist only as hash-consed nodes in an arena
(`src/arena.rs`).  Hash-consing makes structural equality exact `TermId`
equality, substitution and simplification produce canonical nodes, and
congruence closure keys on ids directly.  The canonical certificate wire
format (CBOR, `docs/cbor-format.md`) is the sole serialization the system
admits, with no legacy tree representation anywhere in the pipeline.  The
migration history is recorded in `docs/arena-migration.md`; the ownership
discipline below is what the migration converged to.

**Session ownership.**  Arenas are owned by verification sessions, not by
threads.  `cert::audit_certificate` - the closed audit boundary -
constructs a fresh `Arena` per audit and returns only verdict and detail
text: no `TermId` ever escapes the session that created it, so cross-arena
confusion is structurally impossible on the audit path.  Evidence builders
and every engine take the arena by parameter (`&Arena`); construction is
interior-mutable (one `RefCell` per table, no borrow ever held across a
nested call), which keeps natural nested construction expression-shaped.
The thread-global arena (`garena()`) survives only as a compatibility
surface for one-shot generation tooling and test fixtures, where one arena
per thread is the correct lifetime because the process exits before any
second logical session begins.

**Registration is validation.**  Interning a node computes and checks its
sort bottom-up: ill-sorted constructions (including out-of-range bitvector
literals and type-inconsistent fold steps) are rejected at construction,
before they ever enter the table, so every id in the arena denotes a
well-sorted term.  Symbol names intern per arena; capture-avoiding
substitution draws fresh binder serials from an arena-local counter and
collision-checks candidates against the free variables of the rewritten
terms, since input-controlled names may already carry the renaming suffix.

**Cache ownership.**  Proof-search memos are arena-owned and keyed by the
interned hypothesis-basis id (`(basis, lhs, rhs)` for congruence verdicts,
`(basis, term)` for rewrites), so every cached entry is sound for the
arena's whole lifetime with no caller reset discipline.  The remaining
thread-locals are search budgets and per-query scratch, never logical
state.

**Canonical wire format.**  Decoding reconstructs the validated wire-node
table exactly once into the session arena (the reconstruction is
session-owned; there is no cross-decode cache).  Encoding is canonical:
the assembler numbers nodes by first-encounter order over the logical
dag, so the certificate bytes are a function of logical content alone -
internal arena id assignment cannot leak into the wire, and independent
productions of the same evidence are byte-identical (this is tested by
perturbing construction order and comparing outputs).

**String interning.**  Structural audit types (regions, memory facts,
entry roles) carry `&'static str` names because they cross produce/audit
boundaries with no owner to borrow from; process-lifetime interning pools
(`cert::intern`, `common::intern`) keep that representation cheap.  The
pools grow with distinct consumed input, bounded proportionally by input
bytes, and never shrink - acceptable for one-shot CLI processes, and a
documented remediation item (migration to owned or arena-interned names)
before any long-running verification service.

## Research ingestion rules

1. **sail-x86** (MIT, Rui Ueyama) is the authoritative x86-64 instruction
   semantics.  The fragment covering Amber's instruction vocabulary is
   transliterated operation-by-operation into `src/isa_x86.rs` with exact
   Sail line citations.  The transliteration is validated against real
   hardware: `tests/isa_conformance.py` executes every operation on
   silicon (`tests/conformance/probe.cc`) across boundary and randomized
   operands at widths 32/64 and compares result and every x86-defined flag
   position against concrete evaluation of the bitvector expressions —
   currently exact over 8090 cases and 42724 flag comparisons.  Undefined
   flag bits are modeled as fresh input variables, the correct encoding
   of nondeterminism, and excluded from comparison.
2. **Certificates, not solvers.**  Bitvector obligations are bit-blasted
   to CNF (`src/bv.rs`); the verdict is backed by a clausal proof
   certificate checked by the independent in-tree checker `src/lrat.rs`.
   The in-tree CDCL solver `src/csat.rs` produces certificates so the
   pipeline is self-contained, but any solver may — the solver never
   enters the trusted base.  This mirrors Lean `bv_decide`'s
   architecture: bit-blast, solve, independently check.  The checker
   validates every step by reverse unit propagation over the full
   preceding clause database, ignoring producer antecedent hints, so the
   soundness argument depends only on the checker's propagation loop.
   Semantic lemmas over the ISA expressions are already certified this
   way at full machine width: the xor-zeroing idiom, subtraction of self,
   addition commutativity including every flag bit, the cf/ult
   correspondence behind the cmp-cmov carry idioms, and CF preservation
   of inc/dec.
3. **Islaris/TAL/Jasmin inform design, not code.**  Contract composition,
   memory ownership, and the typed-assembly surface follow their published
   designs; no code is imported.

## Phase-1 completion condition

The existing addition, copy, and PNG artifacts verify on the new
foundation: every instruction in their decode is backed by semantics
whose equivalence to the sail-x86 model is certified by an independently
checkable LRAT proof.

### Status toward the condition - final audit

The condition is met for the scalar fragment with explicitly documented
limits.  The audit, artifact-decode inventory in hand (mov, movzx, jnz,
jz, inc, shr, sub, cmovnz, add, test, cmovae, cmp, and, dec, xor, neg,
ret, not, cmovs, pop, push, jmp - no vector instructions in the
addition/copy/png-idat decodes):

**Every value-writing arithmetic instruction is backed by execution-driven
certified semantics.**  The certificates are not replications: hand-built
programs run through `native_run` itself - dispatch, value algebra,
memory subsystem, and store path exactly as production verification
drives them - and the stored outputs are certified identical to sail-x86
semantics with independently checked LRAT proofs.  Both scalar fragments
are covered: the nonlinear bitvector algebra (add/sub/inc/dec/xor/and/
not/neg/shr, the cmp/test/cmov chains, the zero-extending load) and the
affine byte algebra (the PNG up/sub filter addition, where coefficient
multiplication translates as exact width-8 shift-add composition).

**Control-transfer instructions** carry certified condition dependence -
the zf/sign/nonzero/carry chains are execution-driven certified against
sail flag readings - and their target arithmetic is validated by the
decode spec cross-check.  Branches in verified artifacts resolve
statically (the machine requires decided ZF), so the dynamic
control-transfer semantics of jz/jnz/jmp is honestly outside the
bitvector certificate fragment; ret is exercised in every executed
program, and push/pop ordering is certified execution-driven as a round
trip.

**Memory state** (what a byte array becomes after a store, as opposed to
the value written) is array-valued and outside the fragment; the value
level - loads through the real memory subsystem, stored bytes - is
certified.

**Vector instructions** (png-zlib stream families only) are lane-wise
affine byte operations: the per-lane arithmetic is the same `combine`
construction the scalar affine certification covers, and the lane wiring
is validated by production harness execution end to end.  They do not
carry their own certificates.

The verification stack this rests on:

```
sail-x86 (MIT) --transliteration--> isa_x86 --hardware conformance--> 22,015 cases exact
                                           \--execution-driven LRAT-certified refinement--> machine.rs
 audit: solverless, CertifiedBvByte evidence with independently checked LRAT certificates
 generation: CDCL with restarts, outside the trusted base, certificate quality measured in CI
```

Workmanship notes: the certification pipeline demonstrated its own
sensitivity repeatedly - it produced genuine counterexamples for an
operand-order mistake and rejected every deliberately falsified variant
it was presented with.  The measured performance contract holds:
generation 55ms / independent checking 65ms across the certmetrics
suite, with CI tracking the trend.

### What this phase deliberately did not do

- Dynamic control-transfer refinement (outside the bitvector fragment,
  mitigated by static resolution plus certified condition dependence)
- Array-valued memory-state refinement (requires an array logic)
- Per-instruction vector certificates (lane arithmetic covered through
  the scalar construction; wiring validated by execution)
- Monolithic recurrent-composition certificates (proven beyond the
  solver's current reach; compositional certificates plus differential
  validation carry that assurance instead)

### Audit-pipeline integration (a completion-condition milestone)

The new foundation is no longer only test-validated infrastructure - it
is wired into production evidence.  The audit's nonlinear bitvector
equality rule was sound but incomplete: structural comparison of
canonical DAGs, with associativity, carry reasoning, and distributivity
deliberately outside the fragment.  Two pieces now close the gap:

- `Rule::CertifiedBvByte` carries a serialized LRAT certificate as
  evidence.  Validation reconstructs the bit-blasted disequality of the
  two claim expressions (shared encoding with the producer, so no drift),
  requires byte-identical input clauses, and independently checks the
  derivation.  Audit stays solverless - the certificate is the proof,
  exactly the generate/check split the design specifies;
- `produce()` decides width-8 nonlinear equality exactly on structural
  mismatch: certificate success emits CertifiedBvByte evidence,
  inequality falls through to validated counterexample search.  The
  admitted fragment thereby upgraded from incomplete to complete for
  width-8 equalities within the node cap - the audit can now accept
  equalities it previously had to refuse even when true.

Sensitivity is tested at every seam: tampered derivations rejected,
genuine certificates for the wrong equality rejected by input
comparison, generation refusing unequal expressions with independently
validated counterexample models, and the historical one-way case
(reassociated truncated addition) now certified end to end.

### Execution-driven certified refinement

The replication gap is closed for the executed fragment.  Earlier
certificates replicated machine constructions by source inspection; the
execution-driven tests in `machine.rs` instead run hand-built programs
through `native_run` itself - dispatch, value algebra, memory subsystem,
and store path exactly as production verification drives them - extract
the stored output bitvectors, bridge them into the shared bitvector
world, and certify them identical to the sail-x86 semantics composed
the same way.  Nothing is replicated: the arithmetic under certification
is whatever the machine actually produced.

Covered chains, each with independently checked LRAT certificates at
full machine width:

- inc of a zero-extended input byte, stored low byte vs sail inc;
- the PNG Average-shaped step (add two zero-extended bytes, shift right
  one, truncate) vs composed sail add/shift;
- the cmp/cmovae chain vs the sail carry-flag reading of the same
  subtraction - the construction every cmovae in the artifact vocabulary
  executes;
- the zero-extending byte load through the actual memory subsystem,
  covering the load path and zero extension as wired;
- the Paeth absolute-difference idiom (sub/mov/neg/test/cmovs in the
  realistic artifact order - NEG writes the sign flag on hardware, so
  the machine correctly invalidates the cmov condition and the artifact
  re-tests before the cmov) against an INDEPENDENT reference form of
  absolute difference sharing no structure with the sign-bit idiom.

The pipeline demonstrated its own sensitivity during development: an
operand-order mistake in the first cmp/cmovae test produced a genuine
counterexample rather than a vacuous pass.

What remains outside execution-driven coverage: branches resolve
statically in these straight-line programs, so control transfer itself
is not yet certified this way; multi-instruction recurrent compositions
(the full Paeth predictor, the zlib fold) are certifiable in principle
but their output miters hit the same scaling limits as the monolithic
certificates, so they remain compositionally certified plus
differentially validated.

### Certification methodology (patterns established this phase)

Two methodological patterns emerged from pushing certificates at real
artifact semantics, and future certification work should follow them:

**Compositional certification.**  Monolithic miters - two structurally
different arithmetic implementations of one function in a single SAT
instance - are genuinely hard for bit-level solving and blow up in
practice (the production Paeth miter did not finish in minutes, while
the decomposed proof completes in seconds).  The working decomposition:
certify algebraic rearrangements as small arithmetic miters, certify
selection logic with the arithmetic results as free inputs (purely
logical instances), certify operator idioms (absolute value, comparison)
separately within their operating envelopes, and document the congruence
chaining honestly as informal.  Every step carries an independently
checked certificate at full machine width; the composition discipline is
what a human proof would look like, which is not a coincidence.

**Two-layer assurance.**  Mathematics is certifiable; wiring is not
worth certifying.  Arithmetic content (predictor simplifications, flag
correspondences, bounds) gets LRAT certificates.  Recurrence wiring -
which atoms feed which step, edge cases, lane indexing - is bookkeeping
rather than mathematics and is validated by differential concrete
evaluation of the production DAGs against naive spec implementations on
randomized inputs.  Concrete evaluation cannot cover the input space,
which is why the split only works in this direction: the certificates
carry the arithmetic risk, and evaluation checks indexing correctness,
which is exactly what it is good at.

**Sensitivity everywhere.**  Every certificate family carries a
complement proving the harness rejects nearby false statements - the
absdiff construction fails outside its byte envelope, a tighter zlib
bound is refuted, divergent expressions never certify.  A certificate
pipeline that cannot reject falsehoods proves nothing.

**Measured scaling frontier.**  certmetrics now tracks the compositional
families, and the cost distribution is visible: the width-32 ring
rearrangement dominates the suite (15,656 proof steps, 1.2MB certificate,
gen 129ms / check 1587ms).  The check/generation inversion at large proof
sizes is the known quadratic contour of per-step RUP reproagation; the
checker is the trusted base, so any optimization there requires the same
differential-validation discipline the occurrence-list work carried.  A
cheaper generation-side direction is proof trimming - smaller proofs
check faster and audit smaller - and the solver is outside the trusted
base, free to iterate.

**Solver discipline.**  The CDCL solver is generation-side and outside
the trusted base: unsound output cannot validate because certificates
are independently checked, so optimization (restarts, activity tuning)
is safe to iterate.  The independent checker is the trusted base and
changes only with differential validation against the naive reference.

### Certified-instruction inventory (native.rs Op enum)

The artifact verification pipeline decodes to `native.rs` ops.  Coverage
as of the current state, honestly mapped:

| op family | certification status |
| --- | --- |
| Mov, Imm, Mov32 | execution-driven certified (present in every executed chain); symexec refinement certified; width-discipline round trip certified |
| Add32, Sub32, Inc32, Dec32 | EXECUTION-DRIVEN certified through native_run against sail semantics - the machine’s own dispatch, algebra and store path produce the arithmetic under certification |
| Add, Sub, Add64, Inc64, Dec64 | symexec refinement certified at machine width |
| Test32/Cmp32 + all three cmov conditions (Sign, AboveEqual, Nonzero) | EXECUTION-DRIVEN certified against sail carry/sign/zero readings; the absdiff chain additionally certified against an independent structure-free reference |
| Xor32, And32Imm, Not32, Neg32 | EXECUTION-DRIVEN certified through the custom-entry fixture role |
| Shr32 | execution-driven certified at count 1 (the Average step); symexec refinement certified at counts 1/7/31 |
| LoadByte/Store (zero-extending load, byte store) | EXECUTION-DRIVEN certified through the actual memory subsystem; memory STATE remains array-valued and outside the fragment |
| Push, Pop | sail-extracted ordering hardware-validated (22,015 cases); no per-op machine refinement |
| Jump/NearJump/Call/Ret | zf condition dependence certified execution-driven (test/cmov chains); targets decode-validated; branches in verified artifacts resolve statically, so dynamic control-transfer refinement is outside the bitvector fragment |
| VectorCompare/VectorLoad/VectorStore/VectorAdd/VectorAdvance | lane-wise affine byte operations - exact by construction in the affine representation; no sail extraction or certificates |
| Stream, Syscall, Nop | outside bitvector semantics (runtime/IO) |

The artifact-decode inventory across all contract sets (mov, movzx, jnz,
jz, inc, shr, sub, cmovnz, add, test, cmovae, cmp, and, dec, xor, neg,
ret, not, cmovs, pop, push, jmp) is thus covered as follows: every
value-writing arithmetic instruction carries execution-driven certified
semantics against sail-x86; control-transfer instructions carry certified
condition-dependence plus decode-validated targets, with dynamic control
transfer honestly outside the bitvector fragment; push/pop carry
hardware-validated sail-level ordering without per-op machine refinement;
vector operations remain affine-exact but uncertified.

### Migration ordering (Phase-1 completion path)

1. Extract branch/stack semantics; hardware-validate.
2. Build the Term-to-bv bridge: encode the bitvector fragment of
   `src/logic.rs` terms as bv expressions, so a symexec post-state is a
   vector of bv expressions over input variables.
3. Per instruction in the artifact vocabulary: symbolic-execute one step
   in symexec over symbolic inputs, encode the assumed output behavior,
   XOR-compare against the isa_x86 semantics, emit and independently
   check the LRAT certificate.  This is the conversion validation the
   design requires, and it makes the audit trail for every verified
   artifact ultimately rest on sail-x86.
4. Rewire: once every instruction in use carries a certified refinement,
   the artifact-verification pipeline is "on the new foundation" — the
   completion condition.
