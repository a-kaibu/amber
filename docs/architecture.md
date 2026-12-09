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
| `opt` | verified optimization | future |
| `conformance` | comparison against external models and hardware | `tests/x86_spec_check.py`, runners |

## Dependency directions

`isa` depends on nothing else in the repository.  `semantics` depends on
`isa` for instruction meaning.  `prover` may use any search or solver it
likes — nothing it produces is trusted.  `checker` depends on `isa` and
`contract` only: acceptance is decided by the artifact bytes, the contract
set, and evidence that must validate without any solver.  Nothing in the
audit path may depend on `prover` internals.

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

### Status toward the condition

Built and validated:

- the bitvector expression layer, bit-blaster, CDCL solver, and
  independent certificate checker (encoder correctness is itself
  validated semantically: two width-confusion encoding bugs in Eq/Ult
  were caught exactly because certificate-backed theorems failed);
- canonical certificate serialization: generation and independent
  checking are separable in time and place, so CI can split proof
  production from proof validation exactly as the design requires;
- the Sail-derived semantics for the ALU vocabulary, hardware-validated;
- certificate-backed semantic lemmas at widths 32/64.

Done since (migration steps 1-3 complete):

- branch/stack semantics extracted and hardware-validated: push decrements
  rsp before storing, pop loads before incrementing, rip-relative targets
  sign-extend the displacement (22015 conformance cases in total);
- the Term-to-bv bridge (`src/bridge.rs`) encodes the bitvector fragment
  of `src/logic.rs` terms as bv expressions, using the ring homomorphism
  modulo 2^w to distribute wrapped nat arithmetic over addition,
  subtraction, and scaling; unsupported content (recursive/fold terms)
  is rejected rather than approximated;
- per-instruction refinement certificates (`src/refine.rs`): every
  instruction in the artifact vocabulary that writes a register or memory
  value carries an independently certified refinement of its symexec
  post-state against the isa_x86 semantics - Add32/64, Xor32, Inc64,
  Dec64, Shr32 (counts 1/7/31), Mov64, Mov64Imm32 (sign-extension across
  boundary immediates), Test64's zf correspondence (the branch-condition
  chain), MovzxLoad8 (memory access), Store8's write value.  A
  sensitivity test proves the harness rejects a one-bit divergence, so
  the certificates cannot pass vacuously;
- generation and independent checking time are now measured separately in
  CI (`cert-metrics` job, archived per run).  The first measurement
  exposed that the naive RUP checker (linear scan per proof step) is
  slower than generation at these sizes - optimizing the checker is
  required before the generate/check split pays off at scale.

Progress since (machine-side certification via the unification bridge):

- `src/bitsbridge.rs` unifies the crate's two bitvector representations:
  the machine's canonical nonlinear algebra (`bits.rs::Bv`, sound but
  deliberately incomplete equality) translates into the proof-foundation
  `bv.rs::Bvx`, where equality is decidable with independent LRAT
  certificates.  Memory atoms map to input variables consistently across
  expressions, so translated machine expressions compose.  Validation is
  two-layered: randomized differential evaluation against the machine's
  own evaluator, plus certified identities;
- machine.rs construction chains now certified against the sail-derived
  semantics at full machine width: the cmovae condition (machine's
  ule32(right,left) is exactly the complement of the sail carry), the
  cmovs sign chain (signbit32 matches bit 31 of the sail test result),
  the cmovnz nonzero chain, the single-bit shift node against sail shr,
  and the width-discipline round trip (zext-then-truncate is the
  identity) with sensitivity complements;
- the Paeth absolute-difference primitive is certified correct over the
  byte-valued envelope the machine operates in, AND certified incorrect
  outside it - the input-range discipline is thereby proven load-bearing
  rather than merely assumed, exactly the kind of invariant the audit
  trail needs for the PNG artifact family.

Not yet done (step 4, the completion condition proper):

- the certified machine constructions replicate the exact algebra calls
  machine.rs performs, verified by reading the source - what is not yet
  mechanized is the correspondence that machine execution indeed invokes
  these constructions and no others at runtime (a step-level refinement
  harness would need machine.rs's deeply stateful execution to run over
  fully symbolic inputs, a larger surgical change);
- the affine fragment (machine.rs `Word` arithmetic for
  non-bitvector-tracked values) is exact for addition, subtraction and
  scaling by construction, but carries no certificates;
- symexec-side refinement coverage is complete for value-writing
  instructions as described above, but symexec is not the pipeline the
  artifacts verify through;
- control-flow instructions (jz/jnz/jmp/call/ret) transfer control rather
  than values: their condition dependence is certified through the Test64
  zf correspondence, and their target arithmetic is validated by the
  decode spec cross-check, but a formal refinement of control-transfer
  semantics is not expressed in the current bitvector-only fragment;
- memory STATE refinement (what a byte array becomes after a store, as
  opposed to the value written) is array-valued and outside the current
  pure-bitvector encoding - it requires either an array-logic fragment or
  a store/load forwarding composition argument;
- the completion demonstration: once machine.rs carries certified
  refinements for the artifact inventory, re-verify the addition/copy/PNG
  artifacts end to end and declare the pipeline on the new foundation.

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

### Migration ordering (Phase-1 completion path)### Migration ordering (Phase-1 completion path)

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
