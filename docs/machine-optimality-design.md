# Machine-code optimality evidence (initial design)

This document fixes the first optimization-verification step after the
Rattle comparison review.  The architectural decision is **not** to fork
or replace Amber with Rattle.  Amber keeps its artifact/evidence boundary;
Rattle is a selective comparison and reuse candidate.  The first owned
component is deliberately small: a proof format and independent audit for
correctness plus finite byte-cost minimality of straight-line x86-64 code.

Implemented prototype: `src/optproof.rs`, CLI `optproof`, acceptance
harness `tests/optproof.py`.  The wire shape is part of the deterministic
CBOR family specified in `docs/cbor-format.md`.

## What is proved

Let:

- \(S\) be a closed width-64 bitvector specification over declared input
  variables;
- \(G\) be an explicitly declared finite implementation space: a fixed
  register set, input/output register binding, operation alphabet, a
  finite declared immediate set, and straight-line programs ending in one
  implicit `ret`;
- \(M\) be cost model 1, exact encoded byte length including the `ret`;
- \(p\) be the candidate program.

The evidence audit establishes two separate propositions.

### 1. Functional correctness

For every initial value of every register in the declared machine register
set, executing the candidate's straight-line instructions leaves the output
register equal to the specification:

\[
\forall r_0.\;
\operatorname{out}(\operatorname{run}(p,r_0))
=
S(\operatorname{inputs}(r_0)).
\]

Registers not bound to specification inputs are universally quantified
scratch state.  A candidate may not accidentally depend on the initial
value of `rax` or any other unbound register.

This proposition is encoded as the disequality formula "there exists an
initial state for which candidate output and specification differ".  The
embedded proof is an independently checked clausal proof that this formula
is unsatisfiable.  Audit recomputes the exact CNF and compares it with the
certificate input before running the LRAT checker.

### 2. Finite minimality

For every program \(q\in G\) whose byte cost is strictly below the
candidate's cost, either \(q\) is incorrect or the evidence supplies a
counterexample.  Because incorrectness is witnessed concretely, the
minimality proposition is:

\[
\forall q\in G.\quad
C_M(q)<C_M(p)
\Rightarrow
\exists r_0.\;
\operatorname{out}(\operatorname{run}(q,r_0))
\ne
S(\operatorname{inputs}(r_0)).
\]

Audit regenerates the cheaper subset of \(G\), compares it exactly with
the evidence's program set, and concretely evaluates every supplied state.
It does not trust the producer's enumeration, test generation, SAT solver,
or an "optimal" label — the document has no such label.

When both propositions validate, the audit verdict is finite minimality:

\[
\forall q\in G,\quad
\operatorname{Correct}(q,S)
\Rightarrow
C_M(p)\le C_M(q).
\]

The quantification is only over the **declared** implementation space.
The format makes that space explicit precisely so a small proof cannot be
misread as a claim about all possible x86-64 programs.

## Model version 6 scope

The implementation space is intentionally tiny but no longer register-only:

- width-64 register-direct `mov`, `add`, `sub` and the bitwise `and`,
  `or`, `xor` forms, the unary single-operand forms `inc`, `dec`, `not`,
  `neg`, plus the immediate
  forms `add r64,imm`, `sub r64,imm`, `and r64,imm`, `or r64,imm`,
  `xor r64,imm`, and `mov r64,imm32`, plus the constant-count shift form
  `shl r64,imm8` whose counts are canonically below the width;
- architectural registers `rax`, `rsi`, and `rdi`;
- inputs `x=rdi`, `y=rsi`; output in `rax`;
- a finite declared immediate set, whose values must be exactly
  sign-extended in 32 bits (the built-in kernels declare 1, 2, 128, and
  -1, exercising the imm8 and imm32 encodings as well as negative
  sign-extension);
- no memory, branches, calls, flags consumption, or vector state;
- final `ret` is implicit and included in byte cost;
- specifications are closed pure bitvector expressions over width-64 input
  variables using literals, `bvadd`, `bvsub`, `bvxor`, and `bvand`.

Immediate encodings are canonical minimal-length forms: the imm8
sign-extended encoding (4 bytes total) when it denotes the value exactly,
the imm32 encoding (7 bytes) otherwise, and C7 for mov-immediate, which
has no imm8 form.  Unary encodings are the single-operand FF/F7 group
forms at 3 bytes — one byte shorter than the imm8 form of the equivalent
add/sub-immediate, which is the entire reason they exist in the x86
architecture and the reason a byte-cost minimality model without them
proves the wrong theorems.  Cost is therefore a non-trivial function of
the operand value, exactly as in real code size optimization.  The
implementation
space contains abstract instructions, never alternate encodings of the
same instruction; unary instructions canonically carry zero in the third
wire field since they have no third operand.

Model versions 1 (register-direct arithmetic forms only), 2 (no
bitwise operations), 3 (no unary forms), 4 (no bitwise immediate
forms), and 5 (no shift forms) are superseded: additive op
ids keep old documents decodable in principle, but the audit accepts only
the current model version so that every document pins the exact vocabulary
its minimality statement quantifies over.

Flags written by the arithmetic, bitwise, and unary instructions are
irrelevant in
model 6 because no
instruction in the vocabulary reads flags.  (inc/dec preserving CF where
add/sub write it is exactly such an invisible difference.)  The
straight-line semantics
ends before control-transfer behavior; nothing is claimed about stack
layout, loader behavior, or normal termination of a linked binary.

Eight built-in kernels exercise the pipeline:

| kernel | candidate before `ret` | cheaper set | evidence result |
|---|---|---:|---|
| `add64` | `mov rax,rdi; add rax,rsi` | 118 programs | all concretely refuted |
| `doubleadd64` | `mov rax,rdi; add rax,rdi; add rax,rsi` | 13834 programs | all concretely refuted |
| `inc64` | `mov rax,rdi; inc rax` | 118 programs | all concretely refuted |
| `xor64` | `mov rax,rdi; xor rax,rsi` | 118 programs | all concretely refuted |
| `not64` | `mov rax,rdi; not rax` | 118 programs | all concretely refuted |
| `inc264` | `mov rax,rdi; add rax,2` | 4474 programs | all concretely refuted |
| `orimm64` | `mov rax,rdi; or rax,1` | 4474 programs | all concretely refuted |
| `shl264` | `mov rax,rdi; shl rax,2` | 4474 programs | all concretely refuted |

The `inc64` candidate changed in model 4, and the change is the strongest
demonstration of why alphabet coverage matters: the pre-v4 candidate
`mov rax,rdi; add rax,1` was minimal *only because `inc` was outside the
declared alphabet* — the unary encoding is one byte shorter, so the old
theorem, while exactly true about its declared space, was practically
false about real x86-64 code.  Widening the alphabet did not weaken the
evidence; it exposed that the earlier candidate was never the real
optimum.  The same logic makes `inc264` interesting in the opposite
direction: for x+2 the immediate form wins because `mov; inc; inc` costs
ten while `mov; add-imm` costs eight, and its cheaper set contains every
register-direct/unary two-instruction program (4356 of them) — none of
which can produce the constant 2 at all.

The `xor64` kernel is the bitwise counterpart of `add64`'s non-trivial
specification discipline: the specification is written as
`(x + y) - ((x & y) + (x & y))`, the exact integer identity
\(x + y = (x \oplus y) + 2(x \wedge y)\) lifted to modular arithmetic, so
the correctness certificate reasons through the carry structure of the
xor-free arithmetic form rather than degenerating to a structural
identity.  `not64` follows the same discipline with
\(\sim x = (2^{64} - 1) - x\), and `orimm64` — the model-5 bitwise
immediate exercise — writes the bit-setting idiom \(x \mid 1\) as
\(x + 1 - (x \wedge 1)\), the exact identity
\(a \mid b = a + b - (a \wedge b)\) in modular arithmetic.  Its
minimality content is the constant-generation boundary in a second form:
no cheaper program can materialize the constant bit, and no arithmetic
composition can simulate the parity-dependent bit set because carries
propagate across the positions the bitwise operation keeps independent.

The `shl264` kernel is the strength-reduction demonstration, and its cost
landscape has the genuine texture of real instruction selection: the
count byte makes the shift encoding one byte longer than a register-
direct add, so for x*2 the add form wins (7 against 8) while for x*4 the
shift wins (8 against the addition chain's 10).  The minimality evidence
certifies exactly the boundary a real compiler's cost model draws — and
the certificate itself is non-trivial because the specification is the
pure addition chain `(x + x) + (x + x)` while the candidate's semantics
is bit rewiring.  Counts are the first operand of a different kind in the
wire format: hardware masks them modulo the width, so the model
canonicalizes them strictly below 64 — otherwise count values sharing
low encoding bytes would admit two abstract instructions for one
encoding, and counts above the width would be semantically redundant
instructions bloating the enumeration.

These are plumbing and boundary-validation kernels, not evidence that
useful optimization is finished.  They are small enough for the exhaustive
set to be audited exactly and large enough to exercise evidence scale,
semantic mutations, and deterministic replay.  The `add64` specification
is written as `x - (0 - y)` rather than as the same `x + y` DAG node used
for the instruction semantics.  Both denote wrapping addition modulo
\(2^{64}\), but the proof is then a real bitvector equivalence rather than
a trivial structural-identity certificate.

Specification decoding, translation, concrete evaluation, and CNF
bit-blasting are iterative and memoized over shared term/circuit nodes.
That is not just performance optimization: the wire format intentionally
uses maximal hash-consing, so occurrence recursion could turn a small DAG
into exponential audit work or uncontrolled stack recursion.  Audit work
must stay input-bounded in the same sense as the finite enumeration.

## Trust boundary

Generation may use arbitrary search.  The current generator uses:

1. deterministic concrete test vectors as a cheap filter;
2. the CDCL SAT solver as a fallback disequality solver;
3. LRAT proof trimming for compact correctness certificates.

None of that is trusted.  Audit uses only:

- strict deterministic-CBOR and term-table validation;
- reconstruction of the specification in a fresh session arena;
- exact instruction re-encoding and cost recomputation;
- symbolic execution of the tiny instruction semantics;
- bit-blasting of the candidate/spec disequality;
- input-clause equality and the independent LRAT checker;
- bounded regeneration of the finite cheaper implementation set;
- concrete evaluation of every counterexample.

The bounded enumeration is important for total audit behavior.  Audit
needs at most one more program than the evidence supplies to distinguish
an incomplete enumeration from a complete one, so hostile cost parameters
cannot force enumeration work unbounded relative to the evidence size.

## What is deliberately not claimed

- **Not microarchitectural optimality.**  Byte count is exact but is not a
  cycle, latency, energy, cache, or branch-prediction model.
- **Not universal superoptimization.**  The proof quantifies only over
  the declared instruction alphabet, registers, length bound induced by
  byte cost, and semantic restrictions.
- **Not linked-program correctness.**  There is no memory model, loader,
  system-call model, stack discipline, or composition with caller code.
- **Not resource termination.**  The model has no allocation or stack
  consumption proof; `ret` is a delimiter of the straight-line fragment.
- **Not Rattle compatibility yet.**  No AnTT proof or Rattle artifact is
  part of the trusted base.

These restrictions are features of the first proof boundary, not temporary
loopholes to hide in prose.  Widening any of them changes the machine or
cost model version and requires new evidence semantics.

## Relation to the Rattle comparison PoC

The selected subset is also the sensible first comparison subset for
Rattle's `asm fn`: fixed-width integer straight-line code, SysV-style
`rdi/rsi` inputs, `rax` result, no calls, no heap, no threads, and no
system calls.  The comparison experiment should use the same mathematical
contracts and instruction bytes, not a benchmark rewritten to favor one
system.  One semantic detail must not be smoothed over: Rattle's `+` on
machine integers carries a no-overflow proof obligation, whereas the x86
`add` in this prototype wraps modulo \(2^{64}\).  Source inspection of the
direct assembly model shows its scalar `plus` itself reducing results with
`wrap`, so the comparison is semantically well-formed; the mismatch to avoid
is in the reference contract.  That contract therefore has to use
`wrapping_add` (or an explicit no-overflow precondition, which would be a
different comparison), never bare `+`.

The intended comparison is:

| dimension | Amber evidence prototype | Rattle `asm fn` experiment |
|---|---|---|
| correctness basis | independently checked disequality LRAT proof | AnTT proof of assembly implementing the reference contract |
| minimality basis | exhaustive finite refutation set | not provided by the backend correctness theorem |
| cost basis | exact encoded bytes in cost model 2 | external measurement or separately stated cost analysis |
| artifact relation | exact candidate bytes in evidence | assembly body embedded in a Rattle proof/build context |
| trusted boundary | small Rust audit plus bitvector/LRAT checker | AnTT kernel and whatever portions of its elaborator/environment the experiment relies on |

The first concrete `add64` comparison fixture uses the same ordered
body on both sides: `mov rax (reg rdi)`, `add rax (reg rsi)`, `ret`.  In
Amber model 2 those bytes are exactly `4889f84801f0c3` (the register-direct
encodings are unchanged from model 1).  The
`doubleadd64` bytes are `4889f84801f84801f0c3`.

## Experiment outcome (December 2026)

The comparison was executed on a Linux x86-64 host against Rattle public
commit `3237c1496bb7566637d2bacf51c67d8c984d4e56`.  It did **not** use the
surface `asm fn` syntax: the full Rattle bootstrap requires roughly
4–6 hours, 32 GiB of RAM, and 12 cores, and the shipped `recheck`
infrastructure explicitly excludes `asm fn` programs.  Instead the fixture
was authored directly in AnTT against `RattleAssembly`, because the
correctness judgment `Implements` (`rattle/logic/assembly/src/Body.antt`) is
a fully parameterized library record — body, argument list, return kind, and
the `Allows` contract are all parameters — so machine-code verification does
not require the Rattle compiler at all.  What the surface syntax adds is only
compiler-generated specialization.  The correctness-basis row of the
comparison is therefore exactly what was tested; what remains untested is
surface-language integration.  The archived fixture (source, project file,
and reproduction instructions) is in `comparison/rattle-add64/`.

Reported against the six required dimensions:

1. **Contract and instruction bytes.**  Both sides use the wrapping
   contract `result = (x + y) mod 2^64` with `x` in `rdi`, `y` in `rsi`,
   result in `rax`, and the same ordered instruction body.  The bytes do
   **not** coincide, and the reason is a genuine finding: x86
   register-register `mov`/`add` each have two redundant encodings (the
   direction bit), and the two systems' canonical encoders pick opposite
   forms.  RattleAssembly's `encode_all` provably yields
   `48 8b c7 48 03 c6 c3` (the `code-bytes` theorem, closed by `refl`);
   Amber's evidence carries `48 89 f8 48 01 f0 c3`.  Both decode to the
   same instructions in the same order and both are 3+3+1 bytes, so
   exact-byte cost agrees (7 = 7), but byte-string identity across systems
   is a canonicalization coincidence, not a semantic fact.  RattleAssembly
   has no decoder at all, so byte-level correspondence cannot even be
   stated inside that logic; the instruction list is the artifact there.
   This validates Amber binding exact bytes in evidence while treating
   cross-system byte identity as an external encoding-agreement question.
2. **Proof-authoring effort.**  The Rattle proof is hand-authored:
   roughly ten hole-driven iterations against the checker (learning the
   `Body`/`Implements`/`Entry` framework, the `begin`/`rw` tactics, the
   two distinct `ℕ` types, and the flat tuple shape), finishing at 7
   declarations and about 50 lines.  The Amber evidence is machine-generated
   by the solver pipeline with zero per-kernel authoring.  This asymmetry is
   structural, not a one-off: interactive proof effort scales with the
   contract, while the evidence pipeline scales with the search space.
3. **Proof-checking time and memory** (same 20-core host, measured under
   model 2 — the bitwise widening of model 3 postdates the experiment and
   only changes the refutation counts, not the pipeline shape).  Amber:
   `add64` audit 0.13 s, document 247,023 bytes (46 refutations, LRAT
   correctness certificate 3,617 steps); `doubleadd64` audit 0.01 s for
   2,089 refutations; `inc64` audit 0.01 s for 775; generation 0.01–0.6 s;
   audit memory about 12 MB.  Rattle: cold `--no-cache` check of the
   fixture including its entire dependency closure 1.26 s / 188 MB, warm
   cache 0.11 s; `antt-core` slow-kernel re-check of `add64-implements`
   0.29 s.  Both sides check in seconds at this scale; the numbers are not
   commensurable beyond that because the evidence contents differ (the
   Amber audit additionally re-verifies minimality over the finite space).
4. **Mutation behavior.**  Rattle: replacing `add` with `sub` in the body
   makes the proof fail with `NoProofFound` on the residual arithmetic goal
   `(x + 2^64 - y) % 2^64 ≡ sum x y` — the machine semantics really
   computes instruction arithmetic.  Amber: semantic mutations are rejected
   at certificate rebinding with specific variable-count mismatches, and
   byte-level corruptions at canonicality validation (18 reason-specific
   rejections in the acceptance harness).  Both sides reject with
   informative residuals rather than vacuously or opaquely.
5. **Resource/termination and cost.**  On the Rattle side termination is
   inherent — the `Runs` derivation cannot be constructed for
   non-terminating code — and memory writes are permission-bounded, but
   stack consumption is not accounted at this level, and the logic carries
   no cost model at all: the byte-cost comparison is external measurement.
   On the Amber side straight-line termination is structural and cost is
   inside the theorem (exact bytes), while resource usage is a documented
   non-claim.  Neither side proves microarchitectural anything.
6. **Trusted components.**  Amber: the small Rust audit — deterministic
   CBOR canonicality, term-table validation, specification reconstruction,
   instruction re-encoding, symbolic execution, the bit-blaster, the
   independent LRAT checker, bounded enumeration re-verification, concrete
   counterexample evaluation — plus the Sail-transliterated semantics with
   hardware conformance testing.  No solver is trusted.  Rattle/AnTT: the
   fast kernel, serializer, cache, and elaborator for the main check;
   deeper validation came
   from `antt-core` (the slow kernel verified via Aeneas), which re-checked
   the theorem with
   **zero axioms** — while recording that 369 of the 1,704 dependency items
   took answers from the `nat` native arithmetic extension, which is
   therefore part of the trusted base.  One further asymmetry: the direct
   fixture verifies against the small `RattleAssembly` machine model; the
   connection of that model to real x86 is the business of the verified
   backend, which the direct experiment does not exercise (it requires the
   full bootstrap).  Amber's small semantics is instead validated against
   real hardware execution in `tests/isa_conformance.py`.

The comparison confirms the structural expectations: minimality evidence
has no counterpart on the Rattle side (the backend correctness theorem is
correctness-only), while Rattle's interactive proof reaches a deeper
logical foundation (axiom-free re-check by a verified kernel) at the price
of hand-authored effort per kernel.  Surface `asm fn` integration and the
backend-model connection remain untested and are explicitly future work,
not silent gaps.  The Amber-side evidence format does not depend on either
and must not be weakened to match whatever Rattle proves most easily.

## Integration path

The prototype is intentionally separate from the production artifact
certificate.  Integration should happen only after the evidence semantics
is stable, in this order:

1. keep `optproof` as an independently invocable audit for finite kernels;
2. compare the same kernels with Rattle `asm fn` on Linux and record the
   differences above;
3. decide whether minimality evidence becomes a separate document linked
   by artifact digest or an optional field in the existing certificate
   family;
4. only then widen the instruction and specification fragments;
5. treat any microarchitectural performance estimate as generation-side
   search guidance unless a formal cost theorem is added.

### Integration decision (December 2026, step 3 discharged)

**Decision: the minimality document stays a separate document type, and
integration — when a real kernel exists — binds it from the artifact side
in the composition style, never the reverse.**  Neither pure form of the
step-3 alternative survives contact with the system's actual structure:

- *A minimality document that references the artifact by digest* has a
  discoverability failure: the consumer of an artifact certificate cannot
  learn from the artifact side that minimality assurance exists at all.
  Every assurance bound to an artifact must be reachable from the
  artifact's own certificate, exactly as composition callees already are.
- *Minimality as a merged field of the certificate schema proper* couples
  two unrelated version axes: every evidence-semantics revision of the
  minimality model would become a certificate-format concern, and the
  behavioral-correctness consumer — who has no reason to care about
  optimization quality — would carry a permanent schema tax.

The resolution is the composition pattern itself.  `certificate` already
embeds callee certificate bytes recursively, audited as independent
documents and bound by digest.  Minimality evidence integrates the same
way: opaque embedded bytes of a self-contained optimality document, plus
the artifact span it certifies.  The optimality document keeps its own
format and model versioning, its own independent audit (step 1 is
invariant), and its own evidence semantics; the artifact certificate gains
at most one optional field whose validation is (a) recursive audit of the
embedded document and (b) the extraction check `artifact[span] ==`
candidate bytes.  No minimality logic enters the audit path when the field
is absent.

**The integration unit is the ret-terminated leaf routine, not an
arbitrary byte span.**  The analysis surfaced a semantic finding that a
naive span binding would have hidden: the standalone model's cost accounting
charges one byte for the implicit terminal `ret`, and its correctness
statement ends at that `ret`.  Inside a larger artifact, straight-line
fragments fall through — there is no `ret`, the cost accounting is wrong,
and correctness-at-end-of-span is a different proposition than
correctness-at-ret.  The only spans where the model as written is exactly
true are genuine leaf routines: bytes ending in a real `c3`, entered
through a register contract, exactly the shape composition callees already
have.  Fall-through fragment minimality is a *different cost model* and is
explicitly out of the first integration step, not a silent generalization.

**Implementation timing: deferred until the first real leaf-routine kernel
exists.**  The expected trigger is the Core IR backend exercising
non-trivial instruction selection — `docs/core-ir-design.md` section 9
grants the backend instruction-selection freedom by cost, and minimality
evidence is precisely the additive assurance that certifies what the
artifact-first behavioral audit deliberately does not.  Implementing the
linkage today against the synthetic built-in kernels would certify nothing
real and would guess at register-contract details that only a real routine
can fix (the purity requirement — output a function of declared inputs
only, every other register universally quantified scratch — is strong, and
whether real callees meet it is an empirical question the first use case
must answer).  This is the anti-speculation discipline, not a gap in the
decision.

**Backend investigation (December 2026): the trigger is closer than the
paragraph above suggests, and the path to it has more structure than the
decision recorded.**  Reading the actual backend rather than the design's
freedom clause surfaced four facts that re-order the integration
prerequisites:

1. *Cost-driven instruction selection already exists.*  `lower_binop` in
   `src/coreir_x86.rs` fuses width-64 `add/sub` of one into the one-byte-
   shorter `inc`/`dec` encodings — exactly the cost discipline the design
   anticipates, and exactly the shape of the `inc64` kernel candidate
   (`mov` plus unary `inc`).  The trigger the integration waits for is
   therefore not a future capability but a partially present one.
2. *Every other constant operation is non-minimal by construction.*  For
   constants other than ±1 the backend materializes the immediate in the
   scratch register and uses the register-direct form
   (`mov`+`mov_imm32`+`add` = 13 bytes where `mov`+`add-imm8` is 7).
   Minimality evidence cannot certify output that is not minimal — the
   generation self-check correctly fails such candidates with
   "lower-cost program is correct" — so selection improvement is a hard
   prerequisite, not an independent optimization.  It is generation-side
   only and carries no proof burden, exactly as section 9 promises.
3. *The audit decoder vocabulary is the binding constraint on what the
   backend may emit at all.*  The artifact audit is fail-closed over a
   curated instruction vocabulary in which the 81/83 immediate groups
   cover only `and` (the byte-extraction mask forms); `add/sub/or/xor`
   immediate forms are outside it.  A backend emitting them produces
   artifacts the behavioral audit cannot decode — so the integration
   chain begins inside the trusted base: vocabulary extension with the
   spec-crosscheck gate and the MODEL_ID regeneration discipline, before
   any selection work is visible in auditable output.
4. *The certifiable-routine shape is narrow in practice.*  Core IR
   functions are memory-processing loops with length-parameter ABIs; the
   minimality fragment is straight-line register arithmetic ending in a
   real `ret`.  The routines where both constraints meet — pure
   arithmetic leaf routines — are rare in the current corpus, which is
   precisely the empirical question the decision said the first use case
   must answer.

The integration sequence these facts imply: extend the audit vocabulary
(trusted base) → improve constant-materialization selection (generation
side, free) → route one pure-arithmetic leaf routine end to end →
generate its optimality document with the routine's own register contract
(the document format already parameterizes machine, alphabet, and
immediate set per document) → implement the composition binding.  Each
step is independently valuable and independently verifiable, and no step
speculates about the next one's details.

Scoping the first step against the actual pipeline code refined its cost
estimate upward in a way worth recording: the width-64 arithmetic
semantics in `src/machine.rs`/`src/symexec.rs` are not mechanical
register updates but are deeply intertwined with the memory-safety
verification machinery — pointer arithmetic limits, exact natural
correspondences conditional on recorded no-wrap obligations, and the
nonlinear bitvector algebra fallback.  Immediate-form addition and
subtraction must participate in pointer tracking exactly like the
register forms (loop index arithmetic is the whole point of the
pipeline), so the vocabulary extension carries semantic design content,
not just decoder table entries: the `And32Imm` template covers the bit
manipulation case only, and the arithmetic cases are the ones the
backend actually needs.  This is exactly the kind of trusted-base growth
that should land as its own deliberate increment with the full
spec-crosscheck and regeneration gates, rather than riding along with
unrelated work.

**Deep investigation (December 2026, full backend/contract reading): the
sequence above is itself re-ordered by three further discoveries, the
first of which is the largest blocker of all.**

1. *The contract layer is width-32 only, and the minimality model is
   hard width-64.*  The spec parser admits only width-32 integer results
   ("Only the 32-bit shape exists in this slice"), `src/cert.rs`
   requires every contract register result to be `Bv32`, composition
   zero-extends callee results from 32 bits, and `validate_machine` in
   the optimality model hard-rejects every width but 64.  No artifact
   contract can currently express the pure width-64 scalar function the
   minimality model certifies, and narrowing the minimality model is not
   a shortcut: width-32 zero-extending register writes are a substantial
   evidence-semantics redesign of their own.  A scalar width-64 ABI
   shape is therefore prerequisite zero — ahead of every other step.
2. *The width-64 return path is not merely absent but currently
   unsound.*  `Terminator::Ret` lowering requests a width-32 move to
   `rax`, but `mov_rr` silently drops self-copies — so when the
   allocator happens to home the result in `rax` the full upper 32 bits
   leak through accidentally, and when it does not the value is
   truncated.  Width-64 return behavior is allocator-dependent, which no
   contract may ever be allowed to mean; the return lowering must become
   width-aware (or reject width-64 results) before any scalar contract
   exists.  (Discharged: the lowering is now width-aware - a width-64
   result returns through the full-width move, pinned by the
   `width64_result_returns_through_a_full_width_move` unit test, while
   width-32 results keep the canonical short form the audit decodes.
   Bytes for every width-32 artifact are unchanged, so no certificate
   regeneration was needed.)
3. *The linkage design has a semantic correspondence gap.*  The
   integration decision specifies recursive audit plus the extraction
   check `artifact[span] == candidate bytes`, but bytes being equal does
   not make the two documents talk about the same function: nothing yet
   relates the artifact contract's specification to the optimality
   document's specification.  The correspondence check — presumably
   structural equality of the two specification terms under the shared
   input binding, audited rather than producer-asserted — is design
   work the first linkage must do, not plumbing.

The re-refined sequence: scalar width-64 ABI and width-aware return
(contract groundwork) → a standalone `x+1` leaf emitted as exactly
`4889f848ffc0c3` — which the current backend already produces under the
inc fusion, all three bytes being inside the artifact audit vocabulary
with **no decoder extension needed** — attached to the existing `inc64`
document as a pure plumbing smoke test (no cost content, since the
fusion is hard-coded) → constant-count `shl` audit-vocabulary extension
plus backend strength reduction, attached to `shl264` as the first
genuinely cost-selected optimization certificate.  The immediate-form
vocabulary widening (`add/sub r64,imm` for `inc264`-class kernels) is a
later increment in the same trusted-base discipline.  Two smaller facts
worth recording alongside: the width-32 `xor`-zeroing idiom is the
cheapest available compiler cost choice but is backend maturation, not
integration — its optimal encoding is width-32 and therefore outside
the width-64 minimality alphabet entirely; and the backend's width-64
xor lowering is latently undecodable (the flat decoder accepts only
width-32 xor), a mismatch no shipped example currently exercises.

Consequence for the remaining steps: because the integration binds
artifacts only at byte level through opaque self-contained documents,
further fragment widening (step 4) does not interact with the linkage
design and is unblocked independently of it.

The first widening move, immediates, landed in model 2 ahead of the Rattle
comparison because the comparison requires a Linux x86-64 host while the
widening is locally auditable evidence-semantics work — and stable evidence
semantics is itself the precondition for step 3.  Immediate forms exercised
the full discipline end to end: persistent op ids, canonical minimal-length
encodings, a finite declared operand set inside the space declaration,
cost as a non-trivial function of operand values, model-version pinning,
and reason-specific rejection of immediate-space mutations.  Step 2 of the
integration path is now partially discharged: the correctness-basis
comparison ran through the direct-AnTT path (results above), and only the
surface `asm fn` integration remains open.  The second widening move, the
bitwise register-direct operations `and`/`or`/`xor` (op ids 6-8), landed
in model 3 as the first post-comparison step.  Their proof-force-to-
soundness ratio is the best available: the result semantics are exactly
the primitive bitvector operations (`alu_compute` in the Sail model), so
the transliteration adds no new semantic complexity at all, while the
alphabet growth is what makes the minimality content interesting — the
`xor64` kernel's cheaper set must now refute arithmetic-and-bitwise
mixtures that cannot produce xor through any cheaper combination.  The
third widening move, the unary forms `inc`/`dec`/`not`/`neg` (op ids
9-12), landed in model 4 and immediately justified itself: it exposed
that the `inc64` candidate certified minimal in every earlier model was
never the real byte-cost optimum.  The unary forms also exercised a new
wire discipline — the first operand-less instructions, canonically
zero-padded — without touching the flat triple shape.  The
fourth widening move, the bitwise immediate forms `and`/`or`/`xor r64,imm`
(op ids 13-15), landed in model 5 and completed the group1 ALU immediate
fragment: encodings and sign-extension discipline are shared with the
arithmetic forms exactly (the digits are the single `group1_op`
assignment in the Sail model), so the only new content is semantic — and
even that is the primitive bitvector operations again.  The `orimm64`
kernel exercises them through the bit-setting idiom, whose minimality
rests on the constant-generation boundary rather than on encoding length
alone.  The group1 vocabulary is now complete in exactly the forms that
fit this model: of the eight group1 operations, adc and sbb read the
carry flag and cmp writes no register, so add/or/and/sub/xor are the
entire flag-independent register-writing fragment.
The fifth widening move, the constant-count shift `shl r64,imm8` (op id
16), landed in model 6 after the shift analysis decomposed into its
simple part: with a constant count below the width, hardware's
count-dependent flag semantics and modulo-width masking are both
unobservable in a flag-free fragment, and the circuit blast is pure
rewiring — the cheapest possible solver increment.  Logical and
arithmetic right shifts were deliberately not included: no non-degenerate
specification for them exists in the arithmetic fragment (they are
division-like, not multiplication-like), which is exactly the discipline
boundary the kernels enforce.  Multiplication is now analyzed as a
three-part boundary rather than a deferred increment, and the solver
cost that was expected to dominate is not even the binding constraint:

1. *Wire format.*  The entire optimization content of multiplication
   lives in the three-operand `imul r64,r/m64,imm` forms, which compute
   `dst = src * imm` without destroying the source — eliminating the
   `mov` that every two-operand form needs, exactly as real strength
   reduction exploits.  The flat `[op, dst, operand]` wire triple cannot
   express a three-operand instruction; admitting it is a wire-format
   redesign with its own canonicality analysis, not a fragment widening.
2. *Specification irreducibility.*  The one multiplication shape the
   triple can express — two-operand `imul r64,r/m64` — multiplies two
   variables, and multiplication is irreducible in the arithmetic
   fragment: no composition of addition, subtraction, and bitwise
   operations re-expresses a variable product, so no non-degenerate
   specification exists and the kernel discipline itself excludes it.
3. *Solver cost.*  Variable-by-variable bit-blasted multiplication is
   the worst case for the solver pipeline, and the main pipeline's
   decoder stays fail-closed on it today — but constant multiplication,
   the only useful case, degenerates to small shift-add circuits, so the
   solver argument was never the real boundary.  It is listed for
   completeness because it is the reason usually given.

The boundary is documented rather than silent so that a future real
kernel needing three-operand forms triggers a deliberate wire-format
design instead of accreting one.
Memory, loops, branches, calls, and concurrency are not small increments:
they require domain conditions, initialization/aliasing discipline,
control-flow semantics, and resource assumptions that this model
consciously excludes.

## Commands

```sh
cargo build --release --locked --bin optproof
./target/release/optproof generate target/optproof-add64.cbor add64
./target/release/optproof audit target/optproof-add64.cbor
./target/release/optproof generate target/optproof-doubleadd64.cbor doubleadd64
./target/release/optproof audit target/optproof-doubleadd64.cbor
./target/release/optproof generate target/optproof-inc64.cbor inc64
./target/release/optproof audit target/optproof-inc64.cbor
./target/release/optproof generate target/optproof-xor64.cbor xor64
./target/release/optproof audit target/optproof-xor64.cbor
./target/release/optproof generate target/optproof-not64.cbor not64
./target/release/optproof audit target/optproof-not64.cbor
./target/release/optproof generate target/optproof-inc264.cbor inc264
./target/release/optproof audit target/optproof-inc264.cbor
./target/release/optproof generate target/optproof-orimm64.cbor orimm64
./target/release/optproof audit target/optproof-orimm64.cbor
./target/release/optproof generate target/optproof-shl264.cbor shl264
./target/release/optproof audit target/optproof-shl264.cbor
```

The acceptance harness additionally checks byte-determinism, canonical
CBOR roundtrip, positive audit of all eight kernels, and reason-specific rejection
of logical-document mutations: missing or false refutations, artifact-byte
corruption, consistently re-encoded candidate semantics, correctness-proof
rebinding or noncanonical serialization, schema removal, wrong cost model,
schema-valid specification semantics, alphabet reduction, immediate-set
reduction and undeclared immediate operands, unsorted input bindings,
semantic input-register rebinding, and duplicate/noncanonical refutation
evidence.
