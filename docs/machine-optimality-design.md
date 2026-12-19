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

## Model version 2 scope

The implementation space is intentionally tiny but no longer register-only:

- width-64 register-direct `mov`, `add`, and `sub` plus the immediate
  forms `add r64,imm`, `sub r64,imm`, and `mov r64,imm32`;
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
has no imm8 form.  Cost is therefore a non-trivial function of the operand
value, exactly as in real code size optimization.  The implementation
space contains abstract instructions, never alternate encodings of the
same instruction.

Model version 1 (register-direct forms only) is superseded: additive op
ids keep old documents decodable in principle, but the audit accepts only
the current model version so that every document pins the exact vocabulary
its minimality statement quantifies over.

Flags written by `add` and `sub` are irrelevant in model 2 because no
instruction in the vocabulary reads flags.  The straight-line semantics
ends before control-transfer behavior; nothing is claimed about stack
layout, loader behavior, or normal termination of a linked binary.

Three built-in kernels exercise the pipeline:

| kernel | candidate before `ret` | cheaper set | evidence result |
|---|---|---:|---|
| `add64` | `mov rax,rdi; add rax,rsi` | 46 programs | all concretely refuted |
| `doubleadd64` | `mov rax,rdi; add rax,rdi; add rax,rsi` | 2089 programs | all concretely refuted |
| `inc64` | `mov rax,rdi; add rax,1` | 775 programs | all concretely refuted |

The `inc64` candidate is the first one that itself uses an immediate
form.  Its cheaper set is interesting because it contains every
register-only two-instruction program (729 of them): none can produce the
constant 1 at all, which is exactly why the immediate in the declared set
is what makes the candidate reachable.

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
| cost basis | exact encoded bytes in cost model 1 | external measurement or separately stated cost analysis |
| artifact relation | exact candidate bytes in evidence | assembly body embedded in a Rattle proof/build context |
| trusted boundary | small Rust audit plus bitvector/LRAT checker | AnTT kernel and whatever portions of its elaborator/environment the experiment relies on |

The first concrete `add64` comparison fixture should use the same ordered
body on both sides: `mov rax (reg rdi)`, `add rax (reg rsi)`, `ret`.  In
Amber model 2 those bytes are exactly `4889f84801f0c3` (the register-direct
encodings are unchanged from model 1).  The
`doubleadd64` bytes are `4889f84801f84801f0c3`.  Rattle's surface fixture
still has to be compiled and audited on Linux before any correspondence is
claimed; this paragraph fixes the intended fixture, not a compatibility
result.

Rattle execution requires Linux x86-64 and its Bazel/bootstrap toolchain.
The source-inspection baseline is public commit
`3237c1496bb7566637d2bacf51c67d8c984d4e56`; no Rattle binary, proof kernel,
or generated artifact has been executed here.  On the Windows development
host that comparison remains `not_run`; it is a CI or Linux-host experiment.
The Amber-side evidence format does not depend on that experiment and must
not be weakened to match whatever Rattle proves most easily.

A successful comparison should report at least:

1. the contract and instruction bytes used on both sides;
2. proof-authoring or proof-generation effort;
3. proof-checking time and memory;
4. behavior when the candidate is mutated;
5. whether resource/termination and cost are part of the theorem or only
   external measurements;
6. exactly which trusted components each result relies on.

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

The first widening move, immediates, landed in model 2 ahead of the Rattle
comparison because the comparison requires a Linux x86-64 host while the
widening is locally auditable evidence-semantics work — and stable evidence
semantics is itself the precondition for step 3.  Immediate forms exercised
the full discipline end to end: persistent op ids, canonical minimal-length
encodings, a finite declared operand set inside the space declaration,
cost as a non-trivial function of operand values, model-version pinning,
and reason-specific rejection of immediate-space mutations.  Further
widening should wait for the comparison rather than accumulating
uncontrolled fragment growth.  The next candidates by proof-force-to-
soundness ratio are a few additional register-direct integer operations.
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
```

The acceptance harness additionally checks byte-determinism, canonical
CBOR roundtrip, positive audit of all three kernels, and reason-specific rejection
of logical-document mutations: missing or false refutations, artifact-byte
corruption, consistently re-encoded candidate semantics, correctness-proof
rebinding or noncanonical serialization, schema removal, wrong cost model,
schema-valid specification semantics, alphabet reduction, immediate-set
reduction and undeclared immediate operands, unsorted input bindings,
semantic input-register rebinding, and duplicate/noncanonical refutation
evidence.
