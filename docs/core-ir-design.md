# Core IR design: the center of the Amber language specification

This document fixes the design space of Amber's Core IR - the intermediate
language every Amber program compiles through - with the options considered
for each decision, the reasons for the choice made, and the constraints the
choice imposes on later phases.  It follows the 2026-12-14 review, which
asks for the language specification's center to be fixed before further
internal generalization, and it binds the five design principles recorded
there:

1. **Implementation freedom, semantic exactness.**  Instruction selection
   and register allocation keep freedom; operation and memory semantics are
   exactly defined.
2. **Verification information erases completely.**  Types, contracts,
   proofs and verification-only computation leave no trace in released
   execution.
3. **The specification must carry what optimization needs.**  Value ranges,
   dependencies, memory permissions and side effects are representable and
   statically checkable in the language itself.
4. **Generation and checking are separate.**  Whatever AI, compiler or
   optimizer produces is validated by a deterministic checker.
5. **Machine code is the final guarantee target.**  Not source correctness
   alone: the artifact actually distributed and executed is what verifies.

The initial implementation scope is deliberately narrow: x86-64 Linux,
integer arithmetic, single-threaded execution, caller-provided memory.  The
*specification* is general; the *implementation* admits the restriction.
Nothing in the narrow scope may foreclose the general design - that
asymmetry is the point of writing the specification first.

## 0. The architectural fact that shapes everything

Amber already verifies final machine code against contracts artifact-first:
the audit re-decodes the distributed bytes, re-derives obligations, and
checks evidence with a small deterministic checker.  The compiler is
therefore generation-side tooling by construction - it sits next to the AI
and the search machinery, never inside the trusted base.  No matter what
the Core IR looks like, the correctness of the final artifact does not rest
on the compiler being correct; it rests on the audit.

This fact inverts the usual priorities of IR design.  What the Core IR must
provide is not its own trustworthiness but:

- **exact semantics**, so that everything the compiler, the optimizer and
  the evidence generator conclude from IR programs is true;
- **carrying power**, so that contracts, value ranges, memory permissions
  and effects can travel from source through the IR to the evidence the
  audit consumes;
- **evidence productivity**, so that generation can produce independently
  checkable evidence connecting the final machine code to the contract -
  the audit never re-derives it by magic;
- **optimization exposure**, so that a lightweight optimizer plus an AI can
  do together what LLVM does alone - the representation must make value
  dependencies, ranges and aliasing cheap to compute and cheap to check.

What the Core IR explicitly does not need: its own soundness-critical
verification pipeline, binary size or parsing convenience (it is in-memory,
never distributed), or human writeability (humans write surface syntax; AI
writes whatever is convenient).

## 1. Program structure: SSA with block parameters

### Options

- **(a) LLVM-style phi nodes.**  Values merge through pseudo-instructions
  at block heads keyed by predecessor.
- **(b) Block parameters.**  Blocks take typed arguments; branches pass
  values.  Phi nodes become ordinary dataflow.  (MLIR, Cranelift since the
  regalloc2 rewrite, Swift SIL.)
- **(c) Sea of nodes.**  No fixed instruction schedule at all; control as a
  separate sparse graph (HotSpot server compiler).

### Decision: (b) block parameters

Reasons, in weight order:

1. **Loop-carried state is explicit, and that is the verification
   correspondence.**  A natural loop's header parameters ARE the loop
   invariant's free variables - the same recurrence shape the verification
   term language already uses (`Fold` over a step body with an accumulator
   binder).  When evidence generation explains a loop to the audit, the
   block-parameter discipline is the exact intermediate between source and
   the `Fold` recurrences of the proof obligations.  With phi nodes the
   correspondence is implicit in a side table; with block parameters it is
   the program structure itself.
2. **One dataflow invariant instead of two.**  Phi nodes are the only
   instructions whose operands are not where they are used; every pass
   special-cases them.  Block parameters make all value use ordinary:
   branches are the only operations with extended operands, and critical
   edges are a backend concern, not an IR invariant.
3. **Construction and validation are cheap and total.**  Type checking a
   block-parameter body is independent per block; phi validation requires
   predecessor correspondence reasoning.  Principle 3 (statically
   checkable) wants the simplest complete discipline.
4. **The representation is small.**  We do not need sea-of-nodes' sparse
   cleverness because optimization is deliberately lightweight: the design
   centers on explicit information, not on the schedule-independence a sea
   of nodes buys.  Sea of nodes would also obscure exactly the control
   structure the audit's loop evidence mirrors.

Constraint imposed: every pass must maintain the parameter/argument
correspondence; critical-edge splitting becomes part of the machine-lowering
contract, not optional cleanup.

## 2. Types: signless machine integers, mathematical integers at the boundary

### Options

- **(a) Signedness in the type** (`u8` vs `s8`, C/Rust style).
- **(b) Signless fixed-width bitvectors** (`i8`/`i32`/`i64`, LLVM style) -
  operations carry the signedness interpretation.
- **(c) A single machine word type** with width-polymorphic operations.

### Decision: (b), plus verification-only mathematical types

A machine word is bits; signedness is an interpretation some operations
apply to bits.  `i32` values add with one wrapping `add`; `udiv` and `sdiv`
are different operations.  This is exactly the bitvector discipline the
verification foundation already proves against (SMT-LIB fixed-size
bitvectors, sail-x86 semantics): the type discipline the audit checks and
the type discipline the IR uses are the same discipline, so no translation
of integer meaning ever sits between compiler reasoning and checker
reasoning.  Typed-signedness alternatives duplicate operations or insert
representation-independent casts that have no machine content anyway.

Widths: `i1`, `i8`, `i16`, `i32`, `i64` in the initial scope; `i128` and
vector widths are later additions with their own semantic notes.  `i1` is a
real bitvector width, not a boolean type - comparisons produce `i1` and
`select` consumes it.

Alongside machine types, the specification carries **mathematical integers**
`nat`/`int` that never have machine representation.  They exist for lengths,
indices, measures and contract arithmetic - the same split the verification
language already draws.  The bridge is explicit and total: machine values
lift into `nat` by zero-extension semantics; contracts clamp mathematical
results back with checked range obligations.  Erasure (principle 2) makes
these types vanish with the rest of the verification information.

Pointers are not a type.  See the memory section: addresses are machine
integers; what a region *means* is carried by memory-object identity, not by
pointer typing.  This is a deliberate departure from C-like pointer types,
taken because the memory model's content lives in region metadata that type
syntax cannot express anyway.

Constraint imposed: every conversion between widths is an explicit
operation (`zext`, `sext` only where the target semantics actually
sign-extends, `trunc`); the IR has no implicit widening anywhere, matching
exactly the machine discipline the audit checks on x86-64 (32-bit writes
zero the upper half - so `zext` is often free in the backend, which is
optimization information, not semantics).

## 3. Operation semantics: total, with statically discharged preconditions

### Options

- **(a) LLVM-style poison and undef.**  Operations may produce poison on
  constraint violation (signed overflow with `nsw`, division by zero);
  poison propagates and any use is license to miscompile.  Optimizations
  exploit the absence of defined behavior.
- **(b) Totally defined operations.**  Wrapping arithmetic always;
  division by zero defined as some fixed value; every bit pattern
  meaningful everywhere.
- **(c) Total core plus precondition-carrying operations.**  Operations
  that genuinely need preconditions carry them as part of their static
  contract, discharged by the verification machinery at compile time.

### Decision: (c) - no poison, no undef, no implicit undefined behavior

This is the foundational divergence from LLVM and the largest single design
commitment in the language.  Reasons:

1. **Poison is incompatible with artifact-first verification.**  The audit
   verifies what the machine does; poison is a compile-time fiction about
   what the machine need not do.  Every soundness argument in the existing
   pipeline is about exact machine behavior - the xor of a register with
   itself is zero because the ISA says so, not because source-level UB
   licenses it.  Keeping one semantic world (exact, total) from IR to
   machine means the compiler's reasoning and the audit's reasoning never
   diverge in meaning, only in detail level.
2. **The optimization information UB encodes is better represented
   explicitly.**  What `nsw` actually conveys is "the compiler may assume
   this addition does not signed-overflow".  Amber represents that as a
   checkable range fact: the addition carries an optional range assertion,
   which generation must prove and the checker validates.  The information
   content is the same; the soundness mechanism is proof rather than
   license.  This is principle 3 applied to the UB question directly - and
   it is what "using verification results for optimization" means
   operationally.
3. **Total operations make evidence compositional.**  A substitution that
   is valid is valid everywhere; there are no deferred context conditions.
   The congruence/decision machinery in the existing audit already works
   this way because bitvector arithmetic is total.

What this means concretely:

- Arithmetic wraps: `add`/`sub`/`mul` on `iN` are mod-2^N, total, exactly
  machine semantics.  Where wrapping would be a bug, the range/overflow
  information is a checked annotation, not a semantic effect.
- `udiv`/`urem`/`sdiv`/`srem` carry the static precondition *divisor
  nonzero* (and for `sdiv` the INT_MIN/-1 overflow exclusion).  The
  precondition is part of the operation's verification contract; a program
  whose division preconditions cannot be discharged does not compile.  In
  erased code the division is the bare machine division - the proof is gone
  because it was verified.
- Loads and stores carry memory-legality preconditions the same way: every
  memory operation in the initial scope is justified against region
  metadata statically.  There is no "undefined behavior on bad pointer" -
  there is no bad pointer, because the program would not have verified.
  What a caller must establish at a region boundary is a contract
  precondition (Phase 2 details it; the IR shape is fixed here).
- Shift amounts: exactly machine semantics per target (x86 masks the
  count).  This is a semantic exactness decision - the target-specific
  masking is what the machine does and what the audit validates.  Portable
  semantics are a surface-language concern; the Core IR is honest about
  target operations because machine code is the guarantee target anyway.
  (Where portability matters, the surface language inserts the masking
  explicitly - it costs nothing when the machine does it anyway.)

Constraint imposed: because there is no UB, the optimizer may not invent
licenses.  Every strength reduction, range narrowing or dead-write
elimination must be justified by checked facts or by exact bitvector
equivalence.  This is precisely the translation-validation discipline of
Phase 5, and it is why the optimizer can stay lightweight: its correctness
never rests on its own reasoning being trusted.

## 4. Memory: integer addresses over named memory objects

### Options

- **(a) Typed pointers with provenance** (C-like or LLVM-like).
- **(b) Bare integer addresses, one flat memory.**
- **(c) Integer addresses, with every memory operation naming the memory
  object it touches.**

### Decision: (c)

The verification already reasons over symbolic memory objects (`mem0` and
friends) with region permissions, initialization tracking and frame rules.
The IR adopts that structure directly: `load8 mem, addr` reads memory object
`mem` at integer address `addr`; the object is a compile-time identity, not
a runtime value.  Inside one memory object, addresses are ordinary `i64`.

Why not typed pointers: the properties that matter - which region, which
permissions, which initialization, no-overlap - are relational facts about
regions, not properties of individual pointer values, so a pointer type
would either be a lie or a bolted-on annotation anyway.  Why not flat
memory: object identity is the cheapest possible aliasing information, and
it is exactly what the audit's frame rule consumes - erasing it at IR level
would force the optimizer to re-infer what the source already knew.

Within-object arithmetic is free integer arithmetic; the legality content
is in the preconditions attached to the memory operations, discharged
against region extents.  Regions themselves - base, length, permissions,
initialization, splitting - are Phase 2's surface; the IR already names
what they attach to.

Constraint imposed: memory-object identity must survive compilation until
evidence generation; object merging/splitting transformations are
verification-visible events, not silent rewrites.

## 5. Control flow: explicit CFG, natural loops in the initial scope

### Options

- **(a) Structured control only** (wasm-like nested blocks).
- **(b) Unrestricted CFG.**
- **(c) CFG with a reducibility expectation in the initial implementation.**

### Decision: (c), with semantics defined for general CFGs

The IR semantics is defined for arbitrary control flow - a CFG has exact
meaning regardless of shape, and principle 1 forbids vague semantics
anywhere.  The initial implementation restricts itself to single-entry
natural loops because that is what the verification pipeline proves
(inductive invariants over natural loops with termination measures), and
because irreducible control almost never occurs outside handwritten
assembly.  Rejection of irreducible control is an implementation
restriction, documented as such - not a semantic hole.

Calls are direct; the call graph is acyclic in the initial scope (recursion
needs termination arguments the phase roadmap defers).  There are no
exceptions and no indirect branches in the initial scope; both are general
design concerns with exact semantics reserved (indirect control transfer is
a target-modeled operation when it arrives, never a semantic wildcard).

Constraint imposed: the loop-evidence correspondence (block parameters as
loop-carried state, Section 1) holds exactly for natural loops - evidence
generation for anything else is deferred work, which is the honest reason
for the restriction.

## 6. The operation vocabulary of the initial scope

Fixed by the constraints (x86-64 Linux, integers, single thread, caller
memory) and by what the verification foundation already decides:

- arithmetic: `add` `sub` `mul` `and` `or` `xor` `not` `shl` `shr` `sar`
  per width, total wrapping/masking semantics;
- division family with preconditions as in Section 3;
- comparisons producing `i1`: unsigned/signed orderings and equality -
  signedness lives here because comparison is where it is real;
- `select` on `i1` - total, both arms evaluated in semantics (machine
  lowering chooses cmov or branch by cost, principle 1);
- width conversions `zext`/`trunc` explicit; `sext` only as target
  semantics dictates;
- `load8`/`store8` initially, wider memory accesses as multi-byte exact
  compositions (the verification already composes byte access; wider
  machine accesses are backend selections);
- `call` direct, with callee contract substitution exactly as the existing
  composition audit defines;
- target-specific operations: see Section 7.

Nothing else.  Every operation in this list already has exact bitvector or
memory semantics in the audit foundation - the IR inherits them verbatim,
which is the point of the design.

## 7. Target-specific operations: semantics by ISA reference

The current package system already admits hand-written exact assembly
implementations with byte-level annotations; the Core IR replaces neither
that freedom nor its exactness.  A target-specific operation is an IR
operation whose semantics is defined by reference to the ISA model - the
sail-x86 transliteration already in the tree - constrained as follows:

1. its semantics must be exactly statable in the verification term
   language (bitvector expressions, memory folds);
2. its use must not violate memory discipline (memory-affecting target
   operations declare their effects in the same region vocabulary);
3. its encoding constraints are part of its definition, so instruction
   selection is never surprised by what the operation means.

This is the mechanism by which the compiler and the AI escape the portable
vocabulary without escaping verifiability: the escape is still exact.
Examples in the initial scope: the x86 zero-upper-half write discipline,
flag-reading idioms (cmp/cmov chains), rep-prefixed byte operations when
their semantics enter the model.  What is *not* a target-specific operation:
anything whose semantics cannot be stated exactly.  That is not a
restriction in practice - it is the definition of the vocabulary growing
with the ISA model, which is how the existing pipeline already grew.

## 8. Optimization information as checked annotation

Principle 3 requires the language to statically represent what optimization
needs.  The Core IR carries:

- **value ranges** on operations and block parameters (subset-of-width
  intervals initially), stated as assertions generation must prove and
  checking validates - the replacement for `nsw`/`nuw` licenses;
- **memory-object identity and region metadata** (Section 4) - aliasing
  information by construction;
- **effects** at call boundaries: which objects a call reads/writes,
  derived from callee contracts, never annotated unchecked (the existing
  composition audit already enforces exactly this);
- **purity/termination facts** where generation proves them, since total
  semantics makes them ordinary theorems rather than licenses.

The discipline is uniform: annotations are claims, claims are obligations,
obligations are checked.  An optimization that relies on a fact carries the
obligation to whoever validates the transformation.  The lightweight
optimizer thus never needs its own correctness argument - only the checker
does, and the checker is already the trusted base.

## 9. Erasure and codegen freedom

Erasure (principle 2) is structural, not hopeful: mathematical integers,
contracts, measures, ghost state, range annotations and memory-object
metadata have no machine representation, so lowering erases them by
construction.  What remains is machine-typed operations over `iN` values
and bytes in memory.  The backend then has exactly the freedom principle 1
grants: instruction selection by cost, register allocation by any correct
algorithm, scheduling within dataflow.  The audit does not care how the
bytes arose - it verifies them against the contract - so backend cleverness
is free of proof burden, exactly as it should be.

## 10. Determinism

The compiler is deterministic: same input, same bytes.  SSA value numbering
is canonical construction order, memory objects and symbols intern
canonically, hash-consing keys iteration never leaks into output order.
This is the same reproducibility discipline the certificate pipeline
already maintains, extended over compilation - AI-driven development wants
byte-identical regeneration to be the normal case, so that review diffs and
audit caches are meaningful.

## 11. Options explicitly rejected, with reasons

| rejected | why |
|---|---|
| poison/undef semantics | incompatible with artifact-first exact verification; replaced by checked annotations (Section 3) |
| phi nodes | inferior loop correspondence, redundant invariant (Section 1) |
| typed pointers | region facts are relational, not per-value; object identity carries the content (Section 4) |
| signedness in integer types | machine words are bits; duplicates operations without semantic gain (Section 2) |
| sea of nodes | hides the control structure loop evidence mirrors; optimizer is deliberately lightweight (Section 1) |
| structured-only control | machine code is unstructured; the IR must lower toward it without semantic invention (Section 5) |
| implicit width conversion | violates exactness; the machine never widens silently, so the IR does not either |
| IR-level verification pipeline | duplication: the artifact-first audit already covers compilation correctness; the IR is generation-side (Section 0) |

## 12. Open questions the design deliberately leaves open

1. **Surface syntax.**  This document fixes semantics, not concrete syntax;
   the surface language is a later design (humans and AI both write it, so
   its constraints are ergonomic as well as formal).
2. **Vector widths and SIMD.**  The affine lane algebra is understood from
   the PNG work, but the general vector type discipline is deferred.
3. **Recursion and indirect control.**  Semantics reserved; needs
   termination and target-model work before entering the implementation
   scope.
4. **Multi-target portable semantics.**  x86-64 first by constraint; wasm
   is the natural second because the pipeline already models it, but the
   portable/target-specific boundary is a semantic decision per operation,
   not a flag.
5. **The exact annotation syntax for ranges/effects.**  The semantic
   content is fixed; the concrete encoding follows the certificate format's
   evolution rather than inventing a parallel notation.

## 13. What the small implementation example must demonstrate

The companion proof-of-concept exercises the design end to end at the
smallest honest scale: a handful of integer operations over the type
discipline of Section 2, compiled to x86-64 machine code, with the result
audited through the existing independent pipeline.  Its success condition
is the architectural one of Section 0: the compiler pipeline is
generation-side, and acceptance is decided by the artifact-first audit
with no trust in the compiler - the same discipline the system already
runs on, now driven through the Core IR instead of handwritten assembly.

### Status: implemented and validated

The proof of concept exists and passes its acceptance gate
(`tests/coreir_poc.py`):

- `src/coreir.rs` - the Core IR of Sections 1-4 at the initial scale:
  signless machine types (i1/i8/i32/i64), SSA with block parameters,
  total wrapping arithmetic, memory operations naming their memory
  object, and the static type checker of Section 5 - width exactness,
  explicit extension/truncation, SSA uniqueness and dominance, branch
  argument discipline, all enforced as construction-time rejection.
  Fourteen unit tests pin the example's well-formedness and thirteen
  classes of malformed-IR rejection.
- `src/coreir_x86.rs` - the x86-64 backend: backward-dataflow liveness,
  linear-scan register allocation with honest rejection on pressure,
  comparison/branch and comparison/select fusion (the only i1
  consumption the machine vocabulary supports), constant
  rematerialization, inc/dec fusion,
  parallel-copy resolution through a scratch register, critical-edge
  splitting through trampolines, and the backend's own branch-displacement
  resolution.  Narrow unsigned-less-than comparisons fuse through the
  exact width-32 `cmp` plus near `jb`/`jae` vocabulary; i64 unsigned
  comparison is rejected rather than truncated.  Selection on `i1` -
  Section 6's total both-arms-evaluated operation - lowers through the
  `cmp`/`cmov` chain whose semantics the audit already validates in the
  hand-written filter migrations: it is the ONLY shape data-dependent
  values can take, because the bounded control-flow discipline admits
  no input-dependent branch.  The select fusion is the branch's
  discipline tightened for the mid-block position - the comparison
  immediately precedes the select and feeds nothing else - and the
  uniform scratch-register sequence answers every aliasing case the
  allocator can produce.  Width-64 selection rejects rather than
  truncating through the width-32 cmov.  Signedness enters through
  exactly one shape: the sign test `slt(x, 0)` at width 32 lowers to
  the width-32 `test` plus `cmovs` chain the hand-written Paeth
  absolute-difference migrations validate - the width of the test is
  the semantics, since the width-64 form latches bit 63, which a
  zero-extended width-32 value never sets, and the certificate
  generation audit proved it by refusing the first lowering's dead
  condition.  A general signed comparison is the SF-xor-OF discipline
  of `cmovl`/`cmovge`, which the decode vocabulary does not carry;
  a sign-conditioned branch does not exist in the branch vocabulary
  at all.  Every unsupported shape is an honest error, never a guess.
- `src/bin/coreirgen.rs` - the compiler driver: type-checks the sum32
  byte-summation loops (the countdown natural-loop shape of Section 1
  and its forward-counter counterpart), lowers them, and emits the
  byte-annotated implementation text plus the contract-set policy draft.
- The end-to-end pins, all passing on the development host: the
  independent assembler's revalidation of every byte annotation; the
  backend's flat machine bytes byte-identical to the assembler's .text;
  the independent bounded audit verifying the artifact without ever
  seeing the IR; the off-by-one result contract refuted with a replay
  witness; single-byte corruption of the artifact never verifying.  The
  forward-counter artifact additionally pins the unsigned-branch edge
  polarity end to end: its bounded audit verifies, compiler-derived
  evidence certifies and independently audits, inverting `jae` to `jb`
  is rejected by both proof disciplines, and one-byte-short fold
  evidence is refused.

The forward example is the first non-countdown clock in the evidence
derivation.  Its ghost annotation says explicitly that the SSA index is
a forward clock; the derivation resolves the head branch as
`ult(index, limit)`, forms the trip count `limit - initial`, and emits
only ordinary audit evidence - natural register correspondences, range
bounds, the fold fact, and a decreasing measure.  Nothing about the
surface clock form is trusted by the audit.  Because the index lives in
a width-32 machine register, the universal-natural contract is false in
general: after 2^32 iterations the low-width increment wraps.  certgen
therefore first attempts the stronger universal proof and then retries
the spec's exact bounded length domain.  The emitted forward contract
carries `length 0..=64` explicitly; the audit trusts that contract, not
the retry.

The clamp example is the first data-dependent value computation in the
initial scope: output byte k is `min(input(k), 200)`, a map whose body
selects on an unsigned comparison.  It exists to demonstrate exactly one
architectural fact - data dependence never becomes control flow.  The
spec language already said so (`Select32` serves the hand-written
filter migrations) and the audit already proves so (the cmov semantics
those migrations verify against); the Core IR is where the two ends
meet for generated code.  The IR writes the natural polarity
`select(ult(x, cap), x, cap)`; the machine chain emits `cmovae`, whose
complement sense is absorbed by which arm is the default; and the
spec is written in the machine's own polarity
`select32(ule32(cap, x), cap, x)` - the same mathematical function,
structurally aligned for the congruence closure that must match them.
Its bounded audit verifies, compiler-derived evidence certifies and
independently audits, the concrete instruction model caps adversarial
byte choices exactly at the boundary values, and mutating the cmov's
opcode byte never audits.

The average map is the first shift the compiler emits: output byte k is
the floored half of `input(k) + previous(k)`, the mathematical heart of
the PNG average filter stripped of its serial row dependency.  The
halving lowers to the exact width-32 machine shift - the spec language's
`shr32one` is precisely that operation, the sum of two zero-extended
bytes cannot overflow width 32, and zero-extension means no mask follows
the shift - so the computation is exact end to end, and the evidence
machinery is the up filter's own: a new arithmetic operation entered the
pipeline without one new piece of evidence machinery.  The increment did
close a latent decoder gap the shift exposed: the custom-entry decoder
now validates shift counts against the width's unmasked range on every
path (a count the hardware masks away is not the division the proof
arithmetic describes) and reads the extended-register forms the
allocator must be free to produce.  Its bounded audit verifies,
compiler-derived evidence certifies and independently audits, and the
concrete instruction model floors odd sums exactly at the boundary
values.

The absolute-difference map is the first sign-sensitive computation
the compiler emits: output byte k is `|input(k) - previous(k)|`, the
pixel-wise frame difference of the video coding primitive and the
arithmetic heart of the PNG Paeth predictor stripped to its core.
The absolute difference is the sign-test idiom exactly as the
hand-written Paeth migrations compute it - forward difference,
backward difference, select on the sign - and the spec writes the
same idiom in slice primitives, the sign bit as `shr32(fwd, 31)`,
the audit's own extraction representation.  Artifact and contract
therefore meet structurally in the congruence closure with no new
reasoning anywhere: the cmovs chain's semantics is execution-driven
certified against the independent min/max reference in the
verification foundation, the byte envelope the idiom's correctness
turns on is unconditional for zero-extended byte operands, and the
evidence machinery is once again the up filter's own.  The increment
validated the audit in the other direction as well: the first
lowering emitted the width-64 test form, whose sign flag reads bit
63 of a zero-extended value - always zero, a silently dead condition
computing the wrong arithmetic - and certgen refused the preservation
obligation before any certificate existed.  Both the polarity flip
(cmovs to cmovnz) and the width flip (the width-64 test) are pinned
as semantic negatives in the acceptance harness.  Its bounded audit
verifies, compiler-derived evidence certifies and independently
audits, and the concrete instruction model answers the exact absolute
difference across every sign boundary case.

The scan map is the first recurrence the compiler emits: output byte k
is the cumulative byte sum of input positions 0..=k, the PNG sub
filter at unit stride stripped to its arithmetic heart.  The scan is
the shape the pointwise maps cannot express - every output depends on
every earlier input - yet it entered the pipeline with no new evidence
machinery at all, because the recurrence rides a register: the loop
carries the running width-32 sum exactly as the contract's own fold
accumulates it, and nothing reads the output back, so the memory
discipline is the pointwise maps' own unchanged.  The spec writes the
scan as the stride-one shape of the hand-written sub4 certificate, a
named fold whose bound is the map position plus one - the output at k
IS the recurrence taken to k+1 - and the two loop correspondences the
evidence language already had meet in it: the accumulator partial
fold of sum32 and the positional output map of mapinc share one
recurrence key, the audit's fold-unfolding congruence closing the
recurrence step exactly as it does for the hand-written scan
certificates.  The derivation resolves the accumulator template out
of the contract's own map postcondition - the definition cannot
translate at empty scope precisely because its bound is the map
binder's arithmetic - generation-side reuse, never trust.  Its
bounded audit verifies, compiler-derived evidence certifies and
independently audits, the concrete instruction model answers the
exact modular cumulative sum across repeated byte-width wraps, and
both the sign-flipped accumulation and the off-by-one fold bound are
pinned as semantic negatives in the acceptance harness.

The subscan is the first memory-carried recurrence the compiler
emits: the scanmap contract exactly - output byte k is the
cumulative byte sum of input positions 0..=k - but computed the way
the PNG sub filter actually computes it.  A straight-line peel
copies the first input byte to the first output position, and the
loop reads the output byte one position back through a trailing
cursor, adds the input byte at width 32, and stores the low byte.
The recurrence rides memory, not a register, so the evidence
carries no accumulator correspondence at all - and nothing else
about the contract changes, because the readback is the
implementation's own business.  What makes the shape sound is not
anything the compiler says: it is the audit's write-chain
discipline, which forwards the byte the machine itself wrote and
closes the recurrence step through the same fold-unfolding
congruence the register-carried scan uses.  The increment landed
through three generation-side pieces, no audit change anywhere.
The compile-time memory discipline admitted the readback as the
documented approximation it already was - a loop's map
correspondence initializes its object for the blocks the loop
reaches, exactly the write-before-read ordering the sequential-loop
discipline already keyed on, with coverage left where it always
was: the artifact audit decides whether the reads consume bytes
the writes established, and it does, positionally.  The evidence
derivation reads the map frontier off the machine's own store:
the length is the write cursor's displacement from the object
base, intercept included - i+1 for the peeled scan where the
pointwise maps carry bare i - and the understated length is pinned
as a semantic negative, because the readback position is covered
by exactly that one extra position and the preservation obligation
collapses without it.  And the peel itself is ordinary
straight-line code, its memory accesses justified by the entry
length precondition the contract's length domain guarantees.  The
bounded pointwise audit is not a leg of this shape: unrolling a
recurrence positionally means every output depends on the whole
prefix through memory, the quadratic shape the memory-mediated
dependent-loop copy already documents as beyond the bounded
discipline - the inductive audit is the proof of the recurrence,
which is exactly what the evidence machinery exists for.
Compiler-derived evidence certifies and independently audits
solver-less, the concrete instruction model answers the exact
modular cumulative sum byte-for-byte identical to the
register-carried implementation, and the subtracting readback
recurrence is pinned as a semantic negative alongside the
understated frontier.

The subscan4 is the strided recurrence: the PNG sub filter at
bytes-per-pixel four exactly as the hand-written sub4 certificate
carries it.  The peel copies four positions straight-line - on each
lane the scan's first step is the byte alone - the loop trails the
write cursor by the stride, and the contract is the lane-decomposed
fold verbatim: the position decomposes into lane and step through
the division arithmetic, and the audit's congruence closes the
recurrence step exactly as it does for the hand-written machine.
Nothing in the derivation machinery is stride-aware: the stride
lives in the affine intercepts the solver already carries, the
write frontier is i+4 by the same store-cursor discipline, and the
memory readback is the same documented approximation.  The stride
is also the row width of the real filters - the vertical readback
of the up and average predictors is this exact shape at a larger
constant - so the increment is the recurrence machinery's
generality proof, not another special case.  Compiler-derived
evidence certifies and independently audits solver-less, the
concrete instruction model answers the exact lane-wise modular
cumulative sum, and the subtracting recurrence and the understated
frontier are pinned as semantic negatives exactly as at unit
stride.

The avgscan is the first non-telescoping recurrence: the arithmetic
heart of the PNG average predictor, exactly the certificate shape the
hand-written avg migration carries.  Every recurrence before it
telescopes - the scan folds sum input positions only, so the
recurrence step is the fold-unfolding congruence exactly.  The
average's fold step mixes the input byte with the accumulator's own
halved value, shr32one(and32(acc, 255)), and nothing about it is a
sum.  The machine is the register-carried shape of the scan map: the
accumulator lives in a register across the loop, masked and halved at
width 32 each iteration exactly as the spec step reads, and only the
stored byte is truncated.  Because the mask narrows the accumulator
BEFORE the halve, no truncation ever sits inside the recurrence path
and the fold-unfolding congruence closes syntactically - the mask
placement is exactly the spec design the hand-written migration
validates.  (The memory-carried shape of the same contract is the
avgfilter increment below: what the v19 audit could not close - the
shift does not commute with truncation, so a readback byte could not
substitute for the accumulator - the byte-mask congruence bridge
closes exactly, the two spellings of one bitwise function meeting
across the equality question where no boundedness lemma was ever
needed.  The probe that established the v19 boundary is why this
increment exists in this form, and the register-carried shape remains
the one the bounded discipline can verify pointwise.)  Two backend
additions serve it: and-with-immediate
lowering mirrors the artifact vocabulary's mask-dependent canonical
encoding discipline - the sign-extending short form is a different
operation for byte extraction, so the long form is canonical exactly
there - and the count-one shift emission mirrors the
register-dependent canonical encoding the exact-encoding check
resolves, the two-byte short form real assemblers prefer existing in
the vocabulary for exactly the registers the hand-written migrations
were assembled with.  Compiler-derived evidence certifies and
independently audits solver-less, the concrete instruction model
answers the exact masked-halved recurrence byte-for-byte, and the
bit-dropping mask, the quartering shift, and the off-by-one fold
bound are pinned as semantic negatives - the mask mutation the pin
unique to the non-telescoping shape, since the scan recurrences carry
no mask in the recurrence path at all.

The avgfilter is the memory-carried nonlinear recurrence: the true
PNG average-predictor shape, the same contract as the avgscan
computed the way the filter actually computes it.  The loop reads
its own output byte one position back through a trailing cursor,
halves it at width 32, adds the input byte, and stores the low byte;
a straight-line peel writes the first position, exactly the subscan's
shape with the halve in the recurrence.  No mask instruction exists
anywhere in the recurrence path, and none is needed: the readback
byte is a byte already, so the zext-of-trunc the load semantics
produces is bit-for-bit the spec's mask - and the byte-mask
congruence bridge compares the two spellings through their operands,
joining the machine arithmetic with the unfolded fold step without
rewriting either spelling anywhere.  (The canonicalization first
shipped as a simplifier rewrite and the rows certificates broke -
identical inputs, divergent searches, the rewrite perturbing
intermediates across the fragile congruence - which is why the join
lives in the congruence and never in the simplifier.)  The audit
extension the shape turns on is the bridge plus one simplifier rule
of the pure constant-evaluation class: the bitvector and-literal
folding the peel's base case needed - the empty prefix fold
eliminating to the zero accumulator, the mask over that literal
having to collapse before the shift identity and the additive zero
can cascade the unfolded step to the plain input byte.  What no
hand-written
certificate in the corpus ever closed inductively - the multi-row
stream migrations unroll their recurrences positionally, one inline
fold per output position - the compiler now certifies with a
machine-checked inductive invariant: the first memory-carried
nonlinear recurrence proved this way anywhere in the project.  The
evidence derivation is the subscan machinery verbatim - no
accumulator correspondence, the write frontier i+1, the
peel-intercepted cursors - because the recurrence arithmetic lives
in the stored value and never in the control flow, the derivation
recurrence-independent exactly as designed.  Compiler-derived
evidence certifies and independently audits solver-less, the
concrete instruction model agrees byte-for-byte with the
register-carried implementation on the same adversarial input - one
contract, two implementations, the mask discipline making the
accumulator byte-bounded either way - and the negatives pin each
load-bearing piece: the quartering shift mutating the recurrence
arithmetic, the understated write frontier uncovering the readback
position, and the after-halve mask contract - the spec design
inverted - which the true machine can never satisfy because the
halve would observe bits the mask discards.

The deliberately honest limitations of the initial backend - no
spilling, no general truncation lowering, entry ABI of at most the
contract-bounded parameters described in the module header - are
documented in the module headers and fail closed.  Conditional branches
are no longer range-limited: the resolution widens iteratively, a
displacement exceeding the rel8 range rewriting the branch text to the
near mnemonic and repeating the layout - monotone and bounded, with the
artifact pipeline's assembler resolving exactly the same mnemonics, the
two derivations agreeing as they always must.  The three-level cube copy
lowers through exactly this path, its outermost back edge a near jump.
