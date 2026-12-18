# Regions, effects, and function contracts: the memory and composition discipline of Amber

This document fixes the design space of Phase 2 of the language roadmap -
regions, effects, and function contracts - with the options considered for
each decision, the reasons for the choice made, and the constraints the
choice imposes on later phases.  It continues `core-ir-design.md`, whose
Section 4 already fixed the irreducible kernel: memory operations name
their memory object, and addresses inside an object are ordinary machine
integers.  Everything here is about what attaches to that kernel - the
compile-time resource discipline the 2026-12-14 review calls for under
Phase 2: general functions, memory safety, non-overlap, preconditions and
postconditions, ghost code.

The five design principles of the review bind every decision, and two of
them dominate this phase:

- **Verification information erases completely.**  Regions, permissions,
  effects, contracts, measures, ghost state - none of it has machine
  representation.  This document is, in large part, the design of *why
  that erasure is sound*.
- **Machine code is the final guarantee target.**  Nothing in this
  document is a trust extension.  The compile-time discipline is
  generation-side static checking; the artifact-first audit re-validates
  the machine code against the contract.  The point of the discipline is
  not to be believed - it is to make programs that verify, and to make
  the evidence the audit consumes cheap to produce.

## 0. What is being designed, and what is not

Three different things are easy to confuse under the word "memory safety",
and the design depends on keeping them separate:

1. **The artifact guarantee.**  The machine code actually distributed
   reads and writes only what its contract permits.  This is established
   by the audit on the final bytes - already running in the existing
   pipeline - and this document changes nothing about it.
2. **The language-level static discipline.**  A compile-time rejection
   of programs whose memory use cannot be justified - before machine
   code is ever generated.  This is new design, and it is most of this
   document.  It is generation-side: its purpose is evidence productivity
   and programmer feedback, not assurance.  A bug in it cannot produce an
   incorrect *guarantee*, because the audit does not trust it - but a bug
   in it can waste a verification budget or mislead a programmer, so it
   is designed to be small, deterministic and total.
3. **The contract language.**  The shared vocabulary in which a function
   states what it needs and what it establishes.  This is the trust
   interface: the compiler reasons about it, the evidence generator
   produces against it, the audit validates machine code against it.
   Its semantics must be exact above everything else, because it is the
   one artifact all three consumers share.

What is deliberately not designed here: allocation (the initial scope has
caller-provided memory only; dynamic memory is Phase 6), concurrency
(single-threaded initial scope), and type polymorphism (Section 7 fixes
what "general functions" means instead).

## 1. Memory objects and regions: the two-level model

### Options

- **(a) One flat memory, all legality per-address.**  Every access
  justified individually against a global memory state.
- **(b) Typed pointers carrying their region.**  The C++/Rust shape:
  provenance in the pointer value.
- **(c) Two levels: memory objects as allocation identities, regions as
  extents with permissions inside them.**  Objects are compile-time
  identities; regions are compile-time resource facts over objects.

### Decision: (c), exactly the existing verification vocabulary

The audit already reasons over `mem0`-style memory objects with region
extents `[base, base+length)`, permissions and initialization flags, and
it decides legality with solver-less linear arithmetic over natural
sorts.  The language adopts that vocabulary unchanged, for the same
reason the Core IR adopted signless bitvectors: the discipline the
compiler checks and the discipline the audit checks must be the same
discipline, or a translation of meaning sits between them.

The two levels carry different content and must not be merged:

- **A memory object** is an allocation identity - in the initial scope,
  the caller-provided input object, output object, or scratch object.
  Object identity is the cheapest aliasing fact in existence: distinct
  objects never overlap, by construction.  This is a property of the
  *object*, decidable in zero arithmetic.
- **A region** is an extent `[base, base+length)` inside one object,
  with read/write permissions and initialization state.  Base and length
  are mathematical naturals - the verification-only types of Core IR
  Section 2 - so region arithmetic is exact mathematical reasoning, never
  machine arithmetic with wraparound.  Regions inside one object can
  overlap; disjointness there is real arithmetic content.

Why not typed pointers: the facts that matter - which object, which
extent, which permissions - are relational facts over regions, not
intrinsic properties of one address value.  A pointer type carrying them
would be a bolted-on annotation of exactly this shape, one conceptual
level heavier for the same content.  Why not flat memory: object identity
is free aliasing information that flatness throws away and forces the
optimizer to re-infer.

Constraint imposed: region metadata must flow through compilation as
first-class compile-time structure.  Any transformation that merges,
splits, or re-anchors regions is a verification-visible event, exactly
as Core IR Section 4 already constrained.

## 2. Regions are resources: the split/frame/handoff discipline

The central design question of Phase 2: *where do regions live in the
program structure?*

### Options

- **(a) Ambient memory correctness.**  Every memory operation checked
  against a global fact database at its program point (separation-logic-
  style prover assistance, or Boogie-style inline annotations).
- **(b) Regions as linear resources threaded through the program.**
  Operations consume and produce region facts; splitting is explicit;
  a function's regions at entry are its precondition, at exit its
  postcondition frame.
- **(c) Regions as contract-boundary objects only.**  Inside a function,
  unchecked raw memory; regions exist solely at call boundaries.

### Decision: (b), with the linearity enforced statically and erased entirely

A region fact is a compile-time resource: it exists at a program point
because some operation produced it, and it ceases to exist because some
operation consumed it.  The discipline:

- **Entry**: the function's parameters arrive with the regions its
  contract declares - the caller established them, and the callee may
  rely on them exactly as stated.  This is the precondition's memory
  component.
- **Split**: `split(region, offset)` produces two adjacent regions, the
  existing proof-producing operation.  Legality (`offset <= length`) is
  decided in the linear fragment at compile time; failure is rejection.
- **Frame**: memory operations consume the region fact covering their
  extent - checked by `access_within` in the linear fragment.  The
  consuming operation does not destroy the region: reading borrows it,
  writing through a writable region preserves it.  Linearity matters at
  one point only: a region handed to a call is unavailable to the caller
  for the call's duration in exactly the permissions the callee
  contract declares.
- **Exit**: the regions the contract promises the caller - including
  initialization states the function established - must be derivable
  from what the function holds.  This is the postcondition's memory
  component.

Why not ambient (a): a global fact database makes every program point's
justification implicit and every pass responsible for maintaining
invisible state.  The resource threading makes dependencies explicit in
the IR's dataflow - which is principle 3 (the language statically
represents what optimization needs) applied to memory.  Why not
boundary-only (c): it forfeits the static discipline inside the function,
which is exactly where loops split buffers and where the programmer needs
the machine-checked feedback.

The erased-machine consequence: since regions are compile-time resources
with no machine representation, region operations compile to *nothing*.
Not to cheap code - to no code.  A split is bookkeeping; a frame check is
a check; a handoff is the call itself.  This is principle 2 in its
purest form, and it is sound precisely because the machine operations
that remain - the actual loads and stores - are re-validated against the
contract by the audit on the final bytes.

Constraint imposed: the IR needs a compile-time value domain for region
facts, parallel to and separate from the machine value domain.  Section 5
(ghost code) fixes that domain's discipline.

## 3. Non-overlap: disjointness as checked structure

Non-overlap is the load-bearing fact of memory reasoning: write
independence, frame rules, and substitution composition all reduce to it.

### Decision: disjointness is proven at construction, never assumed

The existing audit already embodies the discipline this design adopts
language-wide: a `RegionSet` is a proof object - construction checks
every pair for decidable disjointness in the linear fragment, and pairs
that do not decide are rejected.  Adopting it as the language rule:

1. **A function's memory footprint is a disjoint region set.**  The
   contract's regions are pairwise disjoint by construction or the
   contract does not exist.  The caller-instantiation of disjointness
   follows because disjointness is preserved under the substitution the
   call performs (arithmetic facts substitute pointwise).
2. **Writable regions are exclusive.**  Write permission over an extent
   exists in exactly one place at a time - the linearity of Section 2
   enforced at region granularity.  Shared mutable memory is not a
   restricted case of this model; it is outside the model, a Phase 6
   concern with its own semantics.
3. **Distinct memory objects are disjoint for free.**  Object identity
   carries the fact; no arithmetic is ever needed across objects.
4. **Inside one object, disjointness is arithmetic.**  The linear
   fragment decides `end(a) <= base(b)` or the reverse with the
   hypotheses in scope.  `Unknown` is sound failure: the program is
   rejected, never passed on a guess.  Section 6 fixes what happens when
   a real fact exceeds the fragment.

Why this matters beyond cleanliness: the frame rule at calls - "everything
the callee does not write is unchanged" - is sound only under disjointness
of the callee's write footprint from the preserved memory.  The existing
composition audit already enforces exactly this; making it a language
rule means the check happens once, statically, instead of being
rediscovered per analysis.

## 4. Function contracts: the one trust interface

### Options

- **(a) Types as contracts.**  Rich return/parameter types carry the
  facts (refinement types in the type system).
- **(b) Separate contract language.**  Contracts are logical statements
  over the function's parameters, memory and results, distinct from the
  type grammar.
- **(c) Assertion-free interfaces.**  Only effects/permissions at the
  boundary; arithmetic facts stay internal.

### Decision: (b), structured as the audit already consumes it

A contract is:

```
contract name(params) =
  requires  <arithmetic precondition over nat/int parameters>
  regions   <the disjoint footprint: extents, permissions, initialization>
  reads     <objects/regions the function may read>
  writes    <objects/regions the function may write>
  ensures   <postcondition: register results and memory facts>
  decreases <termination measure, when the function contains loops>
```

in the exact semantic vocabulary the audit already uses: register
bindings, region extents as natural terms, memory postconditions as copy
prefixes or pointwise map facts, register postconditions as width-tagged
bitvector terms.  The surface syntax is a later concern; the semantic
content is fixed here, and it is fixed to what the checker validates.

Reasons:

1. **The audit already consumes exactly this shape** - derived contracts
   with bindings, regions, memory and register postconditions.  One
   contract language serving compiler, evidence generator and audit is
   the only arrangement without a trusted translation.  Refinement types
   (a) would put the same content in a grammar the audit does not read,
   adding a translation exactly where none can be trusted.
2. **Contracts are parametric.**  Bases and lengths are symbolic
   naturals; the contract quantifies over every layout satisfying the
   precondition.  This is what makes a function *general* (Section 7):
   one verification covers all call sites, because the audit establishes
   the postcondition parametrically and the caller instantiates it.
3. **The precondition is part of the contract, and dropping it is a
   soundness bug.**  The existing machinery already treats length-domain
   preconditions this way: a callee verified under a precondition is a
   conditional proof, and the caller must establish the condition.
   Generalized: `requires` is discharged at every call site, in the
   linear fragment or by evidence, never assumed.

The postcondition vocabulary, fixed:

- **register results**: at exit, the width-tagged value of a named
  register equals a bitvector term over the parameters (the existing
  `register_postcondition` shape);
- **memory facts**: copy prefixes (`dst[0,len) == src[0,len)`),
  pointwise map facts (`dst[i] = f(src[i])`), preservation facts
  (`output[k] unchanged beyond the write prefix`) - the exact shapes the
  spec language already derives and the audit validates;
- **region states returned**: extents with their initialization state at
  exit, so the caller's own frame reasoning continues.

What a contract may not contain: anything about the callee's internal
control flow, anything about machine code layout, anything
implementation-shaped.  The contract is the boundary at which
implementation freedom (principle 1) is total.

Constraint imposed: every contract fact must be representable in the
verification term language (bitvectors, naturals, memory folds) - the
audit cannot check what it cannot state.

## 5. Ghost code: verification-only computation with a one-way bridge

The review names ghost code as a Phase 2 deliverable.  The design
question is what ghost computation *is* in a language whose principle 2
demands complete erasure.

### Options

- **(a) Annotation-only ghost.**  Ghost content is expressions inside
  contracts and loop invariants, never executable.
- **(b) Full ghost computation.**  Ghost variables, ghost operations,
  ghost control flow - a second computational layer (Dafny/Frama-C
  style).
- **(c) Mathematical-value computation.**  Ghost code is ordinary
  deterministic computation restricted to the mathematical types
  (`nat`/`int` and structures of them), with a strict one-way bridge to
  machine values.

### Decision: (c), defined by the type separation

Core IR Section 2 already fixed the split: machine types (`iN`) have
machine representation; mathematical types (`nat`/`int`) never do.
Ghost code is computation over the mathematical types, and its entire
discipline is one rule:

> **The bridge is one-way.**  Machine values lift into mathematical
> values freely (a load's address arithmetic may be reasoned about as
> naturals).  Mathematical values never lower into machine values.

Consequences, each load-bearing:

1. **Erasure is a theorem, not a pass.**  Since mathematical types have
   no machine representation and the bridge is one-way, no machine
   operation can depend on a ghost value.  Erasing all ghost computation
   cannot change the machine program - there is nothing left to check.
   This is the strongest reading of principle 2 and the design adopts it
   literally.
2. **Ghost code is where loop invariants live.**  The invariant of a
   natural loop is a mathematical statement over the loop-carried state
   lifted into naturals; the measure is a mathematical expression
   strictly decreasing.  Both are ghost computations evaluated at
   compile time by the evidence machinery, never at runtime.
3. **Ghost code is deterministic and total.**  It is ordinary arithmetic
   on mathematical integers - no machine memory, no IO, no wrapping.
   Compile-time evaluation of it is exact.
4. **Witnesses are ghost.**  When evidence generation needs a Skolem
   witness or a splitting point, it is computed in ghost arithmetic and
   discharged into the evidence.  The machine program never learns it.

Why not annotation-only (a): invariants already ARE executable reasoning
in the existing pipeline - evidence generation evaluates folds and
measures; restricting ghost to expressions inside annotations would
cripple exactly the productivity the design wants.  Why not full (b):
ghost machine-memory access or ghost side effects would reintroduce a
runtime dependency the one-way bridge exists to forbid.

Constraint imposed: the type checker must track the machine/mathematical
separation as a hard boundary - the bridge functions are explicit IR
operations, and a lowering of a mathematical value into a machine
operation is a type error, not an optimization problem.

## 6. The checking model: small arithmetic in the checker, everything else by evidence

The compile-time discipline must decide arithmetic facts: region
inclusion, split legality, disjointness, precondition discharge.  How?

### Options

- **(a) A general SMT solver in the compile-time checker.**
- **(b) Solver-less linear arithmetic only, in both compiler and audit.**
- **(c) Small arithmetic in the checker; anything larger is evidence
  checked by the audit's certificate machinery.**

### Decision: (c), with (b) as the checker's own power

The existing audit already runs exactly this discipline: solver-less
linear arithmetic inside the trusted base, LRAT certificates checked by a
small independent checker for boolean/bitvector facts beyond it.  The
compile-time checker adopts the same shape, for one dominant reason: the
checker - in either position - is small, deterministic and total or it is
a liability.  Concretely:

- Region inclusion, disjointness, split legality, and linear precondition
  discharge are decided in the linear-natural fragment: total, fast,
  deterministic.  `Unknown` is rejection, never assumption.
- Facts beyond the fragment - nonlinear arithmetic, bitvector equivalences
  the optimizer relies on - are not decided by the compile-time checker
  at all.  They are proven by generation-side machinery and carried as
  checkable evidence, exactly as the audit already handles them.  The
  compile-time checker validates evidence; it does not search.
- The audit on the final artifact re-validates everything against the
  contract regardless.  Compile-time checking exists to fail fast and to
  produce evidence, not to be trusted.

This is principle 4 applied inside the compiler itself: generation and
checking are separate at every layer, not just at the artifact boundary.

## 7. General functions: parametric verification, not polymorphism

The review's Phase 2 asks for 汎用関数 - general functions.  In a
language whose types are machine widths, the generalization that matters
is not type polymorphism:

### Decision: functions are verified once, parametrically, over symbolic layout

- **Layout parametricity**: bases and lengths are symbolic naturals in
  the contract; the function's verification quantifies over all layouts
  satisfying the precondition.  One verification, every call site - the
  existing pipeline already proves exactly this way.
- **Width monomorphism**: an `i32` function is an `i32` function.  The
  width-generic programming of surface convenience is a surface-language
  desugaring question - monomorphization by construction - not a Core IR
  feature.  The IR never has type variables because machine code has no
  type variables, and machine code is the guarantee target.
- **Contract-parametric composition**: at a call, the callee's verified
  postcondition substitutes the actuals - the existing `CalleeEffect`
  discipline generalized to the full contract: precondition discharged at
  the call site, effects instantiated, frame rule applied under
  disjointness.  Recursion is outside the initial scope because the
  termination argument for it is open design (core-ir Section 12); the
  call graph is acyclic.

What this deliberately is not: Rust-style ownership types or lifetime
polymorphism.  The linearity of Section 2 is a compile-time resource
discipline checked in the linear fragment - it does not need a lifetime
calculus because regions do not nest inside one another's type
expressions; they are arithmetic facts over extents, checked where they
are used.

## 8. Effects: derived, instantiated, framed

Core IR Section 8 already fixed: effects at call boundaries are derived
from callee contracts, never annotated unchecked.  Phase 2 fixes the
content:

1. **Effect vocabulary**: which memory objects/regions a function reads,
  which it writes, at region granularity.  Register effects are not
  effects in this sense - register postconditions are explicit facts of
  the ensures clause, because the caller needs their exact content, not
  just their footprint.
2. **Effect derivation**: inside a function, every memory operation is
  justified against the resource threading of Section 2, so the
  function's total effect is the union of what its operations consumed -
  computed by the checker, not written by the programmer.  At calls, the
  callee's contract effects substitute the actuals.
3. **The frame rule**: everything outside the write footprint is
  unchanged - sound under Section 3's disjointness, and stated as part of
  the contract's meaning so the caller reasons with it directly.  The
  existing audit already enforces this shape; the language rule makes it
  uniform.
4. **Effect precision**: effects are region-exact, not object-coarse.
  Coarsening to whole objects is permitted as a checked weakening (a
  write effect over a small region may be reported as the object only
  when nothing in the caller's frame depends on the difference) - the
  direction is fixed because imprecise effects destroy frame reasoning,
  the most valuable reasoning there is.

## 9. Erasure, again

Everything in this document erases.  The complete inventory of what does
not exist in released execution: region extents, permissions,
initialization states, disjointness facts, contract pre- and
postconditions, effects, measures, ghost values, ghost computation.  What
remains: machine-width arithmetic, memory operations on integer
addresses, control flow - the exact machine program.

The erasure argument is structural, as in Core IR Section 9: none of the
erased things have machine representation, so lowering erases by
construction.  And the assurance argument is unchanged: the audit
revalidates the machine program against the contract on the final bytes,
so the erasure of the discipline cannot weaken the guarantee - the
discipline was never part of the guarantee.  It was what made the
guarantee cheap to reach.

## 10. Rejected options, with reasons

| rejected | why |
|---|---|
| typed pointers / provenance types | region facts are relational over extents, not per-value; object identity carries the content at zero arithmetic cost (Section 1) |
| ambient memory correctness | implicit justification state at every program point; violates the explicit-representation principle and pass-local reasoning (Section 2) |
| contract-free interfaces with effect annotations | unchecked annotations are lies in waiting; effects derive or they do not exist (Section 8) |
| refinement types as the contract carrier | puts contract content in a grammar the audit does not consume, adding a trusted translation exactly at the trust interface (Section 4) |
| ghost access to machine memory | reintroduces runtime dependency the one-way bridge exists to forbid; erasure stops being a theorem (Section 5) |
| SMT solver in the compile-time checker | the checker is small, deterministic, total or it is a liability; large facts travel as evidence instead (Section 6) |
| lifetime polymorphism / ownership types | the resource discipline is arithmetic over extents checked at use; no type-level lifetime calculus is needed for it (Section 7) |
| shared mutable memory in the initial scope | excluded by the exclusivity rule; it is a Phase 6 semantic design, not a restricted case (Section 3) |

## 11. Open questions the design deliberately leaves open

1. **The surface syntax of contracts.**  Semantic content is fixed by
   Section 4; concrete syntax is a surface-language design, ergonomic as
   well as formal.
2. **Initialization precision.**  Per-region boolean initialization is
   exact for the current deliverables but coarse for partial-initialization
   patterns; refining to per-range initialization is a semantics extension
   with its own cost model, deferred until a workload needs it.
3. **Scratch/intermediate object lifecycles.**  The initial scope's
   caller-provided objects cover the current compositions; temporary
   object creation inside functions is a small extension of the object
   model deferred with allocation proper.
4. **Measure synthesis.**  Termination measures are currently evidence
   input; the degree to which generation infers them is productivity
   machinery, not semantics, and evolves with the evidence generator.
5. **How much of the compile-time discipline is shared with the audit
   as code.**  The disciplines are the same shape deliberately; whether
   they are literally the same implementation is an engineering decision
   about the trusted base's size, not a semantic one - and the default is
   that the audit re-derives rather than imports, because independence is
   the point.

## 12. What the implementation example must demonstrate

The companion proof-of-concept for this phase extends the Core IR slice
in one dimension: a caller function and a callee function, where the
callee has a non-trivial memory contract.  Success conditions:

- the compile-time discipline rejects a region-illegal program (a read
  outside the input extent, a write outside the output extent, an
  overlapping write handoff) statically, before machine code exists;
- the composed artifact - caller and callee lowered together - passes
  the independent audit against the composed contract;
- the callee's contract is instantiated at the call site with the frame
  rule applied: memory outside the callee's write footprint is preserved,
  checked by the audit rather than assumed;
- ghost computation carries the loop invariant in evidence generation
  and leaves no trace in the emitted machine code - byte-comparable
  against a ghost-free hand-writing of the same machine program where
  the instruction selection coincides.

The natural carrier is the existing sumxor/copysum composition shape -
two integer-returning callees composed in one caller - because the
composition audit for it already runs.  The Phase 2 slice drives it
through the language-level discipline instead of hand-written assembly
and hand-supplied evidence.

### Implementation status

Landed and verified end to end:

- the static memory discipline (`coreir_region.rs`): memory object
  declarations on functions, loop invariants as ghost arithmetic,
  branch-condition edge facts, and access justification by
  Fourier-Motzkin elimination over the linear fragment - solver-less,
  deterministic, soundly incomplete in the documented direction.
  Region-illegal programs are rejected before machine code exists, and
  lowering enforces the discipline.  Erasure is pinned as a regression
  test: functions differing only in redundant ghost content lower to
  byte-identical machine code.
- contract discharge and composition by inlining (`coreir_compose.rs`):
  call-site instantiation of the callee's memory contract with
  containment proofs in the fragment; entry parameters substituted away
  entirely during inlining - including inside ghost invariant
  expressions, so the callee's loop invariant re-justifies the memory
  use in the caller's context with no additional proof content.  The
  composition artifact verifies through the unmodified artifact-first
  audit (260 obligations), the audit never seeing the composition
  machinery.

Landed since, closing the write end to end:

- the write side of the compile-time discipline: Store8 as an effect
  (its SSA result is a token the type checker statically forbids using),
  permission and extent checking for stores with the same affine
  justification as loads, multiple declarations per object as disjoint
  extents of different roles, and exclusivity in its initial-scope form
  - one writable declaration per object per function, same-object
  regions of different roles provably disjoint or rejected.  The copy8
  byte-copy loop passes the whole discipline statically.
- the pinned-register backend path for stores: the audit's decode
  vocabulary covers byte stores in the ABI-fixed forms only (`mov byte
  [rdi], al` and displacement variants), so lowering emits the shim -
  the address moves to rdi and the byte to rax at the store point, both
  registers pure scratch under the store discipline (rax leaves the
  allocation pool outright; the first entry parameter copies out of rdi
  at the prologue).  Only the low byte of rax is read, so the full-width
  moves need no masking.  The entry ABI extends to three parameters for
  the output-input-length shape, and store result tokens never occupy
  registers.  The byte-copy artifact compiles the whole pipeline end to
  end and the artifact-first audit verifies it independently - 64
  obligations against the fixed-length output equation of the
  copy2-chunked precedent (the bounded verifier's output-coverage
  discipline wants every output byte assigned at every length, so the
  variable-length domain is out of its reach regardless of the compiler;
  the machine code itself is length-parametric).  Corrupting the store's
  encoding byte is never verified.  The acceptance harness now carries
  three vertical slices - byte-sum, composition, and the write-side
  copy - each facing the audit alone.

Landed since, closing composition, the contract connection, and the
evidence connection:

- write composition: a caller whose body is one call to the byte-copy
  callee.  The frame rule's substance turns out to be already implied
  by the structure: the callee's write footprint must land inside the
  caller's writable region it is handed (containment), and exclusivity
  makes every other region of the same object disjoint from that
  region - the footprint is disjoint from everything else the caller
  holds, with no additional proof content.  Handing the write into a
  read-only region is statically rejected.  The compose-copy artifact
  verifies through the unmodified audit - 64 obligations - its machine
  code byte-identical to the standalone copy, exactly as it must be for
  an identity wrapper: composition is correct when what inlines is what
  verifies.  The harness carries four vertical slices.
- arithmetic postconditions, in their honest compile-time form: the
  contract annotation as ghost text in the audit's own specification
  vocabulary, parsed by the audit's own parser - the single source of
  truth for the vocabulary - and checked for consistency with the
  function it annotates: the abi shape against the entry parameters,
  the result declaration's width against the return type, the memory
  roles the specification assumes against the regions the memory
  discipline enforces.  The driver derives the emitted contract-set
  from the annotation; no hand-written specification text lives outside
  the functions anymore.  What this does not do is prove the machine
  code meets the specification - that judgment belongs to the audit
  alone.  Erasure is pinned: annotated and unannotated functions lower
  to byte-identical machine code.

- the invariant/evidence connection, landed as the capstone of the
  phase: compile-time ghost arithmetic as the input shape of
  certificate generation for the inductive audit path - the scaling
  story beyond bounded verification.  `coreir_evidence.rs` derives the
  loop evidence for the single-loop input-len slice: the decreases
  clause anchors the completed-iteration count, the affine invariant
  equations at the loop head solve for every other loop-carried value
  in terms of it and the entry parameters (coefficient-one elimination,
  nothing wider - anything else is an honest generation error), the
  backend's placement table at the loop head turns SSA values into
  registers, and the accumulator correspondence instantiates the
  contract's own fold at the partial range - the same recurrence,
  translated through the same lowering the contract derivation uses,
  never a paraphrase.  certgen's custom path validates the derived
  evidence through the unmodified audit and emits the certificate; the
  independent audit verifies it against the final bytes of the same
  artifact the bounded discipline verified - one machine code, two
  independent proof disciplines.  The harness leg pins the whole chain
  plus its negatives: evidence one byte short is never certified, and
  the mutated artifact never audits against the certificate.

  Two discoveries shaped the landing, both about the difference
  between the compiler's natural machine loop and the hand-written
  corpus:

  * The backend's trampoline-shaped control flow had to become
    audit-decodable: empty trampolines created backward edges the
    CFG reconstruction rejects as irreducible, and identity parallel
    copies confused the block-boundary placement the evidence keys
    on.  Both are generation-side fixes - trampolines with no copy
    content are not emitted, identity copies are filtered at the
    edge-copies source - and every acceptance slice re-verified after
    them, including the byte-for-byte comparison of the backend's flat
    output against the independent assembler.
  * The evidence shape of a test-at-top loop is NOT the shape of the
    rotated hand-written loops.  The head of a test-at-top loop is
    reached once more than the body executes - on the final arrival
    the countdown is zero and the loop exits - so the iteration
    count's bounds are non-strict (0 <= i <= n, never i < n), and
    the termination measure counts head visits rather than body
    executions: (n + 1) - i, not n - i.  The audit's decrease
    obligation quantifies over the whole invariant range, and under
    the non-strict range n - i would sit at zero on both sides of a
    phantom decrease at the boundary; counting the visits keeps the
    measure positive at every real arrival and strictly decreasing
    across the range, which is exactly what the audit checks.  The
    measure is certificate-chosen and audit-validated like all
    evidence - the generation-side choice needs no trust, and the
    audit needed no change.

  Extended since to the write side: the copy loop's evidence carries
  the audit's memory fact - the write region's prefix of length i
  already holds the read region's prefix - derived from a (write,
  read) pair of memory objects in the loop annotation, the surface
  `invariant dst[0..i] == src[0..i]` in its Core IR form.  The
  contract's abi decides the logical vocabulary the correspondences
  speak (output-input-len places dst, src, n by position); the copy
  artifact's certificate validates through the same unmodified audit
  and audits against the final bytes.  The harness pins the chain and
  its negatives exactly like the sum side: a copy fact one byte short
  is never certified, mutated machine code never audits.

  The write side needed one more backend discipline beyond the
  trampoline elimination: edge copies into a block with exactly one
  incoming edge now execute at the block's head rather than on the
  edge.  The edge transfer and the block head are adjacent in the
  control flow, so the parallel-copy semantics is identical - but the
  sinking means the loop head's exit edge, whose target is reached
  from nowhere else, carries no copies at all: the conditional jump
  goes straight to the exit block, no trampoline, no backward
  non-dominance edge, the reducible shape the audit's CFG analysis
  validates by construction.  Multi-predecessor targets keep the edge
  discipline exactly, since different edges bind their parameters
  differently.

  Extended since to multi-loop functions: several annotated loops in
  one function derive one evidence each, emitted in machine-layout
  order - blocks emit in IR order, so block-index order is exactly the
  order the audit's resolver zips against the decoded natural loops.
  The derivation is per-loop local (each head solves its own affine
  equations against the shared entry substitution) except for one
  cross-loop fact that turned out load-bearing: an entry parameter
  live-in at a loop head is pinned in that loop's invariant as its
  unchanging register correspondence.  The fact is the same one the
  hand-written corpus carries (register 6 constant n in the twoloop
  evidence), and its necessity is structural, not incidental: the
  audit validates a loop TRANSITION's initialization from a state
  that knows only what the source invariant pins, so the
  reinitializing copy's source register must be pinned in the source
  loop's evidence.  The derivation pins exactly what exact SSA
  liveness dictates - the first loop pins the length, the second does
  not, because the length is dead by then - and the harness's
  negative demonstrates the pin is load-bearing: dropped, the
  certificate never exists.  The example itself needed the standard
  structured shape of a loop entered from a conditional branch: a
  PREHEADER block, so the reinitialization copy rides an unconditional
  branch (copies always inline) rather than a conditional edge into a
  multi-predecessor head (which would trampoline - and a trampoline at
  the emission tail jumps backward to a non-dominating head, the
  irreducible shape the audit rightly refuses).

  What this does not yet do: register-carried dependence is limited
  to the exact additive fragment.  A loop-consuming value produced
  by an earlier loop resolves only when the producer's exit form
  propagates forward exactly (deptwo's recovered countdown is the
  demonstrated shape); anything outside that fragment fails honestly
  at the unsolved substitution, never a guess.  Memory-mediated
  dependence is a different matter and has since been certified:
  deptwo's second loop reads exactly what its first loop wrote into
  the scratch arena, with the evidence naming the direct
  initial-memory provenance the audit validates byte by byte (the
  increment is documented below).  The abi shapes remain input-len
  and output-input-len, the invariant fragment affine
  countdown/cursor plus one accumulator fold or the copy facts.

  Extended since to the composition of certified callees - and the
  landing needed no new derivation machinery at all.  Compilation
  inlines the call; the callee's loop arrives embedded in one
  function, its annotations shifted alongside.  Because the caller
  passes its own entry parameters straight through, the embedded
  loop's carried values resolve to the composition's entry parameters
  under exactly the same affine substitution as the standalone case,
  and the derivation reads the composition as if it had been written
  in one function.  Both compositions - the read side (wrapper over
  the byte-sum callee) and the write side (wrapper over the byte-copy
  callee, memory fact and all) - validate through the unmodified
  audit and audit verified against the final bytes.  The harness pins
  both legs and the byte binding through the mutated artifact.  One
  observation sharpened the landing: the identity wrapper inlines to
  byte-identical machine code with the standalone artifact - the call
  frame dissolves completely - so composition here is exactly the
  same artifact reaching the audit through a second, independently
  derived evidence path; the audit validates bytes, and identical
  bytes verify identically under either certificate.
  The architectural reading: inlining preserves the SSA structure the
  derivation reads, so the multi-loop translation was already the
  composition translation - composition is not a new evidence shape,
  it is the same shape one inlining pass earlier.

  Extended since to the pointwise map facts: the byte-increment loop
  (mapinc) stores not the input byte but its increment, and its
  evidence carries the audit's ranged-map fact - output[0..i] already
  holds the map expression at every position.  The derivation is the
  same reuse architecture as the accumulator and copy shapes: the
  contract's own map postcondition, derived through the same lowering
  the contract derivation uses, with exactly its length rebuilt at the
  completed-iteration count - the expression is never restated, so the
  invariant cannot drift from the contract.  Map facts are
  structurally separate from copy facts in the evidence vocabulary, so
  copy-only provenance cannot smuggle a map through.  A map fact is
  nevertheless a region-level write fact for interference: byte stores,
  opaque shadows and nested-loop footprints that may overlap its
  destination invalidate it exactly as they invalidate copy prefixes,
  and caller-side map writes count as interference for callee-result
  templates interpreted over initial memory.  The harness pins the
  chain and its negatives exactly like the copy side: a map fact one
  byte short is never certified, mutated machine code never audits.

  Two generation-side landings shaped the increment, both exact
  bitvector discipline rather than new architecture:

  * The width-narrowing store value needed the backend's first
    trunc lowering: byte extraction is and r32, imm32 with the full
    immediate form (81 /4 id) because the short form's byte immediate
    sign-extends - 0xff would become 0xffffffff, an identity mask.
    The audit's decoder already spoke exactly this instruction, so
    the audit needed no change.
  * The masked value and the contract's trunc expression are the
    same byte at every input but differed syntactically: the
    simplifier's ring algebra already distributed the truncation
    over the narrowing add, yet nothing collapsed the all-ones
    extraction mask.  and(x, 2^w - 1) = x is exact bitvector
    algebra at every width; the rule now sits in the shared
    simplifier next to the other ring identities, validated by the
    same differential harness that validates every simplification -
    semantic equivalence against concrete evaluation, never shape
    matching alone.  With the identity in place the certificate's
    preservation obligation decides solver-less, exactly like every
    other obligation class.

  The bounded discipline posed one vocabulary constraint worth
  recording: it asks the specification to cover every byte of the
  physical output region at every declared length, and the spec
  language's tail fills take constant bounds only, so a ranged map
  over 0..len cannot cover the len..CAP tail at shorter lengths.
  The png slices answer by unrolling the map into per-byte
  select-guarded equations; mapinc answers like copy8 - the
  contract fixes the length at 64, the one length at which the
  range covers the region exactly.  The inductive evidence is
  length-parametric regardless: the invariant speaks of the
  symbolic len throughout.

  Extended since to the two-input map shape: the PNG up filter's
  loop reads input(k) and previous(k) positionally and stores their
  sum - output-input-previous-len, the four-parameter ABI.  The
  landing confirmed the derivation's central reuse property: it
  never reads the map expression at all, so the second input stream
  is no new machinery - the contract's own two-stream expression
  instantiates at the partial length exactly as the one-stream
  shape did, and the certificate validated through the unmodified
  audit on the first attempt.  What the shape did require was
  generation-side width, all exact and all pinned: the entry ABI
  extended to the fourth SysV argument register, the consistency
  discipline learned the abi's region assumptions (two readable
  initialized inputs, one writable output), and the allocation
  pool admitted rsi once the second entry parameter dies - the
  loop body peaks at six simultaneous values, four cursors plus
  the two widened bytes at the add, which the five-register pool
  does not cover.  Register-pool membership is a generation-side
  choice needing no trust: the bounded discipline re-verified
  every artifact's semantics after the change, the two-input
  shape's own verification included.

  Scoping note for the sequentially-dependent increment, from a
  reading of the audit's memory-fact discipline: copy facts are
  anchored in initial memory, and byte resolution already forwards
  through the write chain and in-scope prefixes of the WHOLE
  function, not the loop's own writes alone - so a copy fact in a
  later loop whose read region was written by an earlier loop can
  name the original initial-memory source directly.  Memory-mediated
  dependence is therefore structurally an audit-side non-event: the
  work is entirely generation-side, and it is small - the copy
  annotation already
  names memory objects rather than entry inputs, so a (write,
  read) pair whose read object is the earlier loop's output needs
  no new derivation machinery, only the example and the pinning.
  Value-mediated dependence (an SSA value of one loop feeding
  another) is the genuinely wider increment: the affine
  substitution solves against entry parameters, and a value
  produced mid-function has no entry-parameter form - the honest
  failure today, and the substitution's widening is the design
  question when that increment comes.

  A first probe of the memory-mediated increment sharpened the real
  design question, and it is not where the reading suggested: the
  audit composition is free, but the INTERFACE is not.  A scratch
  region the middle loop writes and the later loop reads cannot
  ride the contract's abi - output-input-len is exactly
  (output, input, len), there is no fourth parameter for scratch,
  and the consistency discipline rightly refuses a function whose
  entry shape exceeds the contract's vocabulary.  The certified
  interface of a multi-pass pipeline is a spec-language question -
  how the abi vocabulary admits scratch regions whose contents the
  contract never mentions (existential, not positional) - not an
  evidence-derivation question.  Composition through inlining may
  yet be the honest answer: a scratch object created inside one
  composed function body never crosses the certified interface at
  all - exactly how the streaming pipelines the workspace ships
  already pass chunk buffers - so the dependent-loop increment is
  more naturally a COMPOSITION increment (memory-object creation
  in the caller, threaded through two inlined callees) than an
  evidence-shape increment.

  Nested loops are a future increment of the same translation,
  not new architecture.

  The sequentially-dependent increment landed - and the answer was
  neither of the two the scoping notes weighed.  The interface
  question dissolved on contact with the spec language itself:
  scratch declarations already exist there, derived as a
  read-write region at src+len immediately past the input, so no
  abi parameter is ever needed - the arena layout is structural,
  exactly the shape the strict-provenance composition checks
  already rely on.  deptwo is a single function: loop one copies
  input into the scratch, loop two copies scratch into output,
  memory-mediated dependence with no value leaving its region.
  What the increment actually required, in landing order:

  - The compile-time memory discipline learned write-before-read
    initialization across sequential loops: a region uninitialized
    at entry is readable in blocks machine-order-after a loop whose
    copy annotation writes it.  The scratch is honestly declared
    uninitialized at entry - the ordering discipline is the
    compiler checking its own construction, never a coverage proof;
    coverage is the artifact audit's obligation.
  - The audit's prefix invalidation learned region separation:
    a write provably inside one contract region cannot alias a
    prefix provably inside another - the same disjointness the
    read side's write-log scan already relied on, now symmetric.
    Without it the second loop's output writes dropped the first
    loop's scratch fact, because no arithmetic relates the output
    and scratch bases.
  - The copy-fact extension rule remains anchored in initial
    memory.  A later loop physically reading the scratch resolves
    each byte through the first loop's mem0-anchored prefix, so
    the stored byte is already the initial-memory byte the copy
    fact must carry.  The evidence derivation follows that exact
    provenance and states the second loop's fact as output copying
    the original input directly - not as a fact about mem0's
    uninitialized scratch bytes.  (An intermediate implementation
    compared against the mutable current source instead; review
    rejected that rule as unsound because overwritten sources are
    not initial memory.)
  - Timestamp-less copy-prefix transitivity is deliberately NOT a
    checker rule.  copy(dst, mid, len) and copy(mid, src, len) can
    both hold in initial-memory semantics while copy(dst, src, len)
    is false, because mid may have changed between the two copies.
    Chain composition is sound only at the point provenance is
    resolved - call instantiation or evidence derivation - where
    the intermediate prefix is known to cover the bytes actually
    copied.  (The original landing included the transitivity rule;
    review removed it.)
  - The load-bearing evidence fact: the first loop's copy fact at
    its FINAL length is part of the second loop's invariant
    evidence.  The head cut assumes a fresh invariant state - a
    memory fact established before the loop that the invariant
    does not state is simply not in scope inside it.  With the
    carried fact the second invariant is inductive (region
    separation keeps it across the output writes), the transition
    initializes it (the first loop's exit count equals the final
    length under the exit hypotheses), and the exit postcondition
    closes through the direct initial-memory fact.  The harness
    pins this negatively: evidence without the
    carried fact is refused.

  The bounded machine's scratch support has since landed, and
  the shape it took is worth recording.  The machine does not
  grow a fourth memory bank the artifact addresses: the spec's
  placement is existential - the arena sits immediately past the
  input region - so artifact cursors into it are input-bank
  pointer arithmetic past len, and provenance never leaves the
  input bank at all.  The machine reclassifies exactly those
  accesses: an input-region index in `[len, len+scratch_len)`
  resolves onto scratch memory, which carries the output
  region's discipline exactly - writes initialize, reads before
  initialization fault.  The arena's existence is a property of
  the ROOT entry's memory layout, never of the frame currently
  executing: the size is resolved once at execution start from
  the root specification, so inlined callees writing into the
  arena answer to the root layout even though their own
  contracts legitimately declare no scratch of their own - the
  frame-keyed answer fenced the copysum copy callee's arena
  writes off entirely, and the same root authority extends the
  pointer-arithmetic limit so callee cursors can walk the
  arena.  Everything outside the reclassification is untouched:
  input writes in `[0, len)` stay rejected, and entries without
  the declaration see no change (the reclassification requires
  a positive evaluated scratch size).  `Region::Scratch` exists only as the internal
  access classification - atoms never carry it, because scratch
  bytes are always artifact-written values rather than symbolic
  region input - so the wire format, the bitvector translation,
  and the certificate model are all unchanged (no MODEL_ID
  impact; the certificate pipeline never executes the bounded
  memory model).  Two capacity edges are closed rather than
  trusted: the spec parser rejects a positive input slack
  declared together with a scratch arena, because the arena
  physically begins at input+len where the slack prefix
  extends - the audit's region-set overlap rejection already
  refused the combination, and the parser now fails fast at
  declaration; and the machine's accessible extent clamps at
  the modeled memory capacity CAP, so a layout whose
  len+slack reaches past the backing store faults instead of
  indexing it.  Wasm executions never resolve the arena:
  the scratch size resolution happens in native execution
  only, so scratch composition is native-only in the bounded
  machine and any arena access a wasm artifact somehow forms
  faults closed rather than reading input slack bytes
  (narrow-width pointer arithmetic is refused either way, so
  wasm artifacts cannot form arena cursors at all).  The
  discipline is pinned by exact unit tests:
  write-then-read roundtrips through clobbered registers, the
  final arena byte writable with one-past rejected,
  read-before-write faulting, input writes rejected with scratch
  present, scratch-range writes rejected without the
  declaration, and input/scratch reads coexisting through one
  region in a single execution.

  Executing deptwo end to end surfaced one further arithmetic
  gap the audit's symbolic execution had already been modeling:
  the second countdown forms by SUBTRACTING the two final
  cursors - the value-mediated shape in concrete form.  The
  machine learned same-region pointer subtraction exactly as
  the hardware means it: same-bank bases cancel, the difference
  is the cursor distance, and wrapping is exact modular
  arithmetic; cross-region differences and pointer addition
  are meaningless and refused rather than mismodelled.  With
  both pieces in place the compiled deptwo artifact executes
  concretely in the bounded machine - input into scratch,
  scratch into output, the countdown by pointer difference -
  and the harness pins the bounded leg: output is exactly the
  input copied through the scratch arena with the preserved
  tail untouched.  Value-mediated dependence (an SSA value of
  one loop feeding another) had already landed separately as
  its own derivation-increment.

  Two further disciplines the review of that work pinned down.
  The spec language now refuses `input slack` together with a
  scratch declaration: the input region reads `[src, src+len+slack)`
  while the arena sits at `[src+len, src+len+scratch)`, positive
  slack overlaps the two, and one byte cannot be both initialized
  read-only input and uninitialized read-write scratch (the
  audit's region-set construction always rejected the overlap
  downstream; the parser now refuses it at declaration).  And
  every memory access boundary clamps at the CAP-sized physical
  capacity: a specification whose logical extent outgrows the
  modeled memory - len plus slack past 64, say - faults the
  access honestly instead of array-indexing the machine into a
  panic.  Composition coverage closed as well: the copysum chain
  executes end to end in the bounded machine (real artifact
  bytes, pinned in-tree and in the certgen harness) - the shape
  where the copy callee writes the arena and walks cursors
  inside it, and the sum callee reads the copied bytes back,
  all through frames declaring no scratch of their own.  The
  audit side of that chain is equally explicit: a derived
  scratch region is uninitialized at entry, and a callee read
  range satisfies the write-before-read discipline only when
  the caller can prove the whole range covered by write-backed
  exact byte writes or copy/map prefixes (live or expired -
  overwriting a byte does not erase the fact that it was once
  initialized).  Copy/map prefixes count as write-backed here
  because the proof system has no trivial nonzero-prefix rule:
  universally quantified uninitialized memory cannot satisfy
  such a fact without the writes that establish it.

  One semantic invariant future increments must know: copy
  prefixes state byte equality against memory as it stands, and
  the invalidation discipline watches only the destination side.
  A write to a fact's SOURCE region therefore does not drop the
  fact - and the demonstrated shapes are nonetheless exact,
  because any such write either overlaps the watching lower
  fact's destination (the scratch chain's own tamper evidence)
  or violates the read-only input discipline, so the chain the
  exit relies on cannot complete.  A shape whose intermediate is
  written without any watching fact - a third region, say -
  would need source-aware invalidation, with the region
  separation deciding the overlap exactly as the destination
  side already does.  That is hardening for a configuration the
  slice does not yet generate, not a hole in it.

  Scoping the nested-loop increment, from a reading of the
  loop-cut path discipline and a hand-encoded probe (pinned in
  proof.rs): the failure is honest, not silent.  The coverage
  check requires every loop head's initialization, preservation
  and exit paths to exist, and the enumeration can never produce
  the outer loop's preservation - every outer iteration crosses
  the inner head, where the enumeration cuts.  Nested control
  flow therefore rejects as Unsupported, never verifies falsely.
  The increment is additive, and it is the largest remaining one,
  because the outer preservation fundamentally cannot be a path:
  it must be a composition.  The design that falls out:

  - Verify the inner loop first, exactly as today: its
    preservation is a path entirely inside its own body, and its
    initialization is quantified over every outer-invariant
    arrival state - per-iteration reinitialization is the normal
    case, not a special one.
  - In outer paths the inner loop becomes an ATOMIC STEP, the
    same abstraction a verified callee already is: entering the
    inner head in a state satisfying the inner invariant's
    initialization obligations, control leaves the inner exit in
    the invariant's state instantiated at the final iteration
    count.  For countdown loops that count is exact - the
    reinitialized start value determines it - so the summary is
    precise, not approximate.
  - The outer loop's invariant then speaks about per-iteration
    effects at outer granularity: memory facts the inner loop
    establishes per outer iteration compose adjoining, exactly
    the adjoining-composition rule the sequential copy chain
    already uses - a matrix fill's row prefixes unioning into
    the completed-rows prefix is the same shape as chunk copies.

  The keystone is the loop-exit summary: registers and memory
  facts of the inner invariant instantiated at the exit count,
  applied as a state transformation.  It is also exactly what
  value-mediated dependence needs - a value produced by one loop
  and consumed by another is the producer's summary instantiating
  into the consumer's entry substitution - so the two remaining
  increments share their core mechanism, and the memory-mediated
  discipline already validated every piece of its memory side:
  exit-count instantiation in the sequential transitions, region
  separation in the invalidation, resolution in the byte chains.

  Landing order so far: the nesting analysis (strict containment,
  parent and depth, flat shapes entirely depth-zero) and the
  hierarchical path enumeration are in.  The enumeration is the
  loop-cut DFS with one change - a path reaching a nested head
  mid-path does not cut but crosses atomically, continuing along
  the head's edges that leave the inner body - and the pinned
  fact is that the hand-encoded nest's outer preservation path
  exists exactly then, passing through the inner head without
  touching a single inner body block.  Two execution-side design
  decisions fell out of the enumeration work:

  - The crossing needs no syntactic write-set analysis.  The
    discipline instead: the inner invariant must pin EVERY
    register live across the inner loop, outer-carried ones
    included - pinned as invariant-equal-to-their-entry-values,
    which is inductive exactly when the inner body leaves them
    untouched, so a clobber is an evidence failure, never a
    missed case.  The crossing is then a clean state
    transformation: pinned registers take the invariant's values
    at the exit count, everything else is havoc, and no scan of
    the inner body's instruction semantics is needed.  This is
    precisely the transition-pinning discipline the sequential
    loops already use (the first loop pins rsi = n because the
    length is live through it), generalized one level down.
  - The exit count is not guessed or havoc'd: instantiate the
    invariant at a fresh iteration atom, execute the inner head's
    own test in that state, and take the exit edge - the branch
    condition pins the atom through the countdown correspondence,
    exactly the mechanism the flat loop-exit paths already use.
    Countdown loops then determine the count exactly (the
    reinitialized start value), which outer cursor arithmetic
    needs - a row copy advancing the cursor by exactly the row
    length per outer iteration is the matrix shape's precision
    requirement.

  Both decisions are now implemented and pinned.  apply_loop_summary
  is the state transformation - havoc every register to a fresh
  distinct unknown, pin the invariant at the exit count, add the
  memory prefixes additively, record no obligations (the inner
  loop's own verification discharged them; the summary subsumes
  them exactly as a verified callee's contract does) - and
  execute_path_crossing is the flat stepping discipline with the
  hook exactly where the design puts it: reaching a nested head
  mid-path validates the invariant at iteration zero against the
  live pre-inner state, applies the summary at a fresh count atom,
  and lets the head's own test execute in the summary state so the
  ordinary edge machinery records the exit condition.  The unit
  pins on the hand-encoded nest: the outer preservation path
  executes across the inner loop atomically, and corrupting the
  invariant's initialization value (claiming the count starts at
  3 where the machine writes 2) fails the crossing exactly at the
  re-entry point.

  The matrix shape is now verified end to end - a hand-encoded
  row-by-row copy (outer rows counting down, each row a two-byte
  inner copy advancing both cursors) verifies hierarchically
  through the production audit, memory postcondition and all.
  Three pieces of machinery fell out of it, each exact:

  - Directed decomposition in memory_fact_holds: the goal prefix
    decomposes into an in-scope prefix starting where it starts
    plus a recursively-checked remainder, with the one-byte
    extension rule recursive as well.  The nested shape needs it
    because the crossing's summary covers all but the final
    inner iteration - the final pass executes in the outer path
    and extends the row copy byte-exactly - so the row-into-matrix
    composition is adjoining OF an extension, composition the
    flat pair-scan rules never had to perform.  Fuel-bounded for
    termination; every rule applied is exact byte equality, so
    no depth ever approximates.
  - The crossing's memory discipline is the verified-callee
    discipline verbatim, because the inner loop IS the same
    atomic abstraction: the footprint - the inner invariant's
    memory-fact destination ranges at the exit count - drops
    overlapping write-log entries, invalidates overlapping
    in-scope prefixes (the accumulated rows-before survive on
    exact adjacency arithmetic), and becomes an opaque shadow.
    Reads of the copied rows afterwards resolve EXACTLY through
    copy-prefix forwarding - the machinery composition already
    had - so no read-side hole exists and no refusal discipline
    is needed.  The final iteration's writes are not in the
    footprint: they execute in the outer path, byte-exact in the
    write log.
  - Write containment is the obligation that makes the footprint
    complete: every write a loop performs must land inside the union of
    its copy and positional-map facts' destination ranges instantiated
    one iteration ahead, checked on the preservation path (the universal
    iteration).  Without it a write escaping the facts would be invisible
    to the abstract post-loop state - the negative test's escaping store
    verifies the machine correctly in every other respect and is rejected
    only here.  Facts relied upon for per-iteration writes use the
    monotone-affine footprint fragment, so their ranges grow (or at least
    nest) monotonically into the exit instantiation; constant facts may
    still appear as frames for memory written before loop entry, but they
    are not evidence for a positional per-iteration write.  The same
    completeness obligation applies at initialization (writes before the
    first iteration) and at sequential transitions (the source loop's
    frame plus intervening writes must be represented in the destination
    loop-entry facts), since each invariant cut re-abstracts memory to
    the facts the destination evidence carries.  Those frames are not
    copy-only: a constant positional map can frame straight-line computed
    bytes, which is how the filter2 checksum transitions carry the
    transient little-endian CRC words across the following loop cuts.

  One latent composition-side bug fell out of the matrix shape:
  the shadow scan in byte resolution had no allocation-separation
  skip, so a read rooted in the pristine input could not be
  distinguished arithmetically from a shadow rooted in the output
  and resolution failed closed.  The prefix scan had the skip
  from the start; the shadow scan now has it too, same soundness
  argument - distinct contract regions are disjoint allocations.

  The compiler-realistic shape is now validated end to end.
  The matcopy Core IR example - the matrix copy in the
  compiler's own vocabulary, rows the entry parameter and the
  row width the literal constant two as addition, so no
  division ever appears and the regions span rows + rows bytes
  exactly - type checks, passes the compile-time memory
  discipline across two nesting levels, and lowers to the
  nested reducible shape.  The invariant discipline that makes
  it work: the inner cursor equations carry both counters,
  cursor + oc + oc + ic == base + rows + rows + 2, exactly
  tight at the final byte of the final row (the justification
  needs oc at least one inside the inner blocks - true at
  every arrival since the inner loop runs only inside outer
  iterations, and never trusted: the artifact audit
  revalidates everything).  The lowered machine code -
  register-allocated, shimmed, edge-copied, cursors shuffling
  homes at every block boundary - verifies hierarchically
  through the production audit with hand-written evidence
  placed against the allocator's actual homes.  The
  test-at-top shape differs from the hand-encoded rotation
  exactly where predicted: non-strict bounds, head-visit
  measures, and the crossing needs no final-pass adjoining
  because the exit head arrival executes no body at all - the
  exit-count instantiation of the inner memory fact is already
  the complete row.  The validation is non-vacuous by
  mutation: lengthening the inner memory fact by one byte
  refutes at the crossing initialization obligation.

  Remaining for the nested increment: the derivation
  vocabulary (the compiler increment proper), then the spec
  shape, harness regression, and eventually inner loops whose
  memory facts are affine rather than literally the iteration
  variable - the containment arithmetic generalizes, the
  monotonicity argument needs care.  The derivation design,
  from reading the flat solver against the validated
  hand-written nested evidence (which is exactly the oracle
  the derivation's output must reproduce):

  - Iteration atoms are depth-indexed: the outer count is i,
    the inner count j.  The inner derivation treats i as a
    PARAMETER atom of its solving - the inner invariant is
    quantified over it universally - exactly as the
    hand-written evidence already does.
  - Frame seeding: the inner substitution opens with the
    outer loop's solved correspondences keyed by the outer
    head parameters.  The inner head parameters are different
    SSA values, so the inner invariant annotations must carry
    the frame equations explicitly - oc3 = oc, true exactly
    because the machine passes the outer countdown through the
    inner loop untouched.  The equations are generation-side
    ghost arithmetic, never trusted: the audit validates the
    pinned correspondences against the actual machine at every
    crossing, so a frame equation the machine does not honor
    simply refutes the certificate.  With the seeds and the
    equations the EXISTING equation solver picks the frame
    correspondences up unchanged.
  - The copy fact base is uniform, no annotation vocabulary
    extension needed: base = write-cursor correspondence MINUS
    the iteration count.  Flat: (dst + i) - i = dst, the whole
    object.  Nested: (dst + 2i + j) - j = dst + 2i, the row at
    the outer position.  The write cursor itself is
    identifiable mechanically - the loop body's store to the
    annotated object addresses it, and the address chain
    solves back to the head parameter through the same
    invariant equations.
  - Nesting discovery is a natural-loop analysis over the IR
    block graph - backedge plus domination, the same
    discipline the audit's CFG recovery applies to machine
    code; the IR type checker already computes dominance.
    The derivation orders outer-before-inner and threads the
    seeds by it.
  - The inner bounds carry the outer position's strictness
    (i < m during any inner execution, since the inner loop
    runs only inside outer iterations) - structural, so the
    derivation emits it mechanically for nested loops; the
    audit validates it holds like every other bound.

  The derivation is now IMPLEMENTED and validated end to end:
  every flat shape reproduces byte-exactly, and the matrix
  nest's derived evidence verifies hierarchically through the
  production audit against the backend's real machine code -
  never hand-written.  Refinements the implementation
  discovered beyond the sketch above:

  - The copy fact base is the cursor form with this loop's
    iteration contribution removed and the length is exactly
    that contribution - not merely "cursor minus the count":
    the outer loop's cursor advances TWO bytes per iteration,
    so its fact length is i+i, and only the inner fact length
    is the iteration variable itself (the containment
    discipline the write-containment obligation needs).
  - Cursor identification is by the solved forms, never by
    scanning memory operations: an outer loop's memory
    operations live inside the inner loop it contains, so no
    scan at its own granularity exists.  The rule of the
    slice: the unique advancing head parameter whose atoms,
    every iteration count removed, are exactly the object
    base's atoms - exactness is what keeps deptwo's scratch
    cursor (src + n + i) apart from its input cursor (src +
    i) when the read object is the input.
  - The countdown anchor resolves the trip count mechanically
    from the initialization edge: the constant row width for
    the inner loop.  deptwo exposed the boundary exactly
    where predicted: its second countdown is a final-cursor
    DIFFERENCE, the value-mediated shape - and the
    value-mediated increment is now IMPLEMENTED to close it:
    affine SSA values propagate through loop-exit summaries,
    the producer loop's solved final head-parameter forms
    instantiate the downstream arithmetic, and subtraction
    forms are exact because the linear form carries negative
    coefficients.  len2r resolves to exactly n and the
    generation-side seed is removed outright - the fallback
    did not survive contact with the implemented propagation.
  - Carried facts thread between outermost loops only: a
    nested loop runs while its parent is in progress, so a
    parent's final-form fact is false at every inner head
    arrival.

  The spec shape is now IMPLEMENTED, exactly along those
  lines: copy_high_factor extracts the positive constant row
  width beside the grammar so the audit translation and the
  compile-time check agree byte for byte; the audit contract
  derivation sizes the memory postcondition, the output
  region, AND the input region by the copy extent - the
  input sizing is a memory-safety surface, not a formality -
  and for k = 1 every derivation is byte-identical to what
  the canonical shape always produced, so no existing spec
  moves; the compile-time check compares affine footprints
  exactly, normalized as sorted parameter multisets, so the
  rows+rows the IR declares and the len*2 the spec requires
  meet in the middle.  coreirgen emits --matcopy and
  --matcopy-evidence; certgen validates the derived nested
  evidence by full audit and writes the certificate; the
  independent audit-cert verifies it against the real
  machine bytes.  The harness regression leg in
  coreir_poc.py replicates the flow mechanically, mutation
  negatives included.

  The affine inner memory-fact increment is now IMPLEMENTED
  at the audit: the monotone-affine footprint discipline.
  A nested memory fact length must be an addition chain in
  which the iteration variable occurs as a bare leaf at
  least once - the positive coefficient by repetition -
  with no subtraction anywhere (subtraction leaves the positive
  affine fragment whose monotonicity the argument needs), and the
  base must never
  mention the iteration variable (the ranges would shift,
  and length growth alone does not nest them).  Then len(c)
  is monotone nondecreasing in the count, the ranges nest,
  and the exit instantiation covers every iteration's
  writes exactly as the literal-length discipline argued -
  len == iter is the coefficient-one case it always was.
  The structural boundary is pinned directly: coefficient
  two passes, iter-independent positive terms pass, and a
  constant length, a subtracting length, a constructor-
  nested occurrence, and an iter-dependent base are each
  the precise honest error.  End-to-end the semantic
  machinery carries the truth: a doubled length the machine
  does not write passes the structural discipline and
  refutes at the invariant, exactly where it should.

  Depth is now UNBOUNDED - the final-pass composition is
  designed, implemented, and verified on the three-level
  cube copy.  The composition is the single-block
  discipline generalized verbatim and it rests on three
  mechanisms:

  - The path enumeration threads a crossed loop's body
    exactly once (the body-skip filter is removed entirely
    - it was always a no-op for single-block loops, and for
    multi-block loops it dead-ended exactly where nesting
    went three deep).  The summary covers every iteration
    but the last; the concrete pass covers the last; the
    latch executes, and its exit test pins the exit count.
    Back edges are excluded from the forward set, so the
    pass cannot iterate - termination is structural.

  - The parent-variable substitution: after a loop is
    crossed at exit count xiter, the concrete pass IS
    iteration xiter, so every reference to the crossed
    loop's variable in a deeper invariant reads the exit
    count - the frame fact 2 - j is 2 - xiter, the row
    base dst + 4i + 2j is dst + 4i + 2*xiter.  The
    substitution list accumulates down the nesting;
    variables never quantified by a summary in the current
    path stay live, which is the depth-two discipline
    verbatim.  Because those substitutions accumulate - and because a
    sequential transition also frames one loop's exit count into the
    next invariant - evidence must use distinct iteration variables
    across all loops in one entry; reusing a spelling would make the
    same symbol denote two different binders in one path and is invalid
    evidence.  The exit-count atom itself
    is an internal existential, not just a generated-looking string: input
    decoding interns every certificate symbol - including
    metadata-only iteration variables and map binders -
    before proof execution, and the generator skips every
    spelling already controlled by the input.  Map-position
    binders are shadowed during this substitution exactly as
    term-level binders are, so a same-named outer iteration
    variable cannot capture positional content.

  - The transitive write-containment obligation decides
    its arithmetic under the ARRIVAL hypotheses rather
    than the crossing-time ones: path constraints
    characterize the whole execution, and the latch's exit
    test pinning the inner exit count - exactly the fact
    the containment needs - lands only at the end of the
    pass.

  The three-level cube copy verifies hierarchically:
  correct artifact, correct evidence at all three levels,
  the affine middle fact j+j composing the row pairs, the
  inner footprint contained in the middle fact
  transitively.  Non-vacuity is pinned by mutation: an
  inner trip count of one copies half the cube and is
  rejected, and the inner memory fact's length one byte
  longer than the machine writes is rejected.

  The cube copy then closed the COMPILER side of the depth
  story as well: a Core IR function with three nested
  countdown loops - planes of rows of bytes - type checks,
  lowers, and its evidence derives end to end through the
  unmodified depth-indexed machinery, and the derived
  evidence verifies through the production audit and
  certifies through certgen.  Two generalizations the
  depth needed, both additive:

  - The backend's branch resolution widens iteratively:
    conditional branches enter as their short forms, any
    displacement exceeding the rel8 range rewrites the
    branch text to the near mnemonic and the layout
    repeats - monotone and bounded, so it terminates, and
    the artifact pipeline's assembler resolves exactly
    the same mnemonics, the two derivations agreeing as
    they always must.  Tight nests keep their short
    encodings byte-identically.

  - Region length resolution recurses through additive
    arithmetic: the plane length (n+n)+(n+n) resolves
    exactly as the row length n+n did.  Constants inside
    the arithmetic remain outside the slice, honestly.

  The harness leg pins the chain: compiler-derived cube
  evidence certifies through certgen, the independent
  audit verifies it against the exact bytes, a mutated
  byte never audits, and the derivation is deterministic
  byte for byte.
