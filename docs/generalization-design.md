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
3. symbolic lengths: loop-invariant verification for variable-length code
   (not started - blocking prerequisite for stage 5)
4. byte-sum and stateful-header packages added without touching src/*.rs
   (done; filters 0/1/2-rows2 migrated as packages with mutation-refuting
   acceptance harnesses; multi-entry composition demonstrated by
   examples/compose-demo.amber; entry resolution is package-scoped through
   an explicit verification context)
5. PNG migrated onto the package mechanism; PNG meaning leaves the verifier
   (not started - requires stage 3 plus spec-DSL support for vector
   instruction forms, multi-row stateful streaming, and compositional
   callees, all of which the built-in PNG implementations use today)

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
