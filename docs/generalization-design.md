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
2. declare entries: parse user Entry/Contract syntax; lower to existing
   enumerative verification where lengths are bounded (keeps current engine)
3. symbolic lengths: loop-invariant verification for variable-length code
4. byte-sum and stateful-header packages added without touching src/*.rs
5. PNG migrated onto the package mechanism; PNG meaning leaves the verifier

## Current hardcoded knowledge inventory (must all move out)

- contract ids and meanings: source.rs contract_definition()
- role lists per stage: common.rs roles()
- obligation derivation per role: machine.rs derive() including length
  enumeration (PNG_ZLIB_MIN_LEN..=MAX_LEN) and per-role expected output
  expressions in bits.rs/evidence.rs
- instruction gates per role family: native.rs decode()/instruction()
- test drivers: workspace_test.rs plus Python/JS runner branches
- export allowlists: workspace.rs
