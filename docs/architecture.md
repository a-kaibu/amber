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

Not yet done:

- `src/symexec.rs` / `src/machine.rs` do not yet consume `isa_x86` — they
  carry their own transition functions.  The migration is NOT a
  replacement: symexec is an abstract interpretation that tracks
  natural-number correspondences, ZF sources, and aliasing alongside the
  bitvector behavior, while isa_x86 is the authoritative concrete
  semantics.  The correct integration is a refinement argument per
  instruction: the bitvector behavior symexec assumes must equal the
  isa_x86 semantics, certified by an independently checked LRAT proof
  (both sides encoded as bitvector expressions, their outputs
  XOR-compared, disequality unsatisfiable).  Memory-access, cmov, and
  partial-register semantics are already extracted; the branch and stack
  forms remain;
- branch/stack (push/pop/rip-relative) semantics are not yet extracted —
  thin arithmetic content, but required for whole-artifact correspondence;
- certificate checking is naively quadratic; generation and checking time
  are not yet measured separately in CI as the design requires.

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
