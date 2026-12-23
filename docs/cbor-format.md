# Amber CBOR certificate format (design)

This document specifies the migration of the certificate family — the
certificate, the audit contract, and the evidence input — from tree-shaped
JSON to deterministic CBOR over a hash-consed term DAG, and fixes the
integer assignments the persistent format depends on.  It is the
specification: when the implementation and this document disagree, the
implementation is wrong.

## Motivation

The certificate family carries bitvectors, naturals, node identifiers,
digests, and proof evidence in bulk.  JSON costs it three ways:

- **Tree duplication.**  The same subterm is serialized at every use —
  the crc32 evidence input is 1.79 MB mostly of repeated substructure.
  A per-term DAG encoding already exists as an escape hatch, but it
  deduplicates by pointer identity within one term, never structurally
  and never across terms.
- **Textual redundancy.**  Variant names, field names, hex-encoded
  digests, and decimal integers dominate the byte count.
- **No canonical form.**  JSON object order, whitespace, and number
  spelling are all free; byte-identity of a certificate currently holds
  only because the generator happens to be deterministic.

CBOR (RFC 8949) carries 64-bit integers, byte strings, and arbitrary
precision integers natively, and section 4.2.1 defines deterministic
encoding as a standard rather than a local convention.  Hash-consing the
term DAG removes duplication structurally — the encoding cannot then
reintroduce it.  The two improvements are independent and both are
required: CBOR without the DAG keeps the exponential duplication, the
DAG without CBOR keeps the textual redundancy.

## Separation of concerns

- Certificates, audit contracts, evidence inputs, compiler caches and
  proven-lemma stores are **internal** data: deterministic CBOR.
- CLI diagnostics, LLM-facing feedback, and debug rendering are
  **human** data: JSON or text, produced on demand by `amber-machine
  inspect FILE`.  JSON is never a parsing input to verification.

## Deterministic encoding rules

The encoding is RFC 8949 section 4.2.1 core deterministic encoding,
fixed further where the RFC leaves freedom:

1. integers in shortest form; no indefinite-length items; no floats;
   no tags except where this document assigns one;
2. map keys sorted in the bytewise lexicographic order of their encoded
   forms, no duplicate keys;
3. the DAG node numbering is fixed by first-use order (see below) — the
   encoding of a logical value is unique, not merely canonical at the
   byte level;
4. decoders MUST reject anything else: non-shortest integers, indefinite
   lengths, unsorted or duplicate map keys, trailing bytes, unknown
   tags, breaks, floats, simple values beyond false/true/null.

## Versioning, separated

- **format version** — the container schema in this document, an integer
  in the artifact itself.  The CBOR epoch restarts at 1; JSON-era
  versions never collide because the encodings do not parse as each
  other.
- **model version** — the instruction semantics and proof rules, bound
  by the `model_sha256` digest exactly as before.  The decoder, the
  symbolic semantics, and the proof rules together form the model.
- **proof-rule / ISA evolution** — never a silent schema drift: a
  semantic change changes the model identity, and stale certificates
  are rejected by digest mismatch.

The persistent format is specified by the integer assignments in this
document.  Rust struct or enum declaration order is never the format.

## CDDL schema (RFC 8610)

```cddl
; ---- shared primitives ----

sort = 0 / 1 / 2 / 3        ; 0=Nat 1=Bv8 2=Bv32 3=Bv64  (fixed assignment)
sym  = uint                 ; index into the symbols table
node = uint                 ; index into the terms table

; ---- term DAG ----
; Every node is a flat array whose first element is the operation
; identifier — a fixed integer, assigned here, never the Rust order.
; Children are node indices strictly smaller than the node's own index
; (topological order); structurally identical nodes MUST NOT repeat
; (hash-consing is part of the format, not an implementation choice).

term-node = [
  op: uint, *operand
]
operand = uint              ; immediate or child index, per the op table

; op assignment:
;   0 natlit      [0, value:uint]
;   1 bvlit       [1, sort, value:uint]
;   2 var         [2, name:sym, sort]
;   3 natscale    [3, k:uint, a:node]
;   4 natdiv      [4, k:uint, a:node]
;   5 zext        [5, sort, a:node]
;   6 trunc       [6, sort, a:node]
;   7 nat-to-bv   [7, sort, a:node]
;   8 bv-to-nat   [8, a:node]
;   9 bvshr       [9, a:node, k:uint]
;  10 load8       [10, memory:sym, index:node]
;  11 natadd      [11, a:node, b:node]
;  12 natsub      [12, a:node, b:node]
;  13 bvadd       [13, a:node, b:node]
;  14 bvsub       [14, a:node, b:node]
;  15 bvxor       [15, a:node, b:node]
;  16 bvand       [16, a:node, b:node]
;  17 bvult       [17, a:node, b:node]
;  18 bvule       [18, a:node, b:node]
;  19 bvselect    [19, c:node, t:node, e:node]
;  20 fold        [20, recurrence:sym, memory:sym, low:node, high:node,
;                  init:node, step-var:sym, acc-var:sym, step:node]

natcmp = [cmpop: uint, a: node, b: node]
; cmpop: 0 = le, 1 = lt, 2 = eq

; ---- evidence ----

loop-evidence = {
  1: uint,                    ; head block index
  2: sym,                     ; iteration variable
  3: [* natcmp],              ; bounds
  4: [* reg-fact],            ; nat facts
  5: [* reg-fact],            ; bv facts
  6: [* memory-fact],         ; memory facts
  7: [* map-fact],            ; positional map facts
  8: node,                    ; measure
  9: natcmp,                  ; measure lower bound
}

reg-fact    = [reg: uint, value: node]
memory-fact = [dst: node, src: node, len: node]
map-fact    = [dst: node, len: node, var: sym, expr: node]

; Semantic payload discipline beyond local node sortedness:
; - register indexes are architectural registers 0..15;
; - ABI binding registers are unique: a repeated register key cannot be
;   read as a conjunction because entry-state construction is positional;
; - nat facts, memory fact positions/lengths, measures and natcmp operands
;   are Nat;
; - bv register facts/results are Bv32;
; - output bytes and positional-map content are Bv8;
; - fold low/high bounds are Nat, init and step have the same accumulator
;   type, index and accumulator binders are distinct symbols,
;   step-variable occurrences are Nat, and accumulator occurrences carry
;   that accumulator type.
; - compositional contract variables are distinct: one logical variable
;   may not be the parameter of two different registers.
; - iteration variables are distinct across all loops in one entry, so
;   exit-count substitution cannot confuse two invariant binders (including
;   when a sequential transition frames one count into the next invariant);
; - positional-map content never mentions the evidence's own iteration
;   variable.  Enclosing iteration variables may occur and are instantiated
;   by crossing substitution, subject to position-binder shadowing; the
;   content's own lattice index is not part of a positional fact.
; Documents violating these payload disciplines are invalid inputs, not
; merely unproved goals.

; ---- the certificate ----

certificate = {
  1: uint,                    ; format version — 1 in the CBOR epoch
  2: bstr .size 32,           ; artifact sha256, raw bytes
  3: bstr .size 32,           ; contract sha256, raw bytes
  4: bstr .size 32,           ; model sha256, raw bytes
  5: sym,                     ; entry name
  6: symbols,                 ; symbol table — first-use order
  7: terms,                   ; term DAG — topological, hash-consed
  8: loop-evidence,           ; primary loop
  9: [* loop-evidence],       ; further loops in program order
  ? 10: composition,          ; call-composition bundle
}

symbols = [* text]
terms   = [* term-node]

composition = {
  1: span,                    ; caller entry span
  2: [* callee],
}
span   = [start: uint, end: uint]
callee = {
  1: text,                    ; entry name — informational; binding is by digest
  2: span,
  3: bstr,                    ; the callee certificate bytes — audited recursively
  4: bstr,                    ; the exact contract bytes the callee binds
}

; ---- the audit contract ----

audit-contract = {
  1: uint,                    ; contract format version — 1 in the CBOR epoch
  2: sym,                     ; entry
  3: symbols,
  4: terms,
  5: [* [reg: uint, value: node]],        ; abi bindings
  ? 6: length-domain,
  7: [* region],
  8: node,                              ; output base
  ? 9: [* [offset: uint, value: node]],   ; byte-exact outputs
  10: [* memory-fact],                    ; copy prefixes
  ? 11: [* map-fact],                     ; positional outputs
  ? 12: [* [reg: uint, value: node]],     ; register results
}

length-domain = {
  1: uint,                    ; min len
  2: uint,                    ; max len
  3: uint,                    ; len step
  4: node,                    ; length term
}

region = {
  1: sym,                     ; memory
  2: node,                    ; base
  3: node,                    ; length
  4: bool,                    ; readable
  5: bool,                    ; writable
  6: bool,                    ; initialized
}
```

Distinct region entries in one memory denote disjoint allocations.  Layouts
in which two contract regions overlap are outside the contract's domain:
the audit uses that separation both for write/read aliasing and for
copy-source provenance.  Permissions still govern every access inside the
footprint; separation is the allocation precondition, not an additional
memory access permission.

## The evidence input document

The generation-side input a third party writes for `amber-certgen
custom` is a third document type in the same family:

```cddl
evidence-input = {
  1: uint,                    ; format version — 1
  2: symbols,
  3: terms,
  4: loop-evidence,           ; primary loop
  5: [* loop-evidence],       ; further loops in program order
  ? 6: [* [reg: uint, value: node]],       ; hand-written abi bindings
  ? 7: [* region],                         ; hand-written regions
  ? 8: [* [offset: uint, value: node]],    ; byte-exact postcondition
  ? 9: node,                               ; output base
  ? 10: [* memory-fact],                   ; memory postcondition
  ? 11: [* [text, loop-evidence]],         ; compositional callees,
                                           ; sorted by entry name
}
```

The optional contract fields are all-or-nothing by certgen policy (not
by schema): either bindings, regions and output_base are all present —
the fully hand-written escape hatch — or all absent, in which case the
audit contract derives from the source spec.  Callee entries are arrays
of `[name, evidence]` pairs in strictly increasing name order, so a
permutation is a different, rejected encoding.

## Finite machine-code minimality evidence

The optimization prototype uses a fourth document type in the same
family.  It is deliberately separate from the artifact certificate: it
certifies a finite byte-cost minimality statement for a small straight-line
register fragment, not correctness of a linked program and not
microarchitectural performance.  `docs/machine-optimality-design.md`
defines the exact mathematical claim and trust boundary; this section
fixes the wire shape.

```cddl
opt-machine = {
  1: uint,                    ; width — 64 in model 4
  2: [* uint],                ; architectural registers, strictly increasing
  3: [* [reg: uint, input: sym]],  ; sorted by reg, unique regs and symbols
  4: uint,                    ; output register
}

opt-search-space = {
  1: [* uint],                ; operation ids, strictly increasing
  2: [* uint],                ; immediate values, strictly increasing,
                              ; each sign-extended-representable in 32 bits
}

opt-instruction = [op: uint, dst: uint, operand: uint]
opt-program = [* opt-instruction]

opt-counterexample = {
  1: opt-program,
  2: [* [reg: uint, value: uint]],  ; complete initial state, sorted by reg
}

optimality-evidence = {
  1: uint,                    ; format version — 1
  2: uint,                    ; optimality machine-model version — 6
  3: symbols,
  4: terms,
  5: opt-machine,
  6: node,                    ; specification root, Bv64
  7: opt-program,             ; candidate, with final ret implicit
  8: bstr,                    ; exact candidate bytes including c3 ret
  9: opt-search-space,
  10: uint,                   ; cost model — 1 = exact encoded byte count
  11: text,                   ; serialized bcert correctness proof
  12: [* opt-counterexample],
}
```

Model-6 operation ids are `0 = mov r64,r64`, `1 = add r64,r64`, and
`2 = sub r64,r64` (the register-direct forms of model 1) plus the
immediate forms `3 = add r64,imm`, `4 = sub r64,imm`, and
`5 = mov r64,imm32` (added in model 2) plus the bitwise register-direct
forms `6 = and r64,r64`, `7 = or r64,r64`, and `8 = xor r64,r64` (added in
model 3) plus the unary single-operand forms `9 = inc r64`,
`10 = dec r64`, `11 = not r64`, and `12 = neg r64` (added in model 4)
plus the bitwise immediate forms `13 = and r64,imm`, `14 = or r64,imm`,
and `15 = xor r64,imm` (added in model 5) plus the constant-count
shift form `16 = shl r64,imm8` (added in model 6).
The operation id alone fixes whether the third
instruction field is a source register number, an immediate value, or —
for the unary forms — unused.  A unary instruction carries zero in the
third field as its only canonical form; any other value is a rejected
second encoding of the same instruction, not a variant.
Registers use the architectural x86-64 numbers 0..15.  Immediate-form
encodings are canonical minimal-length x86-64 forms: the 83-group imm8
sign-extended encoding when the value is exactly sign-extended in 8 bits,
the 81-group imm32 encoding otherwise, and C7 for mov-immediate, which
has no imm8 form.  Unary encodings are the single-operand FF/F7 group
forms — REX.W, the group opcode (FF for inc/dec, F7 for not/neg), and one
mod=11 modrm byte whose reg field is the operation digit — three bytes in
every case.  The shift encoding is the C1 group form — REX.W, the C1
opcode, one mod=11 modrm byte with the shift digit, and one raw count
byte — four bytes always, since no imm32 shift-count encoding exists in
the architecture.  Shift counts are immediates of a different kind than
ALU operands: validation restricts them strictly below the operand width
(64), so hardware's modulo-width count masking is unobservable, the count
byte is injective in the operand value, and no semantically redundant
count enters the implementation space.  A declared immediate must be
exactly sign-extended in
32 bits; wider constants have no encoding in this fragment at all.  A
program's cost is the exact byte length of its instruction encodings plus
one byte for the implicit `ret`; "lower cost" means strictly smaller
under that same model.

Semantic payload discipline beyond the shared table rules:

- machine width is exactly 64; the machine register set, input bindings,
  and operation alphabet are nonempty; registers, input pairs, operation
  ids, and immediate values carry no duplicates and appear in the sorted
  order stated above; the immediate list itself may be empty, which simply
  admits no immediate-form instruction;
- every input and output register is in the machine register set, input
  symbols are nonempty, and input symbols do not use the reserved
  `optproof_init_r` scratch namespace;
- every instruction in the candidate and refutation programs uses only the
  declared operation alphabet and machine registers; every immediate
  operand is a member of the declared immediate set; every unary
  instruction carries zero in its third wire field, the only canonical
  form of an operand-less instruction; every shift count is strictly
  below the operand width, the only canonical form of a constant count
  under hardware's modulo-width masking;
- the specification root is `Bv64`; its reachable nodes are restricted to
  bitvector literals, width-64 variables, `bvadd`, `bvsub`, `bvxor`, and
  `bvand`; every free variable is width 64 and has a machine input binding;
- candidate bytes must equal the exact x86-64 encodings of the candidate
  instructions followed by `c3`;
- each counterexample initial state covers exactly the machine registers,
  in the same strictly increasing order;
- counterexample programs are ordered canonically by total cost, then
  length, then lexicographic instruction triples.  The set must be exactly
  the regenerated set of strictly cheaper programs in the declared finite
  implementation space — no omission, duplicate, or extra member;
- the text field is the canonical serialized clausal certificate whose
  input clauses must equal the audit-recomputed disequality CNF for the
  candidate output versus the specification.  The independent checker,
  never the producer's solver verdict, decides validity.

The canonical clausal-certificate text is the `bcert` serialization
implemented by `src/lrat.rs`:

```text
p bcert <vars> <n-input-clauses> <n-proof-steps>
i <lit> ... 0        ; each input clause, in CNF order
l <lit> ... 0        ; each derivation step, in derivation order
```

The last derivation step is the empty clause (`l 0`).  Input clauses all
precede derivation steps, every line ends with LF, and audit requires the
text to byte-equal the canonical reserialization of the parsed certificate;
whitespace-equivalent or reordered variants are not canonical evidence.

The document deliberately contains no claim field such as "optimal".
Optimality is the audit verdict derived from the exhaustive refutation
set, not producer metadata.

## Measured reality (migration completed)

Sizes on this repository's checked-in artifacts, legacy JSON vs the
hash-consed deterministic-CBOR encoding, exact bytes:

| artifact                              | legacy JSON |  CBOR | reduction |
|---------------------------------------|------------:|------:|----------:|
| crc32 evidence input                  |   1,789,565 |   370 |   4,836x  |
| filter2 evidence input (regenerated)  |     ~294,000| 4,101 |     ~72x  |
| byte-sum audit contract               |       8,465 |   184 |       46x |
| rowsum evidence input                 |       6,798 |   275 |       25x |
| byte-sum certificate                  |       3,733 |   266 |       14x |
| copy2-chunked certificate             |       7,650 |   575 |       13x |
| twoloop evidence input                |       3,646 |   134 |       27x |

The dominant factor is hash-consing, exactly as the format analysis
predicted: the crc32 evidence has only 57 structurally distinct
subterms — the 1.79 MB JSON was almost entirely duplication of a
handful of shared subexpressions.  The migration validated faithfulness
mechanically: structurally-distinct-subterm counts in the input equal
arena node counts exactly, and the python encoder and Rust decoder
cross-validate end-to-end (python-encoded evidence is audited and
certified; Rust-encoded evidence is decoded and mutated in the
harnesses).

## Numbering rules — the determinism core

1. **Symbols** are numbered in first-use order over a canonical traversal
   of the document: certificate structure before evidence, each evidence
   fact in its stored order, terms depth-first post-order within the
   arena assembly.  Generation is deterministic, so the table is unique.
2. **Term nodes** are emitted children-first: a node's index always
   exceeds every child index it references.  Assembly is structural
   hash-consing — the first occurrence of a distinct shape wins the
   smaller index — so identical subterms across ALL facts of the whole
   document share one node, and the table itself is unique.
3. **Decoders validate canonicity**: child indices in bounds and
   strictly below the containing node; no duplicate structural node;
   no unreachable garbage nodes; symbol indices in bounds.  A document
   failing canonicity is not a certificate at all — it never reaches
   the proof logic.

## What this migration deliberately does not do

- The in-memory `Term` type is unchanged in this step.  Hash-consing at
  rest is the persistence foundation; migrating the prover's internal
  representation onto the same arena discipline is a follow-on change
  with its own correctness surface.
- The pipeline proof format (proof v19, with its own `bitvectors`
  table) is a separate format family; its migration follows the same
  integer-assignment discipline but is out of scope here.
- Human-authored Amber source, contract sets, corpora, and receipts
  stay textual.
