# In-memory term arena migration

Status: implementation in progress.  Landed so far (all on main):

- 6378716 - memory-state unification (P1-3): `State::resolve_byte` is
  the single byte-resolution operation; instruction reads and the
  exit-goal scan are both thin clients.  Allocation separation applies
  to prefixes as range containment.
- 1206fe0 - arena substrate + substitution migration: `src/arena.rs`
  carries the hash-consed maximal-sharing arena, iterative import/export
  conversions, capture-avoiding substitution, free-variable collection
  and alpha-equivalence, validated by differential tests against the
  legacy implementation (13/13 green).  No consumer is migrated yet;
  the algorithms land validated alongside legacy so consumers can flip
  incrementally.

Continuation state - exact dependency order for the next slice:

1. The linear-arithmetic decision cluster is ONE indivisible migration
   unit (logic.rs lines ~689-1990): `LinearForm`/`of`/`equal`,
   `collect_linear_atoms`/`rebuild_linear_form`, `NatCmp::decide_under`
   and its guarded/division-axiom/equality-elimination/slack/fixpoint/
   sign-analysis layers, `fm_unsatisfiable`, and the helpers
   `substitute_nat_linear`/`replace_term`/`collect_nat_subtractions`/
   `collect_divs`.  `normalize_nat_under` depends on `decide_under`
   (the adoption check), so normalization cannot migrate before it.
2. THE subtlety of that port: linear-form atoms key on *strings* -
   `Var` renders by Display (`name:Sort`), everything else by the
   derived `Debug` format - and coefficient iteration order (lexicographic
   by key) determines the associativity nesting of rebuilt terms, which
   is observable downstream through structural congruence.  The faithful
   port must replicate the renderings exactly on arena nodes (a
   `debug_render`/`display_render` pair, itself differentially validated
   on a corpus before use) and keep the `BTreeMap<String, i128>` keying;
   replacing keys by TermIds is a tempting optimization that changes
   rebuild order and is therefore a semantic delta, not a migration.
3. Differential-validation pattern is established in `src/arena.rs`
   tests: run legacy and arena operations on shared corpus inputs,
   compare up to alpha-equivalence.  Reuse it operation by operation.
4. After the decision cluster - LANDED in 6712f41 as src/arena_logic.rs
   (renderings, ALinearForm, the full ANatCmp decision procedure,
   normalize layer, all differentially validated).
5. LANDED: the congruence engine (703d0f4 simplify, 885cc9e the
   engine itself).  src/arena_proof.rs carries the full cluster -
   equality rewriting, empty-fold elimination, the template matcher,
   refolding, the deep recursion - differentially validated on verdict
   equality.  terms_equal_dag collapsed to id equality; CONG_OWNERS and
   MATCH_OWNERS ceased to exist.  IMPORTANT design correction made
   during the port: the verdict/rewrite caches live INSIDE the Arena
   struct, not thread-locals - bare ids are only meaningful within one
   arena instance, so thread-local caches keyed by ids would be unsound
   across arenas.  The match cache survives as a thread-local because
   its lifetime is one top-level match, which never spans arenas.
   PRODUCTION STATUS: the proof.rs congruence entry points now bridge
   into the arena engine by default (fresh arena per hypothesis basis,
   thread-local).  Controls: AMBER_CONG_LEGACY=1 kill switch,
   AMBER_CONG_DUAL=1 dual-run validation returning the legacy verdict.
   Validated: lib suite 462/462 with the arena engine active; DUAL mode
   zero divergences on byte_sum_inductive and twoloop_certgen; sole-engine
   passes of certgen_custom, filter2_certgen, workspace_custom, p0,
   p1_stream --simd and zlib_stored.  No production caller bypasses the
   bridge: every congruence query in symexec/stage3/proof goes through
   the public entry points.  Performance note: filter2_certgen runs in
   64s under the arena engine against the 95s legacy baseline - maximal
   sharing plus id-keyed caches beat pointer-keyed memoization even
   with the conversion boundary still in place.
6. Remaining consumers: symexec constructs terms natively in the arena
   (the deep producer migration), then proof/stage3/spec_audit state
   plumbing drops the conversion boundary, then certcbor direct table
   adoption.

Freshness naming discipline is already replicated in the arena
substitution (`{binder}$f{N}` global counter).  Deep-chain conversions
need the 64MiB-stack threading discipline the binaries use.
Scope: the verifier's internal term representation, the memory-state
model, and the proof engine's cache discipline.  Out of scope: new
logical expressiveness, new instruction coverage, the surface language.

## Why

Three independent pressures converge on the same refactor:

1. **Cache soundness.**  The proof engine memoizes by `Rc` pointer
   identity.  Every such cache must prove the keyed nodes outlive their
   entries; the substitution memo's ephemeral alpha-renaming tree
   violated exactly that and produced nondeterministic wrong hits
   (fixed in 8c580c1 by owner retention).  Each new pointer-keyed cache
   re-opens the same obligation.  Hash-consed stable ids eliminate the
   entire class: a `TermId` is a small integer whose referent is
   immortal for the arena's lifetime, so `(TermId, TermId)` cache keys
   can neither dangle nor be reused.

2. **Structural equality cost.**  Congruence, substitution, normalization
   and simplification all recurse structurally over shared dag positions;
   the engine carries per-call-site memo tables to stay polynomial.
   With hash-consing, structural equality is an integer comparison and
   the dag is maximal-shared by construction: the memo tables for
   *equality* disappear, and the remaining memo tables (rewrite results,
   congruence verdicts) key on ids directly.

3. **Representation drift.**  The CBOR wire format is already a
   hash-consed arena of flat integer-op nodes (`src/certcbor.rs`).  The
   in-memory representation is a different, pointer-based tree.  Every
   document encode/decode converts between them structurally.  Aligning
   the internal arena with the wire arena makes serialization a table
   copy and — more importantly — makes the *validator's* structural
   invariants (topological order, hash-consed uniqueness) true of the
   internal representation at all times, so canonicality stops being a
   wire-only property.

Non-goal: making logical equivalence cheap.  Ids decide only structural
equality; arithmetic congruence, linear normalization and the fold
calculus remain proof-search problems with exactly the same logical
content as today.

## Design

### Arena

```text
struct Arena {
    nodes:   Vec<Node>,          // index = TermId, immutable once pushed
    cons:    HashMap<NodeKey, TermId>,   // hash-consing table
    symbols: Vec<Box<str>>,      // index = SymbolId
    symcons: HashMap<Box<str>, SymbolId>,
}

type TermId   = u32;
type SymbolId = u32;

enum Node {
    NatLit(u64),
    BvLit(Sort, u64),
    Var(SymbolId, Sort),
    NatAdd(TermId, TermId),
    ... // one variant per Term constructor
    Fold {
        recurrence: SymbolId,
        memory:     SymbolId,
        low:   TermId,
        high:  TermId,
        init:  TermId,
        step_var: SymbolId,
        acc_var:  SymbolId,
        step:  TermId,
    },
}
```

Construction is arena-mediated and maximal-sharing:

```text
fn add(&mut self, n: Node) -> TermId      // hash-cons
fn bvadd(&mut self, a: TermId, b: TermId) -> TermId  // per-variant helpers
```

`TermId: Copy + Eq` — structural equality is `==`.  Node operands are
fixed-size so `Node` stays small; children before parents by
construction, which is exactly the wire format's topological invariant.

### Binders: names now, de Bruijn later (maybe)

The first migration keeps `step_var`/`acc_var` as interned *names*.
Alpha-renaming and the capture-avoidance machinery keep their current
semantics — only the string type changes.  De Bruijn indices would make
alpha-equivalence structural and delete the renaming machinery, but they
change the meaning of every fold manipulation site at once; doing that
inside the representation migration compounds two risky semantic moves.
Re-evaluate after the migration is green: if the renaming machinery
still shows up in profiles or bug reports, a follow-up migration of the
fold representation alone is a much smaller diff.

`Box::leak` string interning disappears entirely: every variable,
recurrence and memory name becomes a `SymbolId` into the arena's table.
Long-running processes (LSP, proof services) stop leaking.

### Memory, not memory objects

Memory identities (`mem0` etc.) become `SymbolId`s like any other name.
The memory *state* model is a separate unification — see below.

### Migration strategy: strangler, green at every commit

The `Term`/`Rc<Term>` graph has ~2300 use sites; a big-bang migration
is not reviewable.  Sequence:

1. `src/arena.rs`: Arena/Node/TermId/SymbolId, hash-consing, per-variant
   constructors, `Term` → `TermId` import and `TermId` → `Term` export
   conversions, unit tests including maximal-sharing and roundtrips.
2. Migrate the algorithms with the worst pointer-keyed caching first:
   `Term::substitute` and the deep normalizers in `logic.rs`, then the
   congruence engine in `proof.rs`.  These are the sites where owner
   retention, taint tracking and pointer hygiene are subtlest; the arena
   deletes that machinery outright.
3. Migrate the producers: `symexec.rs` state construction, then
   `spec_audit`/`stage3`/`cert` contract paths.
4. Migrate the codec boundary last: `certcbor` encode becomes a table
   copy; decode validates and adopts the table directly.
5. Remove `Rc<Term>` when no consumer remains.

Each step is a commit with the full gate suite green.  Steps 2–4 convert
at module boundaries where unavoidable; conversions are exact and local.

A hard rule for the whole migration: **no algorithm changes**.  Ordering
heuristics, fuel discipline, unfold depths, hypothesis scope filtering —
everything byte-for-byte as today.  Where hash-consing changes sharing
topology (and therefore cache-hit rates and runtime), that is acceptable
performance drift, never a semantic delta.

## Memory-state unification (P1-3), independent of the arena

`State` today carries four overlapping memory descriptions — `writes`,
`prefixes`, `map_prefixes`, `shadows` — and the consumers do not agree
on what they mean:

- instruction reads resolve through all four in a priority order;
- exit-goal byte checks consult `writes` and fall back to initial memory
  only, so a byte described by a copy or map prefix is invisible there;
- the invariant validation uses yet another projection.

The unification introduces one operation — **byte resolution** — with a
single meaning used by every consumer:

```text
enum ByteResolution {
    Written(Term),   // exact byte value, produced by this execution -
                     // copy and map forwarding instantiate their byte
                     // values into this arm (the distinction the consumer
                     // needs is written-vs-not, not why)
    Shadowed,        // unknown — a call may have written anything
    Initial,         // provably never written: initial memory byte
    Unresolvable,    // aliasing/membership undecidable: byte unknown
}

fn resolve_byte(state, address, hypotheses) -> ByteResolution
```

Priority: newest write that provably hits; then copy-prefix membership;
then map-prefix membership; then shadow coverage (unknown); then
initial, which requires proving *every* write/prefix/shadow misses.
Anything undecidable is `Unresolvable`, and consumers decide case-by-case
whether that is a failure (exit goals) or a fall-through (reads during
execution need the opaque-load conservative path).

Exit-goal checking is then a thin client: resolve the byte, compare
against the obligation with the same congruence basis as today.  The
"unwritten means initial" rule is no longer a separate approximation —
it is the `Initial` arm of the one resolution operation, justified by
the same miss-proofs the write-scan performs today.

This lands before the arena migration reaches `symexec`/`stage3`, so
the migration moves the unified shape rather than four divergent ones.

Status update: implemented in 6378716 with one refinement over the
sketch above - allocation separation applies to prefixes as *range
containment*, not root membership, because root membership cannot
decide the len-0 edge and a prefix is a range.  The exit-goal scan and
the instruction-read path are both thin clients of `State::resolve_byte`
now.

## Generator/checker separation: direction only

The review's architectural target — a small checker validating proof
artifacts produced by an untrusted, heuristic-rich generator — is
endorsed, but it is *not* part of this migration.  What this migration
does for it: hash-consed ids, canonical internal representation and one
memory-resolution semantics are the prerequisites for writing down what
a "proof artifact" even is.  The separation itself is designed after the
arena lands, against the concrete shape of the migrated engine.

## Risks

- **Hash-consing changes sharing topology** - cache-hit rates and thus
  runtimes move in both directions.  Mitigation: the timing gates
  (certgen family) catch regressions; per-step measurement before
  committing.
- **Node-key hashing cost** on the hot path.  Node keys are small and
  the hash is constant-work; the equality recursions it deletes are not.
  Measure, do not assume.
- **Partial-migration boundary churn** - converting `Rc<Term>` and
  `TermId` at module boundaries can cost more than it saves
  mid-migration.  Accept it as transitional; the end state has no
  boundary.
- **Recursion depth** - iterative export/import where the CBOR codec
  already proved the pattern (10k-deep chains).

## Producer migration (branch arena-symexec, commits 42ba560..ongoing)

The symbolic-execution producer and proof consumers now operate on the
shared construction arena end to end:

- `symexec::State` carries `TermId` registers, natural correspondences,
  write/prefix/map/shadow extents and `ANatCmp` hypotheses throughout;
  instruction stepping, byte resolution, copy/map forwarding, fold
  relocation and the call-composition machinery construct through the
  global helpers (`gnat_add`, `gbv_xor`, `gsimplify`, ...).
- The hypothesis pipeline is `ANatCmp` everywhere inside the engines;
  legacy `NatCmp` survives only at the region/contract/wire boundary
  (`region.rs` is still legacy at rest) with `export_hypotheses` as the
  one conversion point.
- `LoopEvidence` is arena-side for bounds/measure/facts; certcbor
  converts once at encode/decode (`legacy_cmp`, `anatcmp_of`).  The
  canonical wire format is unchanged - this is representation, not
  schema.
- The legacy congruence engine in proof.rs is EXCISED, not deprecated:
  `terms_congruent_under_global` and the rewrite/collapse/refold family
  in `arena_proof.rs` are the only implementation.  The
  AMBER_CONG_LEGACY/AMBER_CONG_DUAL operational controls are gone with
  the oracle; the arena_proof regression tests pin the validated
  verdicts directly.
- REENTRANCY DISCIPLINE: construction helpers borrow the global arena
  per operation.  Never evaluate a g-helper inside a `with_global`
  closure - hoist construction out.  upper32_zero_holds nested exactly
  this way and panicked on the certgen register-result path; the
  backtrace pinpointed it and the fix is the documented pattern.

Validation of the producer migration:

- byte_sum acceptance green end to end (x86-64 and wasm verification,
  4160 obligations each, mutation refutation).
- filter2_certgen green (certificate emission, independent audit, both
  corruption refusals) - the heaviest stage-3 composition gate.
- certgen_custom, twoloop_certgen, byte_sum_inductive, sub4_filter all
  green including negative controls.
- lib suite conversion: the test corpus compiles against the arena
  pipeline; regression tests pin oracle-validated outputs where the
  differential oracle completed its work and was excised.

Landed since (branch arena-symexec):

- e957178: certcbor direct tables - intern_global walks the shared
  arena DAG in the legacy walker's exact post-order, reconstruct_global
  builds ids through pure hash-consing constructors in one forward
  sweep.  MemoryFact/MapFact carry TermId end to end.  Legacy
  comparison codec paths deleted.  Validated: 463/463 + all six
  certgen gates (byte_sum, filter2, custom, twoloop, sub4, inductive).
- 14185e6: region machinery arena-native - containment/disjointness/
  split legality decide through ANatCmp::decide_under_global, the
  per-access memory-safety hot path drops its export conversions, and
  export_hypotheses is dead and removed.  Validated end to end.
- d951049: contract surface - EntryAudit bindings/postcondition/
  output_base/register_postcondition and spec_audit's DerivedContract
  carry TermId; cert.rs/certgen convert at the document boundary.
- 5628e8f: spec internals - the derivation machinery interns during
  elaboration exactly as designed above.
- e4a32c7: legacy cluster deletion - 2806 production lines excised.
  The symexec legacy simplify copy (944 lines) and the logic.rs decision
  machinery (LinearForm, hypothesis-directed normalization, NatCmp
  decide chain, fm_unsatisfiable - 1311 lines) are gone.  The migration
  oracles retired with the machinery: differential test helpers now pin
  mathematically evident verdicts, assert idempotence and sort
  preservation, and smoke-execute the adversarial corpus, while the
  acceptance gates carry end-to-end protection.
- 36e7d85: certcbor document layer arena-native - ContractDoc and its
  fact docs carry TermId at rest, the codec interns and reconstructs
  directly in the global arena, and the retired legacy walkers
  (intern_term, reconstruct) are excised.  cert.rs boundary conversions
  disappear in both directions.  Evidence construction joins the same
  discipline: the byte_sum/copy fixtures and evidencegen build directly
  with the global constructors.  Validated by the full six-gate set
  including corrupted-certificate rejection.
- e5d3c06: refinement bridge arena-native - term_to_bv_global walks
  hash-consed nodes directly, refine.rs drops every export round-trip,
  the legacy term_to_bv walker is excised.
- cff8480: development probes arena-native.  Production construction is
  legacy-free outside the import machinery and the enum definition.

- 686b0a6: test corpus arena-native end to end.  The ~1000 legacy
  construction sites in the test modules convert to direct arena
  construction; oracle-bearing tests convert semantically - substitution
  differentials pin alpha-equivalent expectations (the capture-avoidance
  binding structure is exactly what the pins discriminate), the renderer
  corpus pins golden Debug/Display strings captured from the live oracle
  (byte-exact stability stays load-bearing because equality elimination
  parses the renderings back), and linear-equality verdicts pin the
  mathematically evident outcomes.  Production residuals clear in the
  same pass: the dead anatcmp_of shim is removed and error-path rendering
  positions use the arena-native display renderer.
- final slice: the legacy representation itself retires.
  The Term and NatCmp enums, their tree walkers (sort, check,
  substitute, free_vars, children, renderers), the import/export
  boundary machinery in arena.rs (iterative walkers, memoized global
  conversions, leak_name/clone_shallow), ANatCmp::import, and the
  boundary self-tests are excised - logic.rs falls to the Sort/Decision
  vocabulary at 60 lines from 877.  Every remaining `Term::` hit in the
  tree is either a comment or the unrelated stream_proof/BitTerm types.

The migration is complete: terms exist only as hash-consed nodes in the
global construction arena, and the canonical certificate wire format is
the sole serialization the system admits.

## Post-migration measurement (R16, 2026-12-14)

Verification time and peak memory compared between the pre-migration
baseline (`d25edbc`, the parent of the arena foundation) and the
post-migration tree, both built with the pinned 1.100.0 toolchain on the
same Windows host.  Methodology: the three committed certificates common
to both trees (same logical proofs - byte-sum inductive, copy-disjoint,
copy2-chunked composition - in the respective wire formats), audited
through `audit-cert` over identical artifact bytes, 5 repetitions each,
peak memory sampled as process-tree RSS at 2ms granularity.  End-to-end
`verify` (generation plus audit) was additionally measured over the
byte-sum and png-idat package harnesses, which are byte-identical harness
scripts in both trees.

### Certificate audit path (solverless checking of committed certificates)

| workload | baseline wall | arena wall | baseline peak | arena peak | cert bytes before/after |
|---|---|---|---|---|---|
| byte-sum (43B body, inductive) | 31.8ms | **18.8ms (-41%)** | 6.6MB | **2.1MB (-68%)** | 3733 / 266 (-93%) |
| copy-disjoint (22B body) | 21.2ms | 19.2ms (-9%) | 2.1MB | 2.1MB | 2777 / 225 (-92%) |
| copy2-chunked (64B body, composition) | 19.0ms | 17.5ms (-8%) | 2.0MB | 2.1MB | 7650 / 575 (-92%) |

The byte-sum audit is the workload with real inductive content (loop
invariant normalization and fold reasoning), and it shows the
representation win directly: 41% wall reduction and a peak-memory
reduction from 6.6MB to the 2.1MB process floor.  The smaller proofs sit
at the floor already, so their times move only marginally - process
startup dominates both.  Certificate sizes collapse by ~92% across all
three workloads; that is the canonical CBOR encoding replacing verbose
JSON, and it is part of the migration rather than a separate improvement
since the wire format was redesigned alongside the representation.  (The
arena byte-sum max of 5.3MB against a 2.1MB median is first-repetition
cold-cache variance, visible in both versions' first repetitions.)

### End-to-end verify (generation + audit, full package harnesses)

byte-sum and png-idat show no significant difference between versions:
medians within a few milliseconds of each other around ~0.29s (byte-sum)
and ~0.77s (png-idat), peak memory ~90MB generation-side in both.  These
pipelines are dominated by fixed costs - process creation, artifact
decode, SAT certificate checking for the bounded proofs - where term
representation is not the bottleneck.  The generation-heavy case where
representation dominates was measured mid-migration: filter2 certgen ran
95s on the legacy representation against 64s under the arena engine even
with conversion-boundary overhead still present (`67ade14`), a 33%
reduction on exactly the normalization-bound workload class the arena was
built for.

### Honest reading

The migration is performance-neutral on fixed-cost-dominated verification
and meaningfully positive where the representation is exercised: inductive
audit checking (-41% wall, -68% peak on byte-sum) and generation-heavy
composition (-33% on filter2 mid-migration).  Peak memory never regressed
in any measurement.  The audit-path numbers are the cleaner comparison
because both versions check the same logical certificate content; the
end-to-end numbers include generation machinery whose cost structure the
migration did not target.
