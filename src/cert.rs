//! Certificates: serialized evidence bundles bound to the exact artifact,
//! contract, and ISA-model digests they were produced for.
//!
//! The certificate is what makes evidence *independent*: it is data, not
//! code in the checker.  `audit_certificate` re-computes the three digests
//! from what is actually presented and rejects the certificate as stale
//! before looking at any evidence — a proof of a different artifact, an
//! older contract, or a different model version is `InvalidCertificate`,
//! never `Verified`.
//!
//! The persistent format is deterministic CBOR over a hash-consed term
//! DAG, specified in `docs/cbor-format.md` and implemented in
//! `certcbor.rs`.  This module owns the semantic layer: digest binding,
//! the semantic validation of the contract, and the compositional
//! chain — everything that is reasoning about meaning rather than about
//! encoding.

use crate::certcbor::{
    self, CertificateDoc, CompositionDoc, ContractDoc, MapFactDoc, MemoryFactDoc, RegionDoc,
};
use crate::common::digest;
use crate::logic::Sort;
use crate::proof::Verdict;
use crate::proof::{MapFact, MemoryFact};
use crate::region::{Permissions, Region};
use crate::stage3::{AuditReport, EntryAudit, LengthDomain};
use std::collections::HashSet;
use std::sync::{Mutex, OnceLock};

/// Identity of the instruction-model the evidence was produced against.
/// The decoder, the symbolic semantics, and the proof rules together form
/// the model; any semantic change must change this string, which stale
/// certificates are then rejected by.
///
/// v3: the 32-bit cmovcc false arm now zeroes the upper half (IA-32e
/// discipline), register results and invariant positions discharge
/// upper32-zero obligations, composition propagates transitive clobber
/// sets and callee length domains, fold binders are scope-protected in
/// normalization, and zero/preserve output rules convert into byte
/// obligations.  Certificates issued against the v2 meanings of any of
/// these are not re-checkable under v3 and must be regenerated.
///
/// v4: hierarchical nested-loop verification lands - crossings apply
/// inner-loop summaries with the verified-callee memory discipline
/// (footprint shadows, write-log and prefix invalidation), memory-fact
/// checking gains directed decomposition, byte resolution gains the
/// shadow scan's allocation-separation skip, and nested loops carry a
/// write-containment obligation.  Every addition is exact, so v3
/// certificates re-check identically; the bump is the discipline, not
/// an incompatibility.
///
/// v5: the spec-to-contract translation generalizes the copy shape to
/// output[0..len*k] = input - the memory postcondition length, the
/// output region length, and the input region sizing all follow the
/// copy extent.  For k = 1 every derivation is byte-identical to v4, so
/// v4 certificates re-check identically; the bump is the discipline,
/// not an incompatibility.
///
/// v8: composition's memory-write discipline now covers pointwise map
/// summaries end to end.  A loop summary's footprint extents include the
/// map destinations, so overlapping prior write-log entries are dropped,
/// copy prefixes are invalidated, and the footprint shadows as before;
/// map-prefix facts themselves are invalidated by later overlapping
/// writes exactly as copy prefixes always were, so a stale map can no
/// longer forward content for bytes a newer write owns; and the
/// strict-provenance pristine-source scan rejects copy sources
/// overlapping map-written regions exactly as it does byte stores,
/// shadows, and copy-prefix destinations; and the crossing substitution
/// instantiates a crossed loop's variable throughout nested map facts -
/// footprint and content positions alike - exactly as it always did for
/// the copy facts, so a nested map no longer forwards content
/// parameterized by a loop counter that no longer exists.  The first
/// two were soundness holes in byte resolution - write-log and
/// map-prefix forwarding are consulted before the shadow fallback, so
/// stale entries won over newer writes - the third let a copy fact
/// anchor in initial memory bytes a map summary had overwritten, and
/// the fourth left dead iteration symbols in facts downstream
/// resolution would forward.  v7 certificates whose derivations never
/// exercised a stale overlap re-check identically; the bump is the
/// discipline, not an incompatibility.
///
/// v9: the arithmetic decision procedure no longer introduces slack
/// witnesses under textual names certificate symbols can capture.  The old
/// witness for a strict inequality was predictably spelled slackN, so an
/// adversarial equality hypothesis mentioning that symbol could collapse
/// the existential slack and manufacture arithmetic facts.  Witnesses are
/// now chosen outside every natural variable in the query and hypothesis
/// basis.  The natural-subtraction contract is also pinned explicitly as
/// exact partial subtraction rather than saturating monus, and region
/// recombination uses the guarded semantic equality boundary.  v8
/// certificates whose derivations never collided with a slack witness
/// re-check identically; the bump is the discipline, not an
/// incompatibility.
///
/// v10: nested native stream-composition validation now treats every
/// register outside its explicit volatile-register model - in particular
/// callee-saved registers whose raw discriminants exceed the compressed
/// executor array - as a controlled validation error rather than an index
/// panic.  No previously valid artifact changes meaning: the admitted
/// alphabet still contains no callee-saved write, and the scalar and SSE2
/// up_commit chains accepted by the v9 checker re-check identically.  The
/// bump is the composition-validation discipline, not an incompatibility.
///
/// v11: copy-prefix facts are once again anchored only in initial memory.
/// The sequentially-dependent-loops increment had weakened extension to
/// compare a copied byte with the mutable CURRENT source and had added a
/// timestamp-less transitivity rule over simultaneously in-scope prefixes.
/// Both were unsound: a source overwritten before being copied could be
/// re-anchored into mem0, and copy(dst,mid) plus copy(mid,src) does not
/// imply copy(dst,src) when mid changed between the two copies.  Extension
/// now always compares against mem0 at the stated source, transitivity is
/// removed, and dependent evidence must instead name the direct
/// initial-memory provenance that byte resolution actually forwards.
/// Certificates whose copy sources were pristine inputs re-check
/// identically; the bump is the memory-provenance discipline, not an
/// incompatibility.
///
/// v12: hierarchical crossing substitution is binder-aware and internal
/// existentials are collision-free.  A map fact's position variable is a
/// binder local to its content expression: a crossed iteration variable
/// of the same name no longer substitutes through it, and loop exit-count
/// / register-havoc names are chosen only after every input symbol -
/// metadata symbols included - has been interned, skipping any spelling
/// the certificate already controls, and a position binder escaping into
/// its own footprint or ambient hypotheses is rejected as malformed rather
/// than given a capture-prone reading.  Previously accepted certificates
/// used disjoint ordinary names and re-check identically; the bump is the
/// binding-and-freshness discipline, not an incompatibility.
///
/// v13: call composition and fold binding close the remaining instances
/// of the same trusted-namespace and memory-summary classes.  Post-call
/// clobbered registers are collision-free internal existentials rather
/// than predictable `havoc_r*_at` spellings; callee-result pristine-memory
/// scans treat map summaries as writes; byte stores invalidate map facts
/// just as they invalidate copy facts; fold alpha-normalization and
/// capture-avoiding renames are fresh against the arena-wide input symbol
/// table rather than only the two bodies being compared; malformed fold
/// binder/type shapes and wrong-sorted or out-of-range contract/evidence
/// payloads are controlled validation errors rather than constructor
/// panics.  Ordinary certificates generated by the pipeline already
/// satisfied these disciplines and re-check identically; the bump is the
/// proof-rule/validation discipline, not an incompatibility.
///
/// v14: the fold calculus and compositional substitution close the
/// remaining binding/identity holes found in this review.  One-step
/// unfolding alpha-renames fold binders before substitution so free
/// variables in the range bounds cannot be captured by the sequential
/// implementation.  Refolding no longer treats a recurrence key as
/// semantic identity: the accumulator's step body must agree with the
/// recognized step up to alpha-renaming, and its endpoint must be
/// provably ordered before a half-open range can gain one step.  Callee
/// contract variables instantiate simultaneously rather than by chained
/// textual substitution; repeated compositional parameter variables are
/// rejected, and hierarchical loop evidence must use distinct iteration
/// variables so exit-count substitution cannot confuse two binders.
/// Copy-prefix relocation of result folds applies only to positional
/// memory scans over the caller's memory object whose index is used as
/// the copied byte address.  Existing generated certificates use ordered
/// ranges, distinct binders and one-to-one parameter variables, so they
/// re-check identically; the bump is the binding-and-instantiation
/// discipline, not an incompatibility.
///
/// v15: bounded-machine width/address discipline is exact at three more
/// boundaries: low-byte residues of wider arithmetic no longer acquire
/// invented zero upper bits in width-32/64 bitvector conversions; native
/// shr r64 uses the full operand width with the x86 low-six-bit count
/// rather than the width-32 shift model; and Wasm static memory offsets
/// form the specification's widened mathematical effective address rather
/// than a signed/wrapping 32-bit displacement.  Nonconstant width-64 shifts
/// outside the small bitvector fragment now fail closed instead of being
/// approximated.
///
/// v16: refolding instantiates the recognized step variable with the
/// accumulator endpoint through the arena's sorted, capture-avoiding
/// substitution.  The prior template-only textual substitution did not
/// descend into nested folds and was sort-insensitive, so a step-shaped
/// chain using an uninstantiated nested address could be collapsed as if
/// it were the next recurrence step.  Ordinary flat recurrences re-check
/// identically; the bump is the fold-instantiation discipline, not an
/// incompatibility.
///
/// v17: positional map evidence is validated against its binder discipline:
/// the content expression may mention enclosing iteration variables (which
/// crossing substitution instantiates, subject to position-binder
/// shadowing) but never the evidence's own iteration variable.  Invariant
/// instantiation substitutes that variable throughout the footprint while
/// deliberately leaving the positional content uninstantiated; admitting
/// it in the content would evaluate footprint and content at different
/// iteration counts.  The spec-to-contract boundary also closes two
/// footprint/coverage validation gaps: a scaled input copy len*k (k > 1)
/// cannot coexist with a scratch arena physically rooted at input+len,
/// and fixed-position output translations require every byte in the
/// write prefix to have exactly one expression/zero/preserve meaning.
/// Memory-position fold translation is lexically scoped and capture-aware:
/// a variable used both as input(i) and inside composite index arithmetic
/// is rejected rather than shifting the arithmetic occurrence by src, the
/// internal memory binder is freshened when a logical surface binder uses
/// its spelling, and same-named nested logical folds shadow it exactly as
/// the surface language specifies.  Spec index arithmetic is checked i64
/// arithmetic rather than release-mode wrapping, and every derived term is
/// closed over the ABI's contract variables: accumulator, loop-local, or
/// ABI-foreign memory-base variables cannot leak into a contract as
/// invented ambient inputs.  Surface bitvector coercions and arithmetic
/// are width-checked at translation time rather than inheriting the
/// arena's deliberately permissive rewrite intermediates, and fold
/// accumulators remain width 32 exactly as the bounded evaluator requires.
/// Derived scratch arenas are uninitialized read-write memory, matching
/// the machine's read-before-write fault discipline instead of inventing
/// initialized scratch contents.  Call-site read extents covered by live
/// or expired copy/map write footprints carry write-before-read
/// initialization evidence, so compositional scratch chains remain exact
/// without weakening the uninitialized-region rule.  ABI binding registers
/// are unique in both contracts and direct entry
/// evidence: a repeated register cannot be a conjunction because state
/// construction assigns registers positionally.  Loop iteration binders
/// are distinct across every loop in one entry, not only nested loops:
/// sequential composition frames one loop's exit count into the next
/// invariant and same-spelled binders would be capture-equivalent.
///
/// Composition memory provenance is now evaluated at the call instant
/// rather than after call-site invalidation, over both live exact writes
/// and the archived expired-write history.  Opaque call/loop write
/// invalidation respects proven allocation separation, but invalidated
/// writes remain interference history: being stale as a current value is
/// not evidence that the memory was pristine when a callee read it.
/// Loop memory facts are complete write frames at every invariant cut.
/// Initialization, preservation, and sequential transitions require all
/// direct writes and crossed footprints to land inside the union of copy
/// and positional-map facts; facts relied upon for per-iteration writes
/// use the monotone-affine footprint fragment, while constant frame facts
/// may carry memory written before the loop.
///
/// Generated certificates already use positional content, canonical
/// non-overlapping layouts, distinct iteration binders and fully-covered
/// outputs, so they re-check identically; the bump is the validation
/// discipline, not an incompatibility.
///
/// v18: the exact branch vocabulary gains the near rel32 unsigned
/// carry-flag forms jb (`0f 82`) and jae (`0f 83`); their rel8 spellings
/// remain outside the stage-3 vocabulary.  Concrete, bounded, stream and
/// symbolic control flow agree on the CF polarity.
/// Flag-writing comparisons and subtractions now carry natural unsigned
/// comparison provenance only when the operands' exact natural readings
/// are proven to fit the width the instruction observes; inc/dec preserve
/// that provenance exactly because they preserve CF, while other flag
/// writes invalidate or replace it fail-closed.  Unsigned branch edges add
/// the strict inequality or its complement as natural hypotheses only from
/// that exact provenance, never from a wraparound guess.  A conditional
/// edge whose target is also its fall-through block is degenerate in the
/// block graph: because the two architecturally distinct outcomes are
/// indistinguishable there, it carries neither zero-test nor unsigned
/// polarity as a path hypothesis.  Congruence rewriting also uses the
/// exact equality consequence of antisymmetric natural inequalities
/// (`a <= b` and `b <= a`), the shape produced by a
/// forward counter's invariant upper bound and unsigned exit edge.
/// Existing countdown certificates do not use the added branch forms or
/// equality derivation, but the accepted machine/proof vocabulary has
/// changed, so the model identity changes by discipline.
///
/// v19: the custom-entry decoder completes its shift discipline.  shr32
/// now reaches the extended registers through the REX.B prefix exactly
/// as the flat decoder and the and-with-immediate custom decode already
/// read it, and both shift widths reject counts outside the width's
/// unmasked range (1..=31 and 1..=63) - a count the hardware masks to a
/// different shift is not the division the natural-number correspondence
/// performs, so admitting it described a machine that does not exist.
/// No emitted artifact carries such counts - the assembler never
/// produces them - so the tightening invalidates no honest input; the
/// vocabulary widening is the extended-register form.
///
/// v20: the simplifier gains two rewrite rules of the pure
/// constant-evaluation and bitwise-identity class, both width-exact.
/// The first canonicalizes zext-w(trunc-n(x)) - with x already at width
/// w and n strictly below it - to the mask and-w(x, 2^n - 1): the two
/// are bit-for-bit the same operation, keeping the low n bits of x and
/// zeroing every higher bit.  A memory-carried recurrence reads its own
/// output byte back as the zext-of-trunc shape through the byte load
/// semantics, while a spec whose recurrence masks the accumulator
/// before shifting writes the same operation as the and - the average
/// predictor's shr32one(and32(acc, 255)) is the exact instance - and
/// without the canonicalization the two spellings of one bitwise
/// function never meet syntactically, leaving the nonlinear recurrence
/// congruence out of reach no matter how the arithmetic is rearranged.
/// The second completes the bitvector literal algebra: and of two
/// literals folds to a literal, the same concrete constant evaluation
/// the other binary bitvector operations already carried.  The base
/// case of a masked recurrence step exposes the gap - the empty prefix
/// fold eliminates to the zero accumulator, and the mask over that
/// literal must collapse before the shift identity and the additive
/// zero can cascade the unfolded step body to the plain input byte the
/// peel stores.  Neither rule introduces a semantic assumption: both
/// are evaluation of constants or restatement of one bitwise function,
/// the soundest class the simplifier admits.  What changes is which
/// proofs close - obligations that were undecided now decide - so the
/// proof rules have changed and the model identity changes by
/// discipline.
///
/// v21: the byte-mask canonicalization moves from a simplifier rewrite
/// to a congruence bridge.  The v20 rewrite was semantically exact -
/// zext-of-trunc and the mask conjunction are one bitwise function -
/// but a global rewrite of the byte-extraction idiom rewrites
/// intermediates everywhere inside the fragile congruence searches of
/// the rows certificates: identical inputs, divergent search, and the
/// filter2 transition initialization fell undecided on a proof that
/// had closed since long before.  The bridge keeps the same bitwise
/// identity but changes no shape anywhere - it is a comparison path
/// inside constructor-matched congruence only, firing exactly when a
/// zext-of-trunc already faces a mask conjunction across an equality
/// question.  Nothing rewrites, so every term keeps the spelling its
/// author chose and the searches the corpus already closes are
/// untouched; the average filter's readback byte and the spec's mask
/// meet because the bridge compares their operands, not because
/// either became the other.  The and-literal folding of v20 stands -
/// concrete constant evaluation never perturbs a search.  The proof
/// rules have changed again, so the model identity changes by
/// discipline.
///
pub const MODEL_ID: &str = "amber-x86-64-restricted-v21";

/// Intern a string as `&'static str`, deduplicated through a global pool.
/// Certificates are few and small; the pool bounds memory to the distinct
/// names actually seen.
/// Process-lifetime string interning for the `&'static str` name fields
/// of the structural audit types (regions, memory facts, entry roles).
///
/// Ownership and lifetime discipline (R14): the leak is structural, not
/// accidental - the audit types carry `&'static str` because they cross
/// produce/audit boundaries with no owner to borrow from, so interning
/// is what keeps the representation cheap.  The pool grows with the
/// DISTINCT names in consumed input, bounded proportionally by input
/// bytes (small constant amplification), and never shrinks.  That is
/// acceptable for the one-shot CLI processes the pipeline currently
/// runs in, but it is a documented remediation item before any
/// long-running verification service: the migration path is replacing
/// the name fields with owned or arena-interned representations
/// (`String`/`Rc<str>` or symbol ids), which touches Region, the
/// proof.rs fact types, the Role enums and their consumers together -
/// deliberately one refactor, since half-measures would leave the
/// lifetime contracts inconsistent.
pub fn intern(name: &str) -> &'static str {
    static POOL: OnceLock<Mutex<HashSet<&'static str>>> = OnceLock::new();
    let pool = POOL.get_or_init(|| Mutex::new(HashSet::new()));
    let mut guard = pool.lock().expect("intern pool");
    if let Some(existing) = guard.get(name) {
        return existing;
    }
    let leaked: &'static str = Box::leak(name.to_string().into_boxed_str());
    guard.insert(leaked);
    leaked
}

fn hex_encode(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn hex_decode(hex: &str) -> Result<[u8; 32], String> {
    if hex.len() != 64 {
        return Err(format!("digest is {} hex digits, not 64", hex.len()));
    }
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16)
            .map_err(|_| "digest is not lowercase hex".to_string())?;
    }
    Ok(out)
}

/// Wrap a value term shallowly — the children already share through Rc.

// ---------------------------------------------------------------------------
// Generation side.
// ---------------------------------------------------------------------------

/// Generation side: bundle evidence into a certificate bound to the exact
/// artifact and contract it was produced for.  This is the shape `verify`
/// emits; it performs no checking itself.  The bytes are the canonical
/// deterministic-CBOR document of `docs/cbor-format.md`.
pub fn produce_certificate(
    arena: &crate::arena::Arena,
    entry: &str,
    artifact: &[u8],
    contract: &[u8],
    audit_input: &EntryAudit,
) -> Result<Vec<u8>, String> {
    produce_certificate_with_composition(arena, entry, artifact, contract, audit_input, None)
}

/// Produce a certificate, optionally with the composition bundle for
/// entries whose bodies call others in the same text.
pub fn produce_certificate_with_composition(
    arena: &crate::arena::Arena,
    entry: &str,
    artifact: &[u8],
    contract: &[u8],
    audit_input: &EntryAudit,
    composition: Option<CompositionDoc>,
) -> Result<Vec<u8>, String> {
    let doc = CertificateDoc {
        artifact_sha256: hex_decode(&digest(artifact))?,
        contract_sha256: hex_decode(&digest(contract))?,
        model_sha256: hex_decode(&digest(MODEL_ID.as_bytes()))?,
        entry: entry.to_string(),
        evidence: audit_input.evidence.clone(),
        additional_evidence: audit_input.additional_evidence.clone(),
        composition,
    };
    certcbor::encode_certificate(arena, &doc)
}

/// Serialize an audit contract — generation side.  The contract is the
/// authoritative goal statement; the checker will parse it back and
/// construct every obligation from it.
pub fn produce_contract(
    arena: &crate::arena::Arena,
    entry: &str,
    audit_input: &EntryAudit,
    memory_prefixes: &[MemoryFact],
) -> Result<Vec<u8>, String> {
    let doc = ContractDoc {
        entry: entry.to_string(),
        abi: audit_input
            .bindings
            .iter()
            .map(|(reg, value)| (*reg, *value))
            .collect(),
        length_domain: audit_input
            .length_domain
            .as_ref()
            .map(|domain| certcbor::LengthDomainDoc {
                min_len: domain.min_len,
                max_len: domain.max_len,
                len_step: domain.len_step,
                length: domain.length,
            }),
        regions: audit_input
            .regions
            .iter()
            .map(|region| RegionDoc {
                memory: region.memory.to_string(),
                base: region.base,
                length: region.length,
                readable: region.permissions.readable,
                writable: region.permissions.writable,
                initialized: region.initialized,
            })
            .collect(),
        output_base: audit_input.output_base,
        output_bytes: audit_input.postcondition.as_ref().map(|bytes| {
            bytes
                .iter()
                .map(|(offset, value)| (*offset, *value))
                .collect()
        }),
        output_prefixes: memory_prefixes
            .iter()
            .map(|fact| MemoryFactDoc {
                dst: fact.dst,
                src: fact.src,
                len: fact.len,
            })
            .collect(),
        output_maps: audit_input
            .map_postcondition
            .iter()
            .map(|fact| MapFactDoc {
                dst: fact.dst,
                len: fact.len,
                var: fact.var.to_string(),
                expr: fact.expr,
            })
            .collect(),
        register_results: audit_input
            .register_postcondition
            .iter()
            .map(|(reg, value)| (*reg, *value))
            .collect(),
    };
    certcbor::encode_contract(arena, &doc)
}

// ---------------------------------------------------------------------------
// Audit side.
// ---------------------------------------------------------------------------

fn invalid(detail: impl Into<String>) -> AuditReport {
    AuditReport {
        verdict: Verdict::InvalidCertificate,
        detail: detail.into(),
    }
}

pub fn audit_certificate(
    artifact: &[u8],
    contract: &[u8],
    certificate_bytes: &[u8],
) -> AuditReport {
    // The audit session owns its arena: every term the certificate, the
    // contract and the proof search construct lives exactly as long as
    // the verification it serves, and two audits - in either direction of
    // parallelism or sequence - share nothing.  When the call returns
    // the arena is dropped and the session's memory is reclaimed.
    let arena = crate::arena::Arena::new();
    audit_certificate_at(&arena, artifact, contract, certificate_bytes, 0)
}

/// Deepest callee chain the checker follows — the cap bounds the audit's
/// work regardless of how certificates reference each other, including
/// cyclic references, which therefore can never verify.
const MAX_CHAIN_DEPTH: usize = 8;

/// Convert a mechanically-decoded contract into the semantic shapes the
/// audit reasons about — the validation that is about meaning rather
/// than encoding, preserved exactly from the JSON epoch.
fn contract_semantics(
    arena: &crate::arena::Arena,
    goal: &ContractDoc,
) -> Result<
    (
        Option<LengthDomain>,
        Vec<(u8, crate::arena::TermId)>,
        Vec<Region>,
        Option<Vec<(u64, crate::arena::TermId)>>,
        Vec<MemoryFact>,
        Vec<MapFact>,
        Vec<(u8, crate::arena::TermId)>,
        crate::arena::TermId,
    ),
    String,
> {
    let length_domain = match &goal.length_domain {
        Some(domain) => {
            if domain.max_len < domain.min_len || domain.len_step == 0 {
                return Err("contract length domain is empty".into());
            }
            if arena.sort(domain.length) != Sort::Nat {
                return Err("contract length domain length is not natural".into());
            }
            Some(LengthDomain {
                min_len: domain.min_len,
                max_len: domain.max_len,
                len_step: domain.len_step,
                length: domain.length,
            })
        }
        None => None,
    };
    let require_reg = |reg: u8, what: &str| -> Result<(), String> {
        if reg >= 16 {
            return Err(format!("{what} uses invalid architectural register {reg}"));
        }
        Ok(())
    };
    let require_sort = |term: crate::arena::TermId, sort: Sort, what: &str| -> Result<(), String> {
        if arena.sort(term) != sort {
            return Err(format!("{what} has the wrong logical sort"));
        }
        Ok(())
    };
    let mut bindings = Vec::new();
    let mut bound_registers = std::collections::HashSet::new();
    for (reg, value) in &goal.abi {
        require_reg(*reg, "contract ABI binding")?;
        require_sort(*value, Sort::Nat, "contract ABI binding")?;
        if !bound_registers.insert(*reg) {
            return Err(format!(
                "contract ABI binding register {reg} is bound more than once"
            ));
        }
        bindings.push((*reg, *value));
    }
    require_sort(goal.output_base, Sort::Nat, "contract output base")?;
    let mut regions = Vec::new();
    for region in &goal.regions {
        regions.push(Region::new(
            arena,
            intern(&region.memory),
            region.base,
            region.length,
            Permissions {
                readable: region.readable,
                writable: region.writable,
            },
            region.initialized,
        )?);
    }
    if let Some(bytes) = &goal.output_bytes {
        for (_, value) in bytes {
            require_sort(*value, Sort::Bv8, "contract output byte")?;
        }
    }
    let postcondition = goal.output_bytes.as_ref().map(|bytes| {
        bytes
            .iter()
            .map(|(offset, value)| (*offset, *value))
            .collect()
    });
    let mut memory_postcondition = Vec::new();
    for fact in &goal.output_prefixes {
        for (term, what) in [
            (fact.dst, "output copy destination"),
            (fact.src, "output copy source"),
            (fact.len, "output copy length"),
        ] {
            require_sort(term, Sort::Nat, what)?;
        }
        memory_postcondition.push(MemoryFact {
            dst: fact.dst,
            src: fact.src,
            len: fact.len,
        });
    }
    let mut map_postcondition = Vec::new();
    for fact in &goal.output_maps {
        require_sort(fact.dst, Sort::Nat, "output map destination")?;
        require_sort(fact.len, Sort::Nat, "output map length")?;
        require_sort(fact.expr, Sort::Bv8, "output map content")?;
        map_postcondition.push(MapFact {
            dst: fact.dst,
            len: fact.len,
            var: intern(&fact.var),
            expr: fact.expr,
        });
    }
    let mut register_postcondition = Vec::new();
    for (reg, value) in &goal.register_results {
        require_reg(*reg, "contract register result")?;
        require_sort(*value, Sort::Bv32, "contract register result")?;
        register_postcondition.push((*reg, *value));
    }
    Ok((
        length_domain,
        bindings,
        regions,
        postcondition,
        memory_postcondition,
        map_postcondition,
        register_postcondition,
        goal.output_base,
    ))
}

fn audit_certificate_at(
    arena: &crate::arena::Arena,
    artifact: &[u8],
    contract: &[u8],
    certificate_bytes: &[u8],
    depth: usize,
) -> AuditReport {
    if depth >= MAX_CHAIN_DEPTH {
        return invalid("certificate chain exceeds the depth bound");
    }
    let certificate: CertificateDoc = match certcbor::decode_certificate(arena, certificate_bytes) {
        Ok(certificate) => certificate,
        Err(e) => return invalid(format!("certificate does not parse: {e}")),
    };
    if hex_encode(&certificate.artifact_sha256) != digest(artifact) {
        return invalid("stale certificate: artifact digest does not match the presented bytes");
    }
    if hex_encode(&certificate.contract_sha256) != digest(contract) {
        return invalid("stale certificate: contract digest does not match the presented contract");
    }
    if hex_encode(&certificate.model_sha256) != digest(MODEL_ID.as_bytes()) {
        return invalid("stale certificate: produced for a different instruction-model version");
    }
    // The verification goal comes from the CONTRACT — parsed and
    // converted here, never from the certificate.  A malformed contract
    // is not a failed proof: the audit simply cannot run.
    let goal: ContractDoc = match certcbor::decode_contract(arena, contract) {
        Ok(goal) => goal,
        Err(e) => return invalid(format!("contract does not parse as an audit contract: {e}")),
    };
    if goal.entry != certificate.entry {
        return invalid(format!(
            "certificate is for '{}' but the contract describes '{}'",
            certificate.entry, goal.entry
        ));
    }
    let (
        length_domain,
        bindings,
        regions,
        postcondition,
        memory_postcondition,
        map_postcondition,
        register_postcondition,
        output_base,
    ) = match contract_semantics(arena, &goal) {
        Ok(converted) => converted,
        Err(reason) => return invalid(format!("contract malformed: {reason}")),
    };
    // The certificate contributes the evidence and nothing else — the
    // decode already validated canonicality and sortedness.
    let evidence = certificate.evidence.clone();
    let additional_evidence = certificate.additional_evidence.clone();
    // Compositional chain: every callee effect is ESTABLISHED, never
    // claimed — recursively audit the nested certificate against the
    // exact bytes the callee occupies in this same text, then derive the
    // effect shape from the callee's verified contract.  Anything the
    // generation side asserts about the callee beyond that is invisible
    // to the checker by construction.
    let mut text = None;
    let mut entry_span = None;
    let mut callee_spans = Vec::new();
    let mut callee_effects = Vec::new();
    if let Some(composition) = &certificate.composition {
        if composition.entry_span.0 >= composition.entry_span.1
            || composition.entry_span.1 > artifact.len()
        {
            return invalid("composition entry span is outside the presented text");
        }
        for callee in &composition.callees {
            let (start, end) = callee.span;
            if start >= end || end > artifact.len() {
                return invalid(format!(
                    "callee '{}' span is outside the presented text",
                    callee.entry
                ));
            }
            let callee_bytes = &artifact[start..end];
            let nested = audit_certificate_at(
                arena,
                callee_bytes,
                &callee.contract,
                &callee.certificate,
                depth + 1,
            );
            if nested.verdict != Verdict::Verified {
                return invalid(format!(
                    "callee '{}' does not verify in the chain: {}",
                    callee.entry, nested.detail
                ));
            }
            let callee_goal: ContractDoc = match certcbor::decode_contract(arena, &callee.contract)
            {
                Ok(goal) => goal,
                Err(e) => return invalid(format!("callee contract does not parse: {e}")),
            };
            let effect = match derive_callee_effect(arena, &callee_goal) {
                Ok(effect) => effect,
                Err(reason) => {
                    return invalid(format!(
                        "callee '{}' effect cannot be derived compositionally: {reason}",
                        callee.entry
                    ));
                }
            };
            callee_spans.push((start, end));
            callee_effects.push(effect);
        }
        text = Some(artifact.to_vec());
        entry_span = Some(composition.entry_span);
    }
    let body = match entry_span {
        Some((start, end)) => artifact[start..end].to_vec(),
        None => artifact.to_vec(),
    };
    crate::stage3::audit(
        arena,
        &EntryAudit {
            bytes: body,
            evidence,
            additional_evidence,
            length_domain,
            bindings,
            regions,
            postcondition,
            output_base,
            text,
            entry_span,
            callee_spans,
            callee_effects,
            memory_postcondition,
            map_postcondition,
            register_postcondition,
        },
    )
}

/// Derive the compositional effect of a callee from its verified audit
/// contract — the register-pair extents it reads and writes, and the
/// copy effect its output prefixes induce.  Every term must be a bare
/// parameter the ABI binds to a register: anything richer is outside
/// what the compositional checker can instantiate, hence unsupported
/// rather than approximated.
pub fn derive_callee_effect(
    arena: &crate::arena::Arena,
    goal: &ContractDoc,
) -> Result<crate::stage3::CalleeEffect, String> {
    let reg_of = |term: crate::arena::TermId| -> Result<u8, String> {
        // Hash-consing makes id equality exactly structural equality.
        goal.abi
            .iter()
            .find_map(|(reg, bound)| (*bound == term).then_some(*reg))
            .ok_or_else(|| {
                format!(
                    "term {} is not a bare ABI parameter",
                    crate::arena_logic::display_render(arena, term)
                )
            })
    };
    let mut reads = Vec::new();
    let mut writes = Vec::new();
    for region in &goal.regions {
        let pair = (reg_of(region.base)?, reg_of(region.length)?);
        if region.readable {
            reads.push(pair);
        }
        if region.writable {
            writes.push(pair);
        }
    }
    let copy_effect = match goal.output_prefixes.as_slice() {
        [] => None,
        [fact] => Some((reg_of(fact.dst)?, reg_of(fact.src)?, reg_of(fact.len)?)),
        _ => {
            return Err(
                "multiple output prefixes are outside the compositional effect language"
                    .to_string(),
            );
        }
    };
    // Parameter bindings are contract-wide, not result-specific: every
    // contract condition phrased in the callee's logical variables —
    // the length domain, the register postcondition, the memory effect
    // extents — instantiates them with the caller's actuals through this
    // one mapping.  Building it only for register-result callees left
    // memory-output-only contracts unable to instantiate their length
    // domain at the call site.  The bindings must be bare variables so
    // the substitution has something to key on; a binding that is a
    // computed term is a precondition about the entry state, which is
    // outside this compositional slice.
    let mut param_vars = Vec::new();
    let mut seen_param_vars = std::collections::HashSet::new();
    for (bind_reg, bound) in &goal.abi {
        match arena.node(*bound) {
            crate::arena::Node::Var(symbol, crate::logic::Sort::Nat) => {
                if !seen_param_vars.insert(symbol) {
                    return Err(
                        "a compositional contract variable is bound to more than one register"
                            .to_string(),
                    );
                }
                param_vars.push((*bind_reg, intern(&arena.symbol_text(symbol))))
            }
            _ => {
                return Err(format!(
                    "ABI binding {} is not a bare variable - contract instantiation cannot map actuals",
                    crate::arena_logic::display_render(arena, *bound)
                ));
            }
        }
    }
    // Integer-result template: the register postcondition travels in the
    // callee's contract variables.
    let result = match goal.register_results.as_slice() {
        [] => None,
        [(reg, wire)] => Some((*reg, *wire)),
        _ => {
            return Err(
                "multiple register results are outside the compositional effect language"
                    .to_string(),
            );
        }
    };
    // The length domain is a precondition of the callee's own proof: it
    // must travel with the summary so the caller can discharge it at the
    // call site.  Silently dropping it would let a caller use a
    // conditional proof unconditionally — a soundness hole, not a feature.
    let length_domain = goal
        .length_domain
        .as_ref()
        .map(|domain| crate::stage3::LengthDomain {
            min_len: domain.min_len,
            max_len: domain.max_len,
            len_step: domain.len_step,
            length: domain.length,
        });
    Ok(crate::stage3::CalleeEffect {
        reads,
        writes,
        copy_effect,
        result,
        param_vars,
        length_domain,
    })
}

// ---------------------------------------------------------------------------
// Tests — the audit-level semantics.  Wire-shape and canonicality tests
// live in certcbor.rs with the codec.
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    /// Contract payloads are authoritative goals, so their semantic sorts
    /// and register indexes are validation rather than assumptions.  A
    /// malformed payload must be an ordinary contract error, never a
    /// constructor panic deeper in the audit.
    #[test]
    fn malformed_contract_payloads_are_rejected_before_semantics() {
        let arena = crate::arena::Arena::new();
        let n = arena.var("n", crate::logic::Sort::Nat);
        let zero32 = arena.bv_lit(crate::logic::Sort::Bv32, 0);
        let byte = arena.bv_lit(crate::logic::Sort::Bv8, 0);
        let base = || certcbor::ContractDoc {
            entry: "entry".to_string(),
            abi: Vec::new(),
            length_domain: None,
            regions: Vec::new(),
            output_base: n,
            output_bytes: None,
            output_prefixes: Vec::new(),
            output_maps: Vec::new(),
            register_results: Vec::new(),
        };
        for (name, doc) in [
            ("abi register", {
                let mut doc = base();
                doc.abi = vec![(16, n)];
                doc
            }),
            ("abi sort", {
                let mut doc = base();
                doc.abi = vec![(0, zero32)];
                doc
            }),
            ("duplicate abi register", {
                let mut doc = base();
                doc.abi = vec![(0, n), (0, n)];
                doc
            }),
            ("result register", {
                let mut doc = base();
                doc.register_results = vec![(16, zero32)];
                doc
            }),
            ("result sort", {
                let mut doc = base();
                doc.register_results = vec![(0, n)];
                doc
            }),
            ("map content sort", {
                let mut doc = base();
                doc.output_maps = vec![certcbor::MapFactDoc {
                    dst: n,
                    len: n,
                    var: "i".to_string(),
                    expr: zero32,
                }];
                doc
            }),
            ("output byte sort", {
                let mut doc = base();
                doc.output_bytes = Some(vec![(0, n)]);
                doc
            }),
        ] {
            assert!(
                contract_semantics(&arena, &doc).is_err(),
                "{name}: malformed contract payload must be rejected"
            );
        }
        let mut valid = base();
        valid.register_results = vec![(0, zero32)];
        valid.output_bytes = Some(vec![(0, byte)]);
        assert!(
            contract_semantics(&arena, &valid).is_ok(),
            "the well-sorted boundary shape must remain accepted"
        );
    }

    /// A logical contract variable cannot be the simultaneous actual of
    /// two different registers in the compositional effect language:
    /// instantiation would need equality of the caller's actuals, a
    /// precondition the effect format cannot express.
    #[test]
    fn duplicate_compositional_contract_variables_are_rejected() {
        let arena = crate::arena::Arena::new();
        let x = arena.var("x", crate::logic::Sort::Nat);
        let doc = certcbor::ContractDoc {
            entry: "entry".to_string(),
            abi: vec![(6, x), (7, x)],
            length_domain: None,
            regions: Vec::new(),
            output_base: x,
            output_bytes: None,
            output_prefixes: Vec::new(),
            output_maps: Vec::new(),
            register_results: Vec::new(),
        };
        let err = derive_callee_effect(&arena, &doc)
            .expect_err("a repeated logical parameter is outside compositional instantiation");
        assert!(err.contains("more than one register"), "{err}");
    }

    fn byte_sum_certificate() -> (Vec<u8>, Vec<u8>, Vec<u8>) {
        let (evidence, bindings, regions, postcondition, dst) =
            crate::stage3::byte_sum_evidence(&crate::arena::garena());
        let artifact = vec![
            0x31,
            0xc0,
            0x48,
            0x85,
            0xd2,
            0x74,
            15,
            0x44,
            0x0f,
            0xb6,
            0x06,
            0x44,
            0x01,
            0xc0,
            0x48,
            0xff,
            0xc6,
            0x48,
            0xff,
            0xca,
            0x75,
            (-15i8) as u8,
            0x88,
            0x07,
            0xc1,
            0xe8,
            0x08,
            0x88,
            0x47,
            0x01,
            0xc1,
            0xe8,
            0x08,
            0x88,
            0x47,
            0x02,
            0xc1,
            0xe8,
            0x08,
            0x88,
            0x47,
            0x03,
            0xc3,
        ];
        let audit_input = EntryAudit {
            bytes: artifact.clone(),
            evidence,
            additional_evidence: Vec::new(),
            length_domain: None,
            bindings,
            regions,
            postcondition: Some(postcondition),
            output_base: dst,
            text: None,
            entry_span: None,
            callee_spans: Vec::new(),
            callee_effects: Vec::new(),
            memory_postcondition: Vec::new(),
            map_postcondition: Vec::new(),
            register_postcondition: Vec::new(),
        };
        let contract = produce_contract(&crate::arena::garena(), "byte_sum", &audit_input, &[])
            .expect("contract serializes");
        let certificate = produce_certificate(
            &crate::arena::garena(),
            "byte_sum",
            &artifact,
            &contract,
            &audit_input,
        )
        .expect("certificate serializes");
        (artifact, contract, certificate)
    }

    /// Hand-assembled copy2 layout matching the stage3 compositional
    /// tests: straight-line caller invoking a copy callee twice.
    fn copy2_text() -> (Vec<u8>, (usize, usize), (usize, usize)) {
        let callee: &[u8] = &[
            0x48,
            0x85,
            0xd2,
            0x74,
            16,
            0x0f,
            0xb6,
            0x06,
            0x88,
            0x07,
            0x48,
            0xff,
            0xc6,
            0x48,
            0xff,
            0xc7,
            0x48,
            0xff,
            0xca,
            0x75,
            (-16i8) as u8,
            0xc3,
        ];
        let mut caller: Vec<u8> = vec![0x49, 0x89, 0xf8, 0x49, 0x89, 0xf1, 0x49, 0x89, 0xd2];
        let call1_at = caller.len();
        caller.extend([0xe8, 0, 0, 0, 0]);
        caller.extend([
            0x4c, 0x89, 0xc7, 0x4c, 0x01, 0xd7, 0x4c, 0x89, 0xce, 0x4c, 0x01, 0xd6, 0x4c, 0x89,
            0xd2,
        ]);
        let call2_at = caller.len();
        caller.extend([0xe8, 0, 0, 0, 0]);
        caller.push(0xc3);
        let callee_at = caller.len();
        let mut text = caller.clone();
        for at in [call1_at, call2_at] {
            let disp = (callee_at as i64 - (at + 5) as i64) as i32;
            text[at + 1..at + 5].copy_from_slice(&disp.to_le_bytes());
        }
        let callee_end = text.len() + callee.len();
        text.extend_from_slice(callee);
        (text, (0, callee_at), (callee_at, callee_end))
    }

    use crate::proof::MemoryFact as TestMemoryFact;
    use crate::region::Permissions as TestPermissions;
    use crate::stage3::{copy_evidence, copy_memory_postcondition};

    /// The callee leaf certificate bundle: copy-shaped contract and
    /// certificate over exactly the callee bytes of the copy2 layout.
    fn copy_callee_bundle() -> (Vec<u8>, Vec<u8>) {
        let (text, _caller, callee_span) = copy2_text();
        let body = text[callee_span.0..callee_span.1].to_vec();
        let (evidence, bindings, regions) = copy_evidence(&crate::arena::garena());
        let audit_input = EntryAudit {
            bytes: body.clone(),
            evidence,
            additional_evidence: Vec::new(),
            length_domain: None,
            bindings,
            regions,
            postcondition: None,
            output_base: crate::arena::gvar("dst", Sort::Nat),
            text: None,
            entry_span: None,
            callee_spans: Vec::new(),
            callee_effects: Vec::new(),
            memory_postcondition: copy_memory_postcondition(&crate::arena::garena()),
            map_postcondition: Vec::new(),
            register_postcondition: Vec::new(),
        };
        let contract = produce_contract(
            &crate::arena::garena(),
            "copy_disjoint",
            &audit_input,
            &copy_memory_postcondition(&crate::arena::garena()),
        )
        .expect("callee contract");
        let certificate = produce_certificate(
            &crate::arena::garena(),
            "copy_disjoint",
            &body,
            &contract,
            &audit_input,
        )
        .expect("callee certificate");
        (contract, certificate)
    }

    /// The compositional caller bundle: whole text, caller contract over
    /// the 2n shape, certificate chaining the callee bundle.
    fn copy2_chain() -> (Vec<u8>, Vec<u8>, Vec<u8>) {
        let (text, caller_span, callee_span) = copy2_text();
        let n = crate::arena::gvar("n", Sort::Nat);
        let dst = crate::arena::gvar("dst", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let two_n = crate::arena::gnat_add(n.clone(), n.clone());
        let regions = vec![
            crate::region::Region::new_global(
                "mem0",
                src.clone(),
                two_n.clone(),
                TestPermissions::READ,
                true,
            )
            .expect("input region"),
            crate::region::Region::new_global(
                "mem0",
                dst.clone(),
                two_n.clone(),
                TestPermissions::WRITE,
                false,
            )
            .expect("output region"),
        ];
        let memory_postcondition = vec![
            TestMemoryFact {
                dst: dst.clone(),
                src: src.clone(),
                len: n.clone(),
            },
            TestMemoryFact {
                dst: crate::arena::gnat_add(dst.clone(), n.clone()),
                src: crate::arena::gnat_add(src.clone(), n.clone()),
                len: n.clone(),
            },
        ];
        let audit_input = EntryAudit {
            bytes: text[caller_span.0..caller_span.1].to_vec(),
            evidence: copy_evidence(&crate::arena::garena()).0,
            additional_evidence: Vec::new(),
            length_domain: None,
            bindings: vec![(7, dst.clone()), (6, src.clone()), (2, n.clone())],
            regions,
            postcondition: None,
            output_base: dst.clone(),
            text: Some(text.clone()),
            entry_span: Some(caller_span),
            callee_spans: vec![callee_span],
            callee_effects: Vec::new(),
            memory_postcondition: memory_postcondition.clone(),
            map_postcondition: Vec::new(),
            register_postcondition: Vec::new(),
        };
        let contract = produce_contract(
            &crate::arena::garena(),
            "copy2_chunked",
            &audit_input,
            &memory_postcondition,
        )
        .expect("caller contract");
        let (callee_contract, callee_certificate) = copy_callee_bundle();
        let certificate = produce_certificate_with_composition(
            &crate::arena::garena(),
            "copy2_chunked",
            &text,
            &contract,
            &audit_input,
            Some(CompositionDoc {
                entry_span: caller_span,
                callees: vec![crate::certcbor::CalleeDoc {
                    entry: "copy_disjoint".to_string(),
                    span: callee_span,
                    certificate: callee_certificate,
                    contract: callee_contract,
                }],
            }),
        )
        .expect("caller certificate");
        (text, contract, certificate)
    }

    #[test]
    fn compositional_chain_verifies_end_to_end() {
        let (text, contract, certificate) = copy2_chain();
        let report = audit_certificate(&text, &contract, &certificate);
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "the chained composition must verify: {}",
            report.detail
        );
    }

    #[test]
    fn mutated_callee_byte_breaks_the_chain() {
        // The attacker relinks with a mutated callee and honestly
        // rebinds the caller certificate to the mutated text — the chain
        // still rejects, because the nested callee certificate binds the
        // original callee bytes.
        let (mut text, contract, certificate) = copy2_chain();
        let callee_span = {
            let (_, _c, k) = copy2_text();
            k
        };
        text[callee_span.0] ^= 0xff;
        // regenerate the caller certificate over the mutated text, keeping
        // the original nested callee bundle
        let parsed =
            certcbor::decode_certificate(&crate::arena::garena(), &certificate).expect("parse");
        let rebound = CertificateDoc {
            artifact_sha256: hex_decode(&digest(&text)).expect("hex"),
            contract_sha256: parsed.contract_sha256,
            model_sha256: parsed.model_sha256,
            entry: parsed.entry.clone(),
            evidence: parsed.evidence.clone(),
            additional_evidence: parsed.additional_evidence.clone(),
            composition: parsed.composition.clone(),
        };
        let rebound =
            certcbor::encode_certificate(&crate::arena::garena(), &rebound).expect("encode");
        let report = audit_certificate(&text, &contract, &rebound);
        assert_eq!(
            report.verdict,
            Verdict::InvalidCertificate,
            "a mutated callee must invalidate the chain even when the caller honestly rebinds: {}",
            report.detail
        );
        assert!(report.detail.contains("copy_disjoint"), "{}", report.detail);
    }

    #[test]
    fn substituted_callee_contract_cannot_verify_the_caller() {
        // The callee bytes are unchanged and the nested certificate
        // honestly verifies them — but against a contract whose output
        // prefixes are absent.  The derived effect then carries no copy
        // fact, and the caller's range-equality goals are unprovable.
        // Verified callees are substitutable only up to their contract.
        let (text, contract, certificate) = copy2_chain();
        let mut parsed =
            certcbor::decode_certificate(&crate::arena::garena(), &certificate).expect("parse");
        let composition = parsed.composition.as_mut().expect("composition");
        // rebuild the callee contract without the copy output prefix and
        // reissue a certificate binding it — an honest certificate for a
        // weaker contract
        let (text2, _caller, callee_span) = copy2_text();
        let body = text2[callee_span.0..callee_span.1].to_vec();
        let (evidence, bindings, regions) = copy_evidence(&crate::arena::garena());
        let weak_input = EntryAudit {
            bytes: body.clone(),
            evidence,
            additional_evidence: Vec::new(),
            length_domain: None,
            bindings,
            regions,
            postcondition: None,
            output_base: crate::arena::gvar("dst", Sort::Nat),
            text: None,
            entry_span: None,
            callee_spans: Vec::new(),
            callee_effects: Vec::new(),
            memory_postcondition: Vec::new(),
            map_postcondition: Vec::new(),
            register_postcondition: Vec::new(),
        };
        let weak_contract =
            produce_contract(&crate::arena::garena(), "copy_disjoint", &weak_input, &[])
                .expect("weak contract");
        let weak_certificate = produce_certificate(
            &crate::arena::garena(),
            "copy_disjoint",
            &body,
            &weak_contract,
            &weak_input,
        )
        .expect("weak certificate");
        composition.callees[0].contract = weak_contract;
        composition.callees[0].certificate = weak_certificate;
        let reissued =
            certcbor::encode_certificate(&crate::arena::garena(), &parsed).expect("encode");
        let report = audit_certificate(&text, &contract, &reissued);
        assert_ne!(
            report.verdict,
            Verdict::Verified,
            "a callee verified against a weaker contract must not verify the caller: {}",
            report.detail
        );
        // note: the weak callee certificate itself fails verification,
        // because the copy contract's memory evidence no longer matches
        // its contract goals — either way the chain cannot accept it.
    }

    #[test]
    fn self_similar_chain_bottoms_out_at_the_depth_cap() {
        // The copy body contains no calls, but nothing structurally
        // stops a certificate from nesting itself: the artifact bytes are
        // the same at every level, so digests match all the way down.
        // The depth cap is what makes the recursion total.
        let (callee_contract, callee_certificate) = copy_callee_bundle();
        let body_len = {
            let (_, _c, span) = copy2_text();
            span.1 - span.0
        };
        let (text, _caller, callee_span) = copy2_text();
        let body = text[callee_span.0..callee_span.1].to_vec();
        assert_eq!(body.len(), body_len);
        let mut nested = callee_certificate.clone();
        for _ in 0..16 {
            let parsed = certcbor::decode_certificate(&crate::arena::garena(), &callee_certificate)
                .expect("parse");
            let wrapped = CertificateDoc {
                artifact_sha256: parsed.artifact_sha256,
                contract_sha256: parsed.contract_sha256,
                model_sha256: parsed.model_sha256,
                entry: parsed.entry.clone(),
                evidence: parsed.evidence.clone(),
                additional_evidence: parsed.additional_evidence.clone(),
                composition: Some(CompositionDoc {
                    entry_span: (0, body.len()),
                    callees: vec![crate::certcbor::CalleeDoc {
                        entry: "copy_disjoint".to_string(),
                        span: (0, body.len()),
                        certificate: nested.clone(),
                        contract: callee_contract.clone(),
                    }],
                }),
            };
            nested =
                certcbor::encode_certificate(&crate::arena::garena(), &wrapped).expect("encode");
        }
        let report = audit_certificate(&body, &callee_contract, &nested);
        assert_eq!(
            report.verdict,
            Verdict::InvalidCertificate,
            "unbounded self-nesting must bottom out as invalid: {}",
            report.detail
        );
    }

    #[test]
    fn certificate_roundtrip_verifies() {
        let (artifact, contract, certificate) = byte_sum_certificate();
        let report = audit_certificate(&artifact, &contract, &certificate);
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "a bound certificate must verify: {}",
            report.detail
        );
    }

    #[test]
    fn stale_artifact_is_invalid_certificate() {
        let (mut artifact, contract, certificate) = byte_sum_certificate();
        // One byte of the artifact differs — the certificate is for the
        // original bytes and must be rejected before any evidence checking.
        let last = artifact.len() - 1;
        artifact[last] ^= 0xff;
        let report = audit_certificate(&artifact, &contract, &certificate);
        assert_eq!(
            report.verdict,
            Verdict::InvalidCertificate,
            "stale artifact must be invalid, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn stale_contract_is_invalid_certificate() {
        let (artifact, mut contract, certificate) = byte_sum_certificate();
        contract.extend_from_slice(b" weakened");
        let report = audit_certificate(&artifact, &contract, &certificate);
        assert_eq!(report.verdict, Verdict::InvalidCertificate);
    }

    #[test]
    fn stale_model_is_invalid_certificate() {
        let (artifact, contract, certificate) = byte_sum_certificate();
        // Forge a certificate whose model binding names a different model.
        let mut parsed =
            certcbor::decode_certificate(&crate::arena::garena(), &certificate).expect("parses");
        parsed.model_sha256 = hex_decode(&digest(b"a-different-model-version")).expect("hex");
        let forged =
            certcbor::encode_certificate(&crate::arena::garena(), &parsed).expect("encode");
        let report = audit_certificate(&artifact, &contract, &forged);
        assert_eq!(report.verdict, Verdict::InvalidCertificate);
    }

    #[test]
    fn corrupt_certificate_is_invalid() {
        let (artifact, contract, _) = byte_sum_certificate();
        let report = audit_certificate(&artifact, &contract, b"{ not json");
        assert_eq!(report.verdict, Verdict::InvalidCertificate);
    }

    /// R13: the audit is a function of the input bytes, not of the
    /// session it runs in.  Sequential independent sessions must agree,
    /// and parallel sessions on independent threads must agree - any
    /// leakage of thread-global or cross-session state into the audit
    /// path would show up here as a divergent verdict.
    #[test]
    fn independent_sessions_agree_on_verdicts() {
        let (artifact, contract, certificate) = byte_sum_certificate();
        let first = audit_certificate(&artifact, &contract, &certificate);
        let second = audit_certificate(&artifact, &contract, &certificate);
        assert_eq!(first.verdict, Verdict::Verified);
        assert_eq!(
            first.verdict, second.verdict,
            "sequential independent sessions diverged"
        );
        let mut handles = Vec::new();
        for _ in 0..4 {
            let artifact = artifact.clone();
            let contract = contract.clone();
            let certificate = certificate.clone();
            handles.push(std::thread::spawn(move || {
                audit_certificate(&artifact, &contract, &certificate).verdict
            }));
        }
        for handle in handles {
            assert_eq!(
                handle.join().expect("audit thread"),
                Verdict::Verified,
                "parallel independent sessions diverged"
            );
        }
    }

    /// R13: verification outcomes must not depend on the order terms
    /// were interned in.  Producing the same logical evidence into two
    /// independent arenas - one of them pre-loaded with noise terms
    /// that shift every subsequent id - yields certificates that are
    /// different byte strings over different tables, and both must
    /// still verify.  If normalization or proof search depended on the
    /// accidental id order, the shifted production would diverge.
    #[test]
    fn construction_order_shift_does_not_change_verdicts() {
        fn produce_in(arena: &crate::arena::Arena) -> (Vec<u8>, Vec<u8>, Vec<u8>) {
            let (evidence, bindings, regions, postcondition, dst) =
                crate::stage3::byte_sum_evidence(arena);
            let (artifact, _, _) = byte_sum_certificate();
            let audit_input = EntryAudit {
                bytes: artifact.clone(),
                evidence,
                additional_evidence: Vec::new(),
                length_domain: None,
                bindings,
                regions,
                postcondition: Some(postcondition),
                output_base: dst,
                text: None,
                entry_span: None,
                callee_spans: Vec::new(),
                callee_effects: Vec::new(),
                memory_postcondition: Vec::new(),
                map_postcondition: Vec::new(),
                register_postcondition: Vec::new(),
            };
            let contract = produce_contract(arena, "byte_sum", &audit_input, &[])
                .expect("contract serializes");
            let certificate =
                produce_certificate(arena, "byte_sum", &artifact, &contract, &audit_input)
                    .expect("certificate serializes");
            (artifact, contract, certificate)
        }

        let arena_plain = crate::arena::Arena::new();
        let (artifact, contract_plain, certificate_plain) = produce_in(&arena_plain);

        let arena_shifted = crate::arena::Arena::new();
        // Pre-intern noise that shares nothing with the evidence
        // vocabulary: every id the evidence production subsequently
        // mints is shifted, so iteration order over TermId-keyed maps
        // differs from the plain production's.
        for i in 0..37 {
            let noise = arena_shifted.var(&format!("noise{i}"), crate::logic::Sort::Nat);
            let _ = arena_shifted.nat_add(noise, arena_shifted.nat_lit(i));
        }
        let (_, contract_shifted, certificate_shifted) = produce_in(&arena_shifted);

        // The wire encoding is canonical: the assembler numbers nodes
        // by first-encounter order over the logical dag, so the arena's
        // internal id assignment cannot leak into the encoding at all.
        // The shifted production is byte-identical - the strongest
        // reproducibility statement the format can make.
        assert_eq!(
            certificate_plain, certificate_shifted,
            "the canonical encoding must hide internal id order entirely"
        );
        assert_eq!(contract_plain, contract_shifted);
        let plain = audit_certificate(&artifact, &contract_plain, &certificate_plain);
        let shifted = audit_certificate(&artifact, &contract_shifted, &certificate_shifted);
        assert_eq!(plain.verdict, Verdict::Verified);
        assert_eq!(
            shifted.verdict,
            Verdict::Verified,
            "order-shifted construction diverged: {}",
            shifted.detail
        );
    }
}
