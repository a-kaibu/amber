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
//! Wire types mirror the core logic types with owned strings; conversion
//! interns names so the core `&'static str` representation is unchanged.

use std::rc::Rc;
use crate::common::digest;
use crate::logic::{NatCmp, Sort, Term};
use crate::proof::{BvFact, LoopEvidence, MemoryFact, NatFact};
use crate::region::{Permissions, Region};
use crate::stage3::{AuditReport, EntryAudit, LengthDomain};
use crate::proof::Verdict;
use serde::{Deserialize, Serialize};
use std::collections::HashSet;
use std::sync::{Mutex, OnceLock};

/// The certificate format version.  Any change to the wire layout or to the
/// meaning of the fields bumps this; mismatches are invalid certificates.
pub const FORMAT_VERSION: u32 = 4;

/// Identity of the instruction-model the evidence was produced against.
/// The decoder, the symbolic semantics, and the proof rules together form
/// the model; any semantic change must change this string, which stale
/// certificates are then rejected by.
pub const MODEL_ID: &str = "amber-x86-64-restricted-v2";

/// Intern a string as `&'static str`, deduplicated through a global pool.
/// Certificates are few and small; the pool bounds memory to the distinct
/// names actually seen.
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

// ---------------------------------------------------------------------------
// Wire types: serde-mirrors of the core types with owned strings.
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum WireTerm {
    NatLit(u64),
    BvLit(Sort, u64),
    Var(String, Sort),
    NatAdd(Box<WireTerm>, Box<WireTerm>),
    NatSub(Box<WireTerm>, Box<WireTerm>),
    NatScale(u64, Box<WireTerm>),
    NatDiv(u64, Box<WireTerm>),
    Zext(Sort, Box<WireTerm>),
    Trunc(Sort, Box<WireTerm>),
    NatToBv(Sort, Box<WireTerm>),
    BvAdd(Box<WireTerm>, Box<WireTerm>),
    BvSub(Box<WireTerm>, Box<WireTerm>),
    BvXor(Box<WireTerm>, Box<WireTerm>),
    BvAnd(Box<WireTerm>, Box<WireTerm>),
    BvUlt(Box<WireTerm>, Box<WireTerm>),
    BvUle(Box<WireTerm>, Box<WireTerm>),
    BvSelect(Box<WireTerm>, Box<WireTerm>, Box<WireTerm>),
    BvToNat(Box<WireTerm>),
    BvShr(Box<WireTerm>, u32),
    Load8(String, Box<WireTerm>),
    Fold {
        recurrence: String,
        memory: String,
        low: Box<WireTerm>,
        high: Box<WireTerm>,
        init: Box<WireTerm>,
        step_var: String,
        acc_var: String,
        step: Box<WireTerm>,
    },
}

pub fn term_to_wire(term: &Term) -> WireTerm {
    match term {
        Term::NatLit(v) => WireTerm::NatLit(*v),
        Term::BvLit(sort, v) => WireTerm::BvLit(*sort, *v),
        Term::Var(name, sort) => WireTerm::Var(name.to_string(), *sort),
        Term::NatAdd(a, b) => WireTerm::NatAdd(wire_box(a), wire_box(b)),
        Term::NatSub(a, b) => WireTerm::NatSub(wire_box(a), wire_box(b)),
        Term::NatScale(k, t) => WireTerm::NatScale(*k, wire_box(t)),
        Term::NatDiv(k, t) => WireTerm::NatDiv(*k, wire_box(t)),
        Term::Zext(sort, t) => WireTerm::Zext(*sort, wire_box(t)),
        Term::Trunc(sort, t) => WireTerm::Trunc(*sort, wire_box(t)),
        Term::NatToBv(sort, t) => WireTerm::NatToBv(*sort, wire_box(t)),
        Term::BvAdd(a, b) => WireTerm::BvAdd(wire_box(a), wire_box(b)),
        Term::BvSub(a, b) => WireTerm::BvSub(wire_box(a), wire_box(b)),
        Term::BvXor(a, b) => WireTerm::BvXor(wire_box(a), wire_box(b)),
        Term::BvAnd(a, b) => WireTerm::BvAnd(wire_box(a), wire_box(b)),
        Term::BvUlt(a, b) => WireTerm::BvUlt(wire_box(a), wire_box(b)),
        Term::BvUle(a, b) => WireTerm::BvUle(wire_box(a), wire_box(b)),
        Term::BvSelect(c, t, e) => WireTerm::BvSelect(wire_box(c), wire_box(t), wire_box(e)),
        Term::BvToNat(t) => WireTerm::BvToNat(wire_box(t)),
        Term::BvShr(t, k) => WireTerm::BvShr(wire_box(t), *k),
        Term::Load8(memory, index) => {
            WireTerm::Load8(memory.to_string(), wire_box(index))
        }
        Term::Fold {
            recurrence,
            memory,
            low,
            high,
            init,
            step_var,
            acc_var,
            step,
        } => WireTerm::Fold {
            recurrence: recurrence.to_string(),
            memory: memory.to_string(),
            low: wire_box(low),
            high: wire_box(high),
            init: wire_box(init),
            step_var: step_var.to_string(),
            acc_var: acc_var.to_string(),
            step: wire_box(step),
        },
    }
}

fn wire_box(term: &Term) -> Box<WireTerm> {
    Box::new(term_to_wire(term))
}

pub fn term_from_wire(wire: &WireTerm) -> Result<Term, String> {
    let term = match wire {
        WireTerm::NatLit(v) => Term::NatLit(*v),
        WireTerm::BvLit(sort, v) => Term::BvLit(*sort, *v),
        WireTerm::Var(name, sort) => Term::Var(intern(name), *sort),
        WireTerm::NatAdd(a, b) => {
            Term::NatAdd(core_box(a)?, core_box(b)?)
        }
        WireTerm::NatSub(a, b) => {
            Term::NatSub(core_box(a)?, core_box(b)?)
        }
        WireTerm::NatScale(k, t) => Term::NatScale(*k, core_box(t)?),
        WireTerm::NatDiv(k, t) => Term::NatDiv(*k, core_box(t)?),
        WireTerm::Zext(sort, t) => Term::Zext(*sort, core_box(t)?),
        WireTerm::Trunc(sort, t) => Term::Trunc(*sort, core_box(t)?),
        WireTerm::NatToBv(sort, t) => Term::NatToBv(*sort, core_box(t)?),
        WireTerm::BvAdd(a, b) => Term::BvAdd(core_box(a)?, core_box(b)?),
        WireTerm::BvSub(a, b) => Term::BvSub(core_box(a)?, core_box(b)?),
        WireTerm::BvXor(a, b) => Term::BvXor(core_box(a)?, core_box(b)?),
        WireTerm::BvAnd(a, b) => Term::BvAnd(core_box(a)?, core_box(b)?),
        WireTerm::BvUlt(a, b) => Term::BvUlt(core_box(a)?, core_box(b)?),
        WireTerm::BvUle(a, b) => Term::BvUle(core_box(a)?, core_box(b)?),
        WireTerm::BvSelect(c, t, e) => Term::BvSelect(core_box(c)?, core_box(t)?, core_box(e)?),
        WireTerm::BvToNat(t) => Term::BvToNat(core_box(t)?),
        WireTerm::BvShr(t, k) => Term::BvShr(core_box(t)?, *k),
        WireTerm::Load8(memory, index) => {
            Term::Load8(intern(memory), core_box(index)?)
        }
        WireTerm::Fold {
            recurrence,
            memory,
            low,
            high,
            init,
            step_var,
            acc_var,
            step,
        } => Term::Fold {
            recurrence: intern(recurrence),
            memory: intern(memory),
            low: core_box(low)?,
            high: core_box(high)?,
            init: core_box(init)?,
            step_var: intern(step_var),
            acc_var: intern(acc_var),
            step: core_box(step)?,
        },
    };
    // Ill-sorted certificates are invalid evidence, not checker input.
    term.check()?;
    Ok(term)
}

fn core_box(wire: &WireTerm) -> Result<std::rc::Rc<Term>, String> {
    Ok(std::rc::Rc::new(term_from_wire(wire)?))
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub enum WireNatCmp {
    Le(WireTerm, WireTerm),
    Lt(WireTerm, WireTerm),
    Eq(WireTerm, WireTerm),
}

pub fn cmp_to_wire(cmp: &NatCmp) -> WireNatCmp {
    match cmp {
        NatCmp::Le(a, b) => WireNatCmp::Le(term_to_wire(a), term_to_wire(b)),
        NatCmp::Lt(a, b) => WireNatCmp::Lt(term_to_wire(a), term_to_wire(b)),
        NatCmp::Eq(a, b) => WireNatCmp::Eq(term_to_wire(a), term_to_wire(b)),
    }
}

pub fn cmp_from_wire(wire: &WireNatCmp) -> Result<NatCmp, String> {
    Ok(match wire {
        WireNatCmp::Le(a, b) => NatCmp::Le(term_from_wire(a)?, term_from_wire(b)?),
        WireNatCmp::Lt(a, b) => NatCmp::Lt(term_from_wire(a)?, term_from_wire(b)?),
        WireNatCmp::Eq(a, b) => NatCmp::Eq(term_from_wire(a)?, term_from_wire(b)?),
    })
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WireFact {
    pub reg: u8,
    pub value: WireTerm,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WireMemoryFact {
    pub dst: WireTerm,
    pub src: WireTerm,
    pub len: WireTerm,
}

/// Wire form of a pointwise map fact.  Absent from every copy-shaped
/// certificate - the field defaults empty and skips serialization when
/// empty, so existing certificates are byte-stable.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WireMapFact {
    pub dst: WireTerm,
    pub len: WireTerm,
    pub var: String,
    pub expr: WireTerm,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WireLoopEvidence {
    /// The head is resolved against the rebuilt CFG, so the certificate
    /// carries `usize::MAX` as the auto-resolve marker; a concrete index is
    /// accepted but must match the rebuilt loop head.
    pub head: usize,
    pub iter: String,
    pub bounds: Vec<WireNatCmp>,
    pub nats: Vec<WireFact>,
    pub bvs: Vec<WireFact>,
    pub memory: Vec<WireMemoryFact>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub maps: Vec<WireMapFact>,
    pub measure: WireTerm,
    pub measure_lower: WireNatCmp,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WireRegion {
    pub memory: String,
    pub base: WireTerm,
    pub length: WireTerm,
    pub readable: bool,
    pub writable: bool,
    pub initialized: bool,
}

/// The symbolic length domain a version-2 contract quantifies over.  The
/// length term is part of the wire form so the assumption speaks about the
/// contract's own variable rather than a hard-coded name.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WireLengthDomain {
    pub min_len: u64,
    pub max_len: u64,
    pub len_step: u64,
    pub length: WireTerm,
}

/// The audit contract: the authoritative, independently-authored statement
/// of what the entry must guarantee — the verification goal.  The checker
/// parses THIS to construct obligations; the certificate only supplies
/// evidence (the invariant, the measure) and can never weaken or omit the
/// goal, because the goal is not in the certificate at all.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct AuditContract {
    pub contract_version: u32,
    pub entry: String,
    /// ABI bindings: entry register to the natural parameter it carries.
    pub abi: Vec<(u8, WireTerm)>,
    /// Symbolic length domain, present exactly in version-2 contracts whose
    /// proof depends on the declared length assumptions.  Absent means the
    /// stronger universal-natural contract.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub length_domain: Option<WireLengthDomain>,
    /// The memory footprint the entry may access.
    pub regions: Vec<WireRegion>,
    /// Output base parameter term.
    pub output_base: WireTerm,
    /// Byte-exact output requirements (offset, value term), when the
    /// contract is byte-shaped.
    #[serde(default)]
    pub output_bytes: Option<Vec<(u64, WireTerm)>>,
    /// Copy-range output requirements, when the contract is range-shaped.
    #[serde(default)]
    pub output_prefixes: Vec<WireMemoryFact>,
    /// Pointwise map output requirements - the up-filter shape.  Absent
    /// from every copy-shaped contract; byte-stable when empty.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub output_maps: Vec<WireMapFact>,
    /// Register-result requirements `(register, value term)`: at every
    /// reachable exit the low 32 bits of the register must hold the term.
    /// This is the integer-returning shape — no output memory is involved.
    /// Empty results keep the byte-identical wire shape of memory-only
    /// contracts; the field appears only when a contract actually carries
    /// register postconditions.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub register_results: Vec<(u8, WireTerm)>,
}

pub const CONTRACT_VERSION: u32 = 1;
/// Version 2 adds the optional symbolic length domain.  Domain-carrying
/// contracts must use it so older checkers reject the contract rather than
/// silently dropping the assumptions; domain-free contracts stay version 1
/// byte-identically.
pub const CONTRACT_VERSION_WITH_LENGTH_DOMAIN: u32 = 2;

/// Compositional binding: the caller's position within the presented
/// whole text, plus one nested certificate bundle per callee.  The
/// callee's EFFECT is never evidence — it is derived by the checker from
/// the callee's own verified contract, so a generation side can neither
/// strengthen nor weaken what the callee is assumed to do.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WireComposition {
    /// The caller entry's span in text coordinates.
    pub entry_span: (usize, usize),
    pub callees: Vec<WireCallee>,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct WireCallee {
    /// Callee entry name — informational; the binding is by digest.
    pub entry: String,
    /// The callee's span in the same text.
    pub span: (usize, usize),
    /// The callee's own certificate, serialized — audited recursively.
    pub certificate: String,
    /// The exact contract bytes that certificate binds.
    pub contract: String,
}

/// The certificate itself: the evidence payload plus the binding digests.
/// Version 2 carries NO verification goals — goals come from the contract
/// the checker parses, never from the evidence payload.  Version 3 adds
/// the optional composition bundle for entries with calls.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Certificate {
    pub format_version: u32,
    /// SHA-256 hex digest of the final artifact bytes — the entry body
    /// for leaf entries, the whole linked text for compositional ones.
    pub artifact_sha256: String,
    /// SHA-256 hex digest of the canonical contract bytes.
    pub contract_sha256: String,
    /// SHA-256 hex digest of the model identity the evidence targets.
    pub model_sha256: String,
    /// Entry name — must match the contract's entry; the binding is by digest.
    pub entry: String,
    pub evidence: WireLoopEvidence,
    /// Additional loop evidence in program order.  Empty for the
    /// established single-loop certificates; multi-loop certificates
    /// carry one bundle per additional natural loop.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub additional_evidence: Vec<WireLoopEvidence>,
    #[serde(default)]
    pub composition: Option<WireComposition>,
}

fn evidence_to_wire(evidence: &LoopEvidence) -> WireLoopEvidence {
    WireLoopEvidence {
        head: evidence.head,
        iter: evidence.iter.to_string(),
        bounds: evidence.bounds.iter().map(cmp_to_wire).collect(),
        nats: evidence
            .nats
            .iter()
            .map(|f| WireFact {
                reg: f.reg,
                value: term_to_wire(&f.value),
            })
            .collect(),
        bvs: evidence
            .bvs
            .iter()
            .map(|f| WireFact {
                reg: f.reg,
                value: term_to_wire(&f.value),
            })
            .collect(),
        memory: evidence
            .memory
            .iter()
            .map(|f| WireMemoryFact {
                dst: term_to_wire(&f.dst),
                src: term_to_wire(&f.src),
                len: term_to_wire(&f.len),
            })
            .collect(),
        maps: evidence
            .maps
            .iter()
            .map(|f| WireMapFact {
                dst: term_to_wire(&f.dst),
                len: term_to_wire(&f.len),
                var: f.var.to_string(),
                expr: term_to_wire(&f.expr),
            })
            .collect(),
        measure: term_to_wire(&evidence.measure),
        measure_lower: cmp_to_wire(&evidence.measure_lower),
    }
}

pub fn evidence_from_wire(wire: &WireLoopEvidence) -> Result<LoopEvidence, String> {
    Ok(LoopEvidence {
        head: wire.head,
        iter: intern(&wire.iter),
        bounds: wire
            .bounds
            .iter()
            .map(cmp_from_wire)
            .collect::<Result<_, _>>()?,
        nats: wire
            .nats
            .iter()
            .map(|f| {
                Ok(NatFact {
                    reg: f.reg,
                    value: term_from_wire(&f.value)?,
                })
            })
            .collect::<Result<_, String>>()?,
        bvs: wire
            .bvs
            .iter()
            .map(|f| {
                Ok(BvFact {
                    reg: f.reg,
                    value: term_from_wire(&f.value)?,
                })
            })
            .collect::<Result<_, String>>()?,
        memory: wire
            .memory
            .iter()
            .map(|f| {
                Ok(MemoryFact {
                    dst: term_from_wire(&f.dst)?,
                    src: term_from_wire(&f.src)?,
                    len: term_from_wire(&f.len)?,
                })
            })
            .collect::<Result<_, String>>()?,
        maps: wire
            .maps
            .iter()
            .map(|f| {
                Ok(crate::proof::MapFact {
                    dst: term_from_wire(&f.dst)?,
                    len: term_from_wire(&f.len)?,
                    var: intern(&f.var),
                    expr: term_from_wire(&f.expr)?,
                })
            })
            .collect::<Result<_, String>>()?,
        measure: term_from_wire(&wire.measure)?,
        measure_lower: cmp_from_wire(&wire.measure_lower)?,
    })
}

/// Generation side: bundle evidence into a certificate bound to the exact
/// artifact and contract it was produced for.  This is the shape `verify`
/// emits; it performs no checking itself.
pub fn produce_certificate(
    entry: &str,
    artifact: &[u8],
    contract: &[u8],
    audit_input: &EntryAudit,
) -> Result<String, String> {
    produce_certificate_with_composition(entry, artifact, contract, audit_input, None)
}

/// Produce a certificate, optionally with the composition bundle for
/// entries whose bodies call others in the same text.
pub fn produce_certificate_with_composition(
    entry: &str,
    artifact: &[u8],
    contract: &[u8],
    audit_input: &EntryAudit,
    composition: Option<WireComposition>,
) -> Result<String, String> {
    let certificate = Certificate {
        format_version: FORMAT_VERSION,
        artifact_sha256: digest(artifact),
        contract_sha256: digest(contract),
        model_sha256: digest(MODEL_ID.as_bytes()),
        entry: entry.to_string(),
        evidence: evidence_to_wire(&audit_input.evidence),
        additional_evidence: audit_input
            .additional_evidence
            .iter()
            .map(evidence_to_wire)
            .collect(),
        composition,
    };
    serde_json::to_string_pretty(&certificate)
        .map_err(|e| format!("certificate serialization: {e}"))
}

/// Serialize an audit contract — generation side.  The contract is the
/// authoritative goal statement; the checker will parse it back and
/// construct every obligation from it.
pub fn produce_contract(
    entry: &str,
    audit_input: &EntryAudit,
    memory_prefixes: &[crate::proof::MemoryFact],
) -> Result<String, String> {
    let length_domain = audit_input.length_domain.as_ref().map(|domain| {
        WireLengthDomain {
            min_len: domain.min_len,
            max_len: domain.max_len,
            len_step: domain.len_step,
            length: term_to_wire(&domain.length),
        }
    });
    let contract_version = if length_domain.is_some() {
        CONTRACT_VERSION_WITH_LENGTH_DOMAIN
    } else {
        CONTRACT_VERSION
    };
    let contract = AuditContract {
        contract_version,
        entry: entry.to_string(),
        abi: audit_input
            .bindings
            .iter()
            .map(|(reg, value)| (*reg, term_to_wire(value)))
            .collect(),
        length_domain,
        regions: audit_input
            .regions
            .iter()
            .map(|region| WireRegion {
                memory: region.memory.to_string(),
                base: term_to_wire(&region.base),
                length: term_to_wire(&region.length),
                readable: region.permissions.readable,
                writable: region.permissions.writable,
                initialized: region.initialized,
            })
            .collect(),
        output_base: term_to_wire(&audit_input.output_base),
        output_bytes: audit_input.postcondition.as_ref().map(|bytes| {
            bytes
                .iter()
                .map(|(offset, value)| (*offset, term_to_wire(value)))
                .collect()
        }),
        output_prefixes: memory_prefixes
            .iter()
            .map(|fact| WireMemoryFact {
                dst: term_to_wire(&fact.dst),
                src: term_to_wire(&fact.src),
                len: term_to_wire(&fact.len),
            })
            .collect(),
        output_maps: audit_input
            .map_postcondition
            .iter()
            .map(|fact| WireMapFact {
                dst: term_to_wire(&fact.dst),
                len: term_to_wire(&fact.len),
                var: fact.var.to_string(),
                expr: term_to_wire(&fact.expr),
            })
            .collect(),
        register_results: audit_input
            .register_postcondition
            .iter()
            .map(|(reg, value)| (*reg, term_to_wire(value)))
            .collect(),
    };
    serde_json::to_string_pretty(&contract).map_err(|e| format!("contract serialization: {e}"))
}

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
    audit_certificate_at(artifact, contract, certificate_bytes, 0)
}

/// Deepest callee chain the checker follows — the cap bounds the audit's
/// work regardless of how certificates reference each other, including
/// cyclic references, which therefore can never verify.
const MAX_CHAIN_DEPTH: usize = 8;

fn audit_certificate_at(
    artifact: &[u8],
    contract: &[u8],
    certificate_bytes: &[u8],
    depth: usize,
) -> AuditReport {
    if depth >= MAX_CHAIN_DEPTH {
        return invalid("certificate chain exceeds the depth bound");
    }
    let certificate: Certificate = match serde_json::from_slice(certificate_bytes) {
        Ok(certificate) => certificate,
        Err(e) => return invalid(format!("certificate does not parse: {e}")),
    };
    if certificate.format_version != FORMAT_VERSION {
        return invalid(format!(
            "certificate format version {} is not {FORMAT_VERSION}",
            certificate.format_version
        ));
    }
    let artifact_digest = digest(artifact);
    if certificate.artifact_sha256 != artifact_digest {
        return invalid(
            "stale certificate: artifact digest does not match the presented bytes",
        );
    }
    let contract_digest = digest(contract);
    if certificate.contract_sha256 != contract_digest {
        return invalid(
            "stale certificate: contract digest does not match the presented contract",
        );
    }
    if certificate.model_sha256 != digest(MODEL_ID.as_bytes()) {
        return invalid(
            "stale certificate: produced for a different instruction-model version",
        );
    }
    // The verification goal comes from the CONTRACT — parsed and
    // converted here, never from the certificate.  A malformed contract
    // is not a failed proof: the audit simply cannot run.
    let goal: AuditContract = match serde_json::from_slice(contract) {
        Ok(goal) => goal,
        Err(e) => return invalid(format!("contract does not parse as an audit contract: {e}")),
    };
    let expected_version = if goal.length_domain.is_some() {
        CONTRACT_VERSION_WITH_LENGTH_DOMAIN
    } else {
        CONTRACT_VERSION
    };
    if goal.contract_version != expected_version {
        return invalid(format!(
            "contract version {} is not {expected_version} for its length-domain shape",
            goal.contract_version
        ));
    }
    if goal.entry != certificate.entry {
        return invalid(format!(
            "certificate is for '{}' but the contract describes '{}'",
            certificate.entry, goal.entry
        ));
    }
    let length_domain = match &goal.length_domain {
        Some(domain) => {
            if domain.max_len < domain.min_len || domain.len_step == 0 {
                return invalid("contract length domain is empty");
            }
            match term_from_wire(&domain.length) {
                Ok(length) if length.sort() == Sort::Nat => Some(LengthDomain {
                    min_len: domain.min_len,
                    max_len: domain.max_len,
                    len_step: domain.len_step,
                    length,
                }),
                Ok(_) => return invalid("contract length domain length is not natural"),
                Err(reason) => {
                    return invalid(format!("contract length domain malformed: {reason}"))
                }
            }
        }
        None => None,
    };
    let mut bindings = Vec::new();
    for (reg, value) in &goal.abi {
        match term_from_wire(value) {
            Ok(value) => bindings.push((*reg, value)),
            Err(reason) => return invalid(format!("contract abi malformed: {reason}")),
        }
    }
    let mut regions = Vec::new();
    for region in &goal.regions {
        let converted: Result<Region, String> = (|| {
            let base = term_from_wire(&region.base)?;
            let length = term_from_wire(&region.length)?;
            Region::new(
                intern(&region.memory),
                base,
                length,
                Permissions {
                    readable: region.readable,
                    writable: region.writable,
                },
                region.initialized,
            )
        })();
        match converted {
            Ok(region) => regions.push(region),
            Err(reason) => return invalid(format!("contract region malformed: {reason}")),
        }
    }
    let postcondition = match &goal.output_bytes {
        Some(bytes) => {
            let mut converted = Vec::new();
            for (offset, value) in bytes {
                match term_from_wire(value) {
                    Ok(value) => converted.push((*offset, value)),
                    Err(reason) => {
                        return invalid(format!("contract output bytes malformed: {reason}"))
                    }
                }
            }
            Some(converted)
        }
        None => None,
    };
    let mut memory_postcondition = Vec::new();
    for fact in &goal.output_prefixes {
        let converted = (|| {
            Ok::<crate::proof::MemoryFact, String>(crate::proof::MemoryFact {
                dst: term_from_wire(&fact.dst)?,
                src: term_from_wire(&fact.src)?,
                len: term_from_wire(&fact.len)?,
            })
        })();
        match converted {
            Ok(fact) => memory_postcondition.push(fact),
            Err(reason) => {
                return invalid(format!("contract output prefix malformed: {reason}"))
            }
        }
    }
    let mut map_postcondition = Vec::new();
    for fact in &goal.output_maps {
        let converted = (|| {
            Ok::<crate::proof::MapFact, String>(crate::proof::MapFact {
                dst: term_from_wire(&fact.dst)?,
                len: term_from_wire(&fact.len)?,
                var: intern(&fact.var),
                expr: term_from_wire(&fact.expr)?,
            })
        })();
        match converted {
            Ok(fact) => map_postcondition.push(fact),
            Err(reason) => {
                return invalid(format!("contract output map malformed: {reason}"))
            }
        }
    }
    let mut register_postcondition = Vec::new();
    for (reg, value) in &goal.register_results {
        match term_from_wire(value) {
            Ok(value) => register_postcondition.push((*reg, value)),
            Err(reason) => {
                return invalid(format!("contract register result malformed: {reason}"))
            }
        }
    }
    let output_base = match term_from_wire(&goal.output_base) {
        Ok(output_base) => output_base,
        Err(reason) => return invalid(format!("contract output base malformed: {reason}")),
    };
    // The certificate contributes the evidence and nothing else.
    let evidence = match evidence_from_wire(&certificate.evidence) {
        Ok(evidence) => evidence,
        Err(reason) => return invalid(format!("evidence payload malformed: {reason}")),
    };
    let mut additional_evidence = Vec::new();
    for wire in &certificate.additional_evidence {
        match evidence_from_wire(wire) {
            Ok(evidence) => additional_evidence.push(evidence),
            Err(reason) => return invalid(format!("additional evidence payload malformed: {reason}")),
        }
    }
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
                callee_bytes,
                callee.contract.as_bytes(),
                callee.certificate.as_bytes(),
                depth + 1,
            );
            if nested.verdict != Verdict::Verified {
                return invalid(format!(
                    "callee '{}' does not verify in the chain: {}",
                    callee.entry, nested.detail
                ));
            }
            let callee_goal: AuditContract =
                match serde_json::from_slice(callee.contract.as_bytes()) {
                    Ok(goal) => goal,
                    Err(e) => {
                        return invalid(format!("callee contract does not parse: {e}"))
                    }
                };
            let effect = match derive_callee_effect(&callee_goal) {
                Ok(effect) => effect,
                Err(reason) => {
                    return invalid(format!(
                        "callee '{}' effect cannot be derived compositionally: {reason}",
                        callee.entry
                    ))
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
    crate::stage3::audit(&EntryAudit {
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
    })
}

/// Derive the compositional effect of a callee from its verified audit
/// contract — the register-pair extents it reads and writes, and the
/// copy effect its output prefixes induce.  Every term must be a bare
/// parameter the ABI binds to a register: anything richer is outside
/// what the compositional checker can instantiate, hence unsupported
/// rather than approximated.
pub fn derive_callee_effect(goal: &AuditContract) -> Result<crate::stage3::CalleeEffect, String> {
    let reg_of = |wire: &WireTerm| -> Result<u8, String> {
        let term = term_from_wire(wire)?;
        goal.abi
            .iter()
            .find_map(|(reg, bound)| {
                (term_from_wire(bound).ok() == Some(term.clone())).then_some(*reg)
            })
            .ok_or_else(|| format!("term {term} is not a bare ABI parameter"))
    };
    let mut reads = Vec::new();
    let mut writes = Vec::new();
    for region in &goal.regions {
        let pair = (reg_of(&region.base)?, reg_of(&region.length)?);
        if region.readable {
            reads.push(pair);
        }
        if region.writable {
            writes.push(pair);
        }
    }
    let copy_effect = match goal.output_prefixes.as_slice() {
        [] => None,
        [fact] => Some((reg_of(&fact.dst)?, reg_of(&fact.src)?, reg_of(&fact.len)?)),
        _ => {
            return Err(
                "multiple output prefixes are outside the compositional effect language"
                    .to_string(),
            )
        }
    };
    // Integer-result template: the register postcondition travels in the
    // callee's contract variables; the ABI bindings must be bare variables
    // so the call site can substitute them with actuals.
    let mut param_vars = Vec::new();
    let result = match goal.register_results.as_slice() {
        [] => None,
        [(reg, wire)] => {
            for (bind_reg, bound) in &goal.abi {
                match term_from_wire(bound)? {
                    crate::logic::Term::Var(name, crate::logic::Sort::Nat) => {
                        param_vars.push((*bind_reg, name))
                    }
                    other => {
                        return Err(format!(
                            "ABI binding {other} is not a bare variable - result                              instantiation cannot map actuals"
                        ))
                    }
                }
            }
            Some((*reg, term_from_wire(wire)?))
        }
        _ => {
            return Err(
                "multiple register results are outside the compositional effect language"
                    .to_string(),
            )
        }
    };
    Ok(crate::stage3::CalleeEffect {
        reads,
        writes,
        copy_effect,
        result,
        param_vars,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn byte_sum_certificate() -> (Vec<u8>, Vec<u8>, String) {
        let (evidence, bindings, regions, postcondition, dst) =
            crate::stage3::byte_sum_evidence();
        let artifact = vec![
            0x31, 0xc0, 0x48, 0x85, 0xd2, 0x74, 15, 0x44, 0x0f, 0xb6, 0x06, 0x44, 0x01, 0xc0,
            0x48, 0xff, 0xc6, 0x48, 0xff, 0xca, 0x75, (-15i8) as u8, 0x88, 0x07, 0xc1, 0xe8,
            0x08, 0x88, 0x47, 0x01, 0xc1, 0xe8, 0x08, 0x88, 0x47, 0x02, 0xc1, 0xe8, 0x08,
            0x88, 0x47, 0x03, 0xc3,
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
        let contract = produce_contract("byte_sum", &audit_input, &[])
            .expect("contract serializes")
            .into_bytes();
        let certificate = produce_certificate("byte_sum", &artifact, &contract, &audit_input)
            .expect("certificate serializes");
        (artifact, contract, certificate)
    }

    #[test]
    fn certificate_wire_roundtrips_additional_loop_evidence() {
        let (_, _, certificate) = byte_sum_certificate();
        let parsed: Certificate = serde_json::from_str(&certificate).expect("parse");
        assert!(
            parsed.additional_evidence.is_empty(),
            "single-loop certificates remain byte-shape compatible"
        );
        assert!(
            !certificate.contains("additional_evidence"),
            "empty additional evidence is omitted from the wire form"
        );

        let mut multi = parsed;
        multi.additional_evidence.push(multi.evidence.clone());
        let serialized = serde_json::to_string_pretty(&multi).expect("serialize");
        assert!(serialized.contains("additional_evidence"));
        let reparsed: Certificate = serde_json::from_str(&serialized).expect("reparse");
        assert_eq!(reparsed.additional_evidence.len(), 1);
        let evidence = evidence_from_wire(&reparsed.additional_evidence[0])
            .expect("additional evidence converts");
        assert_eq!(evidence.iter, "i");
    }

    /// Hand-assembled copy2 layout matching the stage3 compositional
    /// tests: straight-line caller invoking a copy callee twice.
    fn copy2_text() -> (Vec<u8>, (usize, usize), (usize, usize)) {
        let callee: &[u8] = &[
            0x48, 0x85, 0xd2, 0x74, 16, 0x0f, 0xb6, 0x06, 0x88, 0x07, 0x48, 0xff, 0xc6, 0x48,
            0xff, 0xc7, 0x48, 0xff, 0xca, 0x75, (-16i8) as u8, 0xc3,
        ];
        let mut caller: Vec<u8> = vec![
            0x49, 0x89, 0xf8, 0x49, 0x89, 0xf1, 0x49, 0x89, 0xd2,
        ];
        let call1_at = caller.len();
        caller.extend([0xe8, 0, 0, 0, 0]);
        caller.extend([
            0x4c, 0x89, 0xc7, 0x4c, 0x01, 0xd7, 0x4c, 0x89, 0xce, 0x4c, 0x01, 0xd6, 0x4c,
            0x89, 0xd2,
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

    use crate::logic::Term;
    use crate::logic::Sort;
    use crate::region::Permissions;
    use crate::stage3::{copy_evidence, copy_memory_postcondition};
    use crate::proof::MemoryFact;

    /// The callee leaf certificate bundle: copy-shaped contract and
    /// certificate over exactly the callee bytes of the copy2 layout.
    fn copy_callee_bundle() -> (String, String) {
        let (text, _caller, callee_span) = copy2_text();
        let body = text[callee_span.0..callee_span.1].to_vec();
        let (evidence, bindings, regions) = copy_evidence();
        let audit_input = EntryAudit {
            bytes: body.clone(),
            evidence,
            additional_evidence: Vec::new(),
            length_domain: None,
            bindings,
            regions,
            postcondition: None,
            output_base: Term::var("dst", Sort::Nat),
            text: None,
            entry_span: None,
            callee_spans: Vec::new(),
            callee_effects: Vec::new(),
            memory_postcondition: copy_memory_postcondition(),
            map_postcondition: Vec::new(),
            register_postcondition: Vec::new(),
        };
        let contract = produce_contract("copy_disjoint", &audit_input, &copy_memory_postcondition())
            .expect("callee contract");
        let certificate = produce_certificate("copy_disjoint", &body, contract.as_bytes(), &audit_input)
            .expect("callee certificate");
        (contract, certificate)
    }

    /// The compositional caller bundle: whole text, caller contract over
    /// the 2n shape, certificate chaining the callee bundle.
    fn copy2_chain() -> (Vec<u8>, String, String) {
        let (text, caller_span, callee_span) = copy2_text();
        let n = Term::var("n", Sort::Nat);
        let dst = Term::var("dst", Sort::Nat);
        let src = Term::var("src", Sort::Nat);
        let two_n = Term::NatAdd(Rc::new(n.clone()), Rc::new(n.clone()));
        let regions = vec![
            crate::region::Region::new("mem0", src.clone(), two_n.clone(), Permissions::READ, true)
                .expect("input region"),
            crate::region::Region::new("mem0", dst.clone(), two_n.clone(), Permissions::WRITE, false)
                .expect("output region"),
        ];
        let memory_postcondition = vec![
            MemoryFact { dst: dst.clone(), src: src.clone(), len: n.clone() },
            MemoryFact {
                dst: Term::NatAdd(Rc::new(dst.clone()), Rc::new(n.clone())),
                src: Term::NatAdd(Rc::new(src.clone()), Rc::new(n.clone())),
                len: n.clone(),
            },
        ];
        let audit_input = EntryAudit {
            bytes: text[caller_span.0..caller_span.1].to_vec(),
            evidence: copy_evidence().0,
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
        let contract = produce_contract("copy2_chunked", &audit_input, &memory_postcondition)
            .expect("caller contract");
        let (callee_contract, callee_certificate) = copy_callee_bundle();
        let certificate = produce_certificate_with_composition(
            "copy2_chunked",
            &text,
            contract.as_bytes(),
            &audit_input,
            Some(WireComposition {
                entry_span: caller_span,
                callees: vec![WireCallee {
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
        let report = audit_certificate(&text, contract.as_bytes(), certificate.as_bytes());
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
        let (_caller_span, callee_span) = {
            let (_, c, k) = copy2_text();
            (c, k)
        };
        text[callee_span.0] ^= 0xff;
        // regenerate the caller certificate over the mutated text, keeping
        // the original nested callee bundle
        let parsed: Certificate = serde_json::from_str(&certificate).expect("parse");
        let rebound = Certificate {
            artifact_sha256: digest(&text),
            ..parsed
        };
        let rebound = serde_json::to_string(&rebound).expect("serialize");
        let report = audit_certificate(&text, contract.as_bytes(), rebound.as_bytes());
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
        let mut parsed: Certificate = serde_json::from_str(&certificate).expect("parse");
        let composition = parsed.composition.as_mut().expect("composition");
        let callee = &mut composition.callees[0];
        // rebuild the callee contract without the copy output prefix and
        // reissue a certificate binding it — an honest certificate for a
        // weaker contract
        let (text2, _caller, callee_span) = copy2_text();
        let body = text2[callee_span.0..callee_span.1].to_vec();
        let (evidence, bindings, regions) = copy_evidence();
        let weak_input = EntryAudit {
            bytes: body.clone(),
            evidence,
            additional_evidence: Vec::new(),
            length_domain: None,
            bindings,
            regions,
            postcondition: None,
            output_base: Term::var("dst", Sort::Nat),
            text: None,
            entry_span: None,
            callee_spans: Vec::new(),
            callee_effects: Vec::new(),
            memory_postcondition: Vec::new(),
            map_postcondition: Vec::new(),
            register_postcondition: Vec::new(),
        };
        let weak_contract = produce_contract("copy_disjoint", &weak_input, &[])
            .expect("weak contract");
        let weak_certificate =
            produce_certificate("copy_disjoint", &body, weak_contract.as_bytes(), &weak_input)
                .expect("weak certificate");
        callee.contract = weak_contract;
        callee.certificate = weak_certificate;
        let reissued = serde_json::to_string(&parsed).expect("serialize");
        let report = audit_certificate(&text, contract.as_bytes(), reissued.as_bytes());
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
            let (text, _c, span) = copy2_text();
            span.1 - span.0
        };
        let (text, _caller, callee_span) = copy2_text();
        let body = text[callee_span.0..callee_span.1].to_vec();
        assert_eq!(body.len(), body_len);
        let mut nested = callee_certificate.clone();
        for _ in 0..16 {
            let parsed: Certificate = serde_json::from_str(&callee_certificate).expect("parse");
            let wrapped = Certificate {
                composition: Some(WireComposition {
                    entry_span: (0, body.len()),
                    callees: vec![WireCallee {
                        entry: "copy_disjoint".to_string(),
                        span: (0, body.len()),
                        certificate: nested.clone(),
                        contract: callee_contract.clone(),
                    }],
                }),
                ..parsed
            };
            nested = serde_json::to_string(&wrapped).expect("serialize");
        }
        let report = audit_certificate(&body, callee_contract.as_bytes(), nested.as_bytes());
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
        let report = audit_certificate(&artifact, &contract, certificate.as_bytes());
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
        let report = audit_certificate(&artifact, &contract, certificate.as_bytes());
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
        let report = audit_certificate(&artifact, &contract, certificate.as_bytes());
        assert_eq!(report.verdict, Verdict::InvalidCertificate);
    }

    #[test]
    fn stale_model_is_invalid_certificate() {
        let (artifact, contract, certificate) = byte_sum_certificate();
        // Forge a certificate whose model binding names a different model.
        let mut parsed: Certificate =
            serde_json::from_str(&certificate).expect("parses");
        parsed.model_sha256 = digest(b"a-different-model-version");
        let forged = serde_json::to_string(&parsed).expect("serializes");
        let report = audit_certificate(&artifact, &contract, forged.as_bytes());
        assert_eq!(report.verdict, Verdict::InvalidCertificate);
    }

    #[test]
    fn corrupt_certificate_is_invalid() {
        let (artifact, contract, _) = byte_sum_certificate();
        let report = audit_certificate(&artifact, &contract, b"{ not json");
        assert_eq!(report.verdict, Verdict::InvalidCertificate);
    }
}
