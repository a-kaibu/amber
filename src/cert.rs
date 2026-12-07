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

use crate::common::digest;
use crate::logic::{NatCmp, Sort, Term};
use crate::proof::{BvFact, LoopEvidence, MemoryFact, NatFact};
use crate::region::{Permissions, Region};
use crate::stage3::{AuditReport, EntryAudit};
use crate::proof::Verdict;
use serde::{Deserialize, Serialize};
use std::collections::HashSet;
use std::sync::{Mutex, OnceLock};

/// The certificate format version.  Any change to the wire layout or to the
/// meaning of the fields bumps this; mismatches are invalid certificates.
pub const FORMAT_VERSION: u32 = 2;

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
    Zext(Sort, Box<WireTerm>),
    Trunc(Sort, Box<WireTerm>),
    NatToBv(Sort, Box<WireTerm>),
    BvAdd(Box<WireTerm>, Box<WireTerm>),
    BvSub(Box<WireTerm>, Box<WireTerm>),
    BvXor(Box<WireTerm>, Box<WireTerm>),
    BvAnd(Box<WireTerm>, Box<WireTerm>),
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
        Term::Zext(sort, t) => WireTerm::Zext(*sort, wire_box(t)),
        Term::Trunc(sort, t) => WireTerm::Trunc(*sort, wire_box(t)),
        Term::NatToBv(sort, t) => WireTerm::NatToBv(*sort, wire_box(t)),
        Term::BvAdd(a, b) => WireTerm::BvAdd(wire_box(a), wire_box(b)),
        Term::BvSub(a, b) => WireTerm::BvSub(wire_box(a), wire_box(b)),
        Term::BvXor(a, b) => WireTerm::BvXor(wire_box(a), wire_box(b)),
        Term::BvAnd(a, b) => WireTerm::BvAnd(wire_box(a), wire_box(b)),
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
        WireTerm::Zext(sort, t) => Term::Zext(*sort, core_box(t)?),
        WireTerm::Trunc(sort, t) => Term::Trunc(*sort, core_box(t)?),
        WireTerm::NatToBv(sort, t) => Term::NatToBv(*sort, core_box(t)?),
        WireTerm::BvAdd(a, b) => Term::BvAdd(core_box(a)?, core_box(b)?),
        WireTerm::BvSub(a, b) => Term::BvSub(core_box(a)?, core_box(b)?),
        WireTerm::BvXor(a, b) => Term::BvXor(core_box(a)?, core_box(b)?),
        WireTerm::BvAnd(a, b) => Term::BvAnd(core_box(a)?, core_box(b)?),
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

fn core_box(wire: &WireTerm) -> Result<Box<Term>, String> {
    Ok(Box::new(term_from_wire(wire)?))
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
}

pub const CONTRACT_VERSION: u32 = 1;

/// The certificate itself: the evidence payload plus the binding digests.
/// Version 2 carries NO verification goals — goals come from the contract
/// the checker parses, never from the evidence payload.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Certificate {
    pub format_version: u32,
    /// SHA-256 hex digest of the final artifact bytes of the entry body.
    pub artifact_sha256: String,
    /// SHA-256 hex digest of the canonical contract bytes.
    pub contract_sha256: String,
    /// SHA-256 hex digest of the model identity the evidence targets.
    pub model_sha256: String,
    /// Entry name — must match the contract's entry; the binding is by digest.
    pub entry: String,
    pub evidence: WireLoopEvidence,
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
        measure: term_to_wire(&evidence.measure),
        measure_lower: cmp_to_wire(&evidence.measure_lower),
    }
}

fn evidence_from_wire(wire: &WireLoopEvidence) -> Result<LoopEvidence, String> {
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
    let certificate = Certificate {
        format_version: FORMAT_VERSION,
        artifact_sha256: digest(artifact),
        contract_sha256: digest(contract),
        model_sha256: digest(MODEL_ID.as_bytes()),
        entry: entry.to_string(),
        evidence: evidence_to_wire(&audit_input.evidence),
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
    let contract = AuditContract {
        contract_version: CONTRACT_VERSION,
        entry: entry.to_string(),
        abi: audit_input
            .bindings
            .iter()
            .map(|(reg, value)| (*reg, term_to_wire(value)))
            .collect(),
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
    if goal.contract_version != CONTRACT_VERSION {
        return invalid(format!(
            "contract version {} is not {CONTRACT_VERSION}",
            goal.contract_version
        ));
    }
    if goal.entry != certificate.entry {
        return invalid(format!(
            "certificate is for '{}' but the contract describes '{}'",
            certificate.entry, goal.entry
        ));
    }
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
    let output_base = match term_from_wire(&goal.output_base) {
        Ok(output_base) => output_base,
        Err(reason) => return invalid(format!("contract output base malformed: {reason}")),
    };
    // The certificate contributes the evidence and nothing else.
    let evidence = match evidence_from_wire(&certificate.evidence) {
        Ok(evidence) => evidence,
        Err(reason) => return invalid(format!("evidence payload malformed: {reason}")),
    };
    crate::stage3::audit(&EntryAudit {
        bytes: artifact.to_vec(),
        evidence,
        bindings,
        regions,
        postcondition,
        output_base,
        text: None,
        entry_span: None,
        callee_spans: Vec::new(),
        callee_effects: Vec::new(),
        memory_postcondition,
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
            bindings,
            regions,
            postcondition: Some(postcondition),
            output_base: dst,
            text: None,
            entry_span: None,
            callee_spans: Vec::new(),
            callee_effects: Vec::new(),
            memory_postcondition: Vec::new(),
        };
        let contract = produce_contract("byte_sum", &audit_input, &[])
            .expect("contract serializes")
            .into_bytes();
        let certificate = produce_certificate("byte_sum", &artifact, &contract, &audit_input)
            .expect("certificate serializes");
        (artifact, contract, certificate)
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
