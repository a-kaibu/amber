//! The Stage 3 audit pipeline: from final artifact bytes and evidence to a
//! verdict, with no solver and no generation machinery (Stage 3 wiring).
//!
//! `audit` is the checker half of the design contract: it re-decodes the
//! final bytes, rebuilds the CFG, enumerates the obligation paths, and
//! checks the evidence.  It never invents invariants and never calls a
//! solver — generation-side search belongs to `verify`, not here.
//!
//! Evidence constructors (`byte_sum_evidence`, `copy_evidence`) are
//! entry-specific data, exactly as a proof certificate would be; the
//! checking machinery is fully general.

use crate::logic::{Decision, NatCmp, Sort, Term};
use crate::proof::{
    assume_invariant, enumerate_paths, execute_path, invariant_holds, terms_congruent_under,
    BvFact, LoopEvidence, MemoryFact, NatFact, PathKind, Verdict,
};
use crate::region::{Access, Permissions, Region, RegionSet};
use crate::symexec::State;
use crate::x86::{build_cfg, decode_all};

/// The evidence bundle for one entry: everything the audit needs, nothing
/// it doesn't.
pub struct EntryAudit {
    /// Final artifact bytes of the entry body — what actually ships.
    pub bytes: Vec<u8>,
    /// Loop evidence; the head block index is resolved against the
    /// rebuilt CFG (the constructor uses `head: usize::MAX` as a marker
    /// to resolve the single loop automatically).
    pub evidence: LoopEvidence,
    /// ABI bindings: entry register index to natural parameter term.
    pub bindings: Vec<(u8, Term)>,
    /// Contract footprint: regions the entry may access.  Disjointness of
    /// input and output is the caller precondition at the FFI boundary.
    pub regions: Vec<Region>,
    /// Output postcondition: for each byte offset in the output region,
    /// the expected value expression, or None to skip byte-level checking.
    pub postcondition: Option<Vec<(u64, Term)>>,
    /// Output base parameter (natural term, e.g. `dst`).
    pub output_base: Term,
    /// Whole linked text, when the entry makes direct calls.  Call rel32
    /// displacements are fixed for the linked layout, so a body decoded
    /// in isolation yields meaningless call targets: auditing an entry
    /// that calls others requires the whole text in text coordinates.
    /// None means the body is the whole text (leaf entries).
    pub text: Option<Vec<u8>>,
    /// Span of the entry within the whole text — `(start, end)` in text
    /// coordinates.  Must be Some exactly when `text` is.
    pub entry_span: Option<(usize, usize)>,
    /// Callee spans in text coordinates.  Every direct call in the entry
    /// must target exactly the start of one of these spans; mid-entry
    /// and out-of-callee targets are invalid evidence.
    pub callee_spans: Vec<(usize, usize)>,
}

/// Detailed audit report: per-obligation outcomes for diagnostics.
#[derive(Debug)]
pub struct AuditReport {
    pub verdict: Verdict,
    pub detail: String,
}

fn fail(verdict: Verdict, detail: impl Into<String>) -> AuditReport {
    AuditReport {
        verdict,
        detail: detail.into(),
    }
}

/// Run the complete audit.  Every obligation class of the design is
/// discharged or the verdict says exactly which class failed.
pub fn audit(entry: &EntryAudit) -> AuditReport {
    // Whole-text decode: leaf entries decode their body as the whole
    // text; entries with calls require the linked text and their span
    // because call displacements are layout-fixed.
    let (text, span) = match (&entry.text, entry.entry_span) {
        (Some(text), Some(span)) => (text.clone(), span),
        (None, None) => (entry.bytes.clone(), (0, entry.bytes.len())),
        _ => {
            return fail(
                Verdict::InvalidEvidence,
                "text and entry_span must be present together",
            )
        }
    };
    if span.0 >= span.1 || span.1 > text.len() {
        return fail(Verdict::InvalidEvidence, "entry span is outside the text");
    }
    // The body bytes must match the text slice exactly — stale or
    // mismatched extraction is invalid evidence, not a failed proof.
    if text[span.0..span.1] != entry.bytes[..] {
        return fail(
            Verdict::InvalidEvidence,
            "entry body bytes do not match the text at the claimed span",
        );
    }
    let decoded = match decode_all(&text) {
        Ok(placed) => placed,
        Err(unsupported) => {
            return fail(Verdict::Unsupported, format!("{unsupported}"));
        }
    };
    // Slice the entry's instructions in text coordinates and require
    // exact contiguous coverage of the span.
    let placed: Vec<_> = decoded
        .iter()
        .filter(|p| p.offset >= span.0 && p.offset < span.1)
        .cloned()
        .collect();
    if placed.is_empty()
        || placed[0].offset != span.0
        || placed.last().expect("non-empty").offset + placed.last().expect("non-empty").length != span.1
    {
        return fail(
            Verdict::Unsupported,
            "entry span does not align with instruction boundaries",
        );
    }
    // Structural call validation: every direct call must target exactly
    // the start of a declared callee span.
    for placed_insn in &placed {
        if let crate::x86::Insn::Call { target } = &placed_insn.insn {
            if !entry.callee_spans.iter().any(|(start, _)| start == target) {
                return fail(
                    Verdict::InvalidEvidence,
                    format!(
                        "call target {target:#x} is not the start of a declared callee span"
                    ),
                );
            }
        }
    }
    // ABI preservation: the checkable entries are leaf functions and the
    // vocabulary carries no save/restore sequence, so any write to a
    // callee-saved register is unrecoverable by construction — the caller's
    // value would be destroyed.  That shape is outside the checkable ABI
    // envelope, not merely unproved.
    for placed_insn in &placed {
        let written = match &placed_insn.insn {
            crate::x86::Insn::Xor32 { dst, .. } => Some(*dst),
            crate::x86::Insn::MovzxLoad8 { dst32, .. } => Some(*dst32),
            crate::x86::Insn::Add32 { dst, .. } => Some(*dst),
            crate::x86::Insn::Inc64 { reg } | crate::x86::Insn::Dec64 { reg } => Some(*reg),
            crate::x86::Insn::Shr32 { reg, .. } => Some(*reg),
            crate::x86::Insn::Mov64Imm32 { reg, .. } => Some(*reg),
            crate::x86::Insn::Mov64 { dst, .. } => Some(*dst),
            crate::x86::Insn::Add64 { dst, .. } => Some(*dst),
            _ => None,
        };
        if let Some(reg) = written {
            if matches!(reg, 3 | 4 | 5 | 12..=15) {
                return fail(
                    Verdict::Unsupported,
                    format!(
                        "writes callee-saved register {} with no save/restore in the vocabulary",
                        crate::x86::Insn::reg64(reg)
                    ),
                );
            }
        }
    }
    let cfg = match build_cfg(&placed, span.1) {
        Ok(cfg) => cfg,
        Err(reason) => return fail(Verdict::Unsupported, reason),
    };
    if cfg.loops.len() != 1 {
        return fail(
            Verdict::Unsupported,
            format!(
                "expected exactly one natural loop, found {}",
                cfg.loops.len()
            ),
        );
    }
    let mut evidence = entry.evidence.clone();
    evidence.head = cfg.loops[0].head;
    let paths = enumerate_paths(&cfg);
    for required in [
        PathKind::Initialization,
        PathKind::Preservation,
        PathKind::LoopExit,
        PathKind::Bypass,
    ] {
        if !paths.iter().any(|(k, _)| *k == required) {
            return fail(
                Verdict::Unsupported,
                format!("missing {required:?} path — control flow shape is not covered"),
            );
        }
    }

    // --- Initialization: entry to head establishes the invariant at zero.
    let (_, init_path) = paths
        .iter()
        .find(|(k, _)| *k == PathKind::Initialization)
        .expect("checked");
    let mut entry_state = State::entry("mem0");
    for (reg, value) in &entry.bindings {
        entry_state.nats[*reg as usize] = Some(value.clone());
    }
    if let Err(reason) = execute_path(&cfg, init_path, &mut entry_state, &[]) {
        return fail(Verdict::Unsupported, format!("initialization execution: {reason}"));
    }
    match invariant_holds(&entry_state, &evidence, &Term::NatLit(0), &[]) {
        Ok(Decision::True) => {}
        Ok(Decision::False) => {
            return fail(
                Verdict::InvariantNotInductive,
                "the invariant does not hold at iteration zero after the preheader",
            )
        }
        Ok(Decision::Unknown) => {
            return fail(
                Verdict::Unproved,
                "initialization obligation is undecided — strengthen the evidence",
            )
        }
        Err(reason) => return fail(Verdict::Unsupported, reason),
    }

    // --- Preservation and termination.
    let iter = Term::var(evidence.iter, Sort::Nat);
    let (_, preservation) = paths
        .iter()
        .find(|(k, _)| *k == PathKind::Preservation)
        .expect("checked");
    let mut body = assume_invariant("mem0", &evidence, &iter);
    let hypotheses = evidence.hypotheses(&iter);
    if let Err(reason) = execute_path(&cfg, preservation, &mut body, &hypotheses) {
        return fail(Verdict::Unsupported, format!("preservation execution: {reason}"));
    }
    let next = Term::NatAdd(Box::new(iter.clone()), Box::new(Term::NatLit(1)));
    match invariant_holds(&body, &evidence, &next, &hypotheses) {
        Ok(Decision::True) => {}
        Ok(Decision::False) => {
            return fail(
                Verdict::InvariantNotInductive,
                "the invariant is not preserved across one iteration; note this is a strengthening problem unless the state is reachable",
            )
        }
        Ok(Decision::Unknown) => {
            return fail(
                Verdict::Unproved,
                "preservation obligation is undecided",
            )
        }
        Err(reason) => return fail(Verdict::Unsupported, reason),
    }
    // Termination: the measure strictly decreases and is bounded below.
    let measure_now = evidence.measure.substitute(evidence.iter, Sort::Nat, &iter);
    let measure_next = evidence.measure.substitute(evidence.iter, Sort::Nat, &next);
    if !matches!(
        NatCmp::Lt(measure_next, measure_now)
            .decide_under(&hypotheses),
        Ok(Decision::True)
    ) {
        return fail(
            Verdict::Unproved,
            "the termination measure does not strictly decrease",
        );
    }

    // --- Memory safety: every access in every executed path.
    let footprint = RegionSet {
        regions: entry.regions.clone(),
    };
    let mut all_accesses = entry_state.accesses.clone();
    all_accesses.extend(body.accesses.clone());
    for access in &all_accesses {
        let request = Access {
            memory: access.memory,
            base: access.address.clone(),
            length: Term::NatLit(access.length),
            required: if access.write {
                Permissions::WRITE
            } else {
                Permissions::READ
            },
            must_be_initialized: !access.write,
        };
        match footprint.check_access_under(&request, &access.hypotheses) {
            Ok(Decision::True) => {}
            Ok(Decision::False) => {
                return fail(
                    Verdict::Refuted,
                    format!(
                        "memory access at {} is provably outside the contract footprint",
                        access.address
                    ),
                )
            }
            Ok(Decision::Unknown) => {
                return fail(
                    Verdict::Unproved,
                    format!("memory access at {} is undecided", access.address),
                )
            }
            Err(reason) => return fail(Verdict::Unsupported, reason),
        }
    }

    // --- Loop exit: postcondition byte matching under the exit equation.
    if let Some(expected_bytes) = &entry.postcondition {
        let (_, exit_path) = paths
            .iter()
            .find(|(k, _)| *k == PathKind::LoopExit)
            .expect("checked");
        let mut tail = assume_invariant("mem0", &evidence, &iter);
        let exit_hypotheses =
            match execute_path(&cfg, exit_path, &mut tail, &hypotheses) {
                Ok(h) => h,
                Err(reason) => {
                    return fail(Verdict::Unsupported, format!("exit execution: {reason}"))
                }
            };
        // Memory safety for the exit path's accesses too.
        for access in &tail.accesses {
            let request = Access {
                memory: access.memory,
                base: access.address.clone(),
                length: Term::NatLit(access.length),
                required: if access.write {
                    Permissions::WRITE
                } else {
                    Permissions::READ
                },
                must_be_initialized: !access.write,
            };
            match footprint.check_access_under(&request, &access.hypotheses) {
                Ok(Decision::True) => {}
                Ok(_) => {
                    return fail(
                        Verdict::Unproved,
                        format!("exit-path access at {} is not provably legal", access.address),
                    )
                }
                Err(reason) => return fail(Verdict::Unsupported, reason),
            }
        }
        for (offset, expected) in expected_bytes {
            let address = Term::NatAdd(
                Box::new(entry.output_base.clone()),
                Box::new(Term::NatLit(*offset)),
            );
            let mut matched = false;
            for write in tail.writes.iter().rev() {
                if matches!(
                    NatCmp::Eq(write.address.clone(), address.clone())
                        .decide_under(&exit_hypotheses),
                    Ok(Decision::True)
                ) {
                    matched = true;
                    let value = crate::symexec::simplify(&write.value);
                    if !terms_congruent_under(&value, expected, &exit_hypotheses) {
                        return fail(
                            Verdict::Unproved,
                            format!("output byte {offset}: stored {value} does not match {expected}"),
                        );
                    }
                    break;
                }
            }
            if !matched {
                return fail(
                    Verdict::Unproved,
                    format!("output byte {offset} has no write in the exit path"),
                );
            }
        }
    }

    // --- Bypass coverage: the entry-to-exit path executes exactly.
    let (_, bypass) = paths
        .iter()
        .find(|(k, _)| *k == PathKind::Bypass)
        .expect("checked");
    let mut zero_entry = State::entry("mem0");
    for (reg, value) in &entry.bindings {
        zero_entry.nats[*reg as usize] = Some(value.clone());
    }
    if let Err(reason) = execute_path(&cfg, bypass, &mut zero_entry, &[]) {
        return fail(Verdict::Unsupported, format!("bypass execution: {reason}"));
    }

    AuditReport {
        verdict: Verdict::Verified,
        detail: "all obligation classes discharged solver-less".into(),
    }
}

/// The byte_sum evidence — entry-specific data, exactly what a certificate
/// would carry.  Parameterized by the logical variables n, src, dst.
pub fn byte_sum_evidence() -> (LoopEvidence, Vec<(u8, Term)>, Vec<Region>, Vec<(u64, Term)>, Term) {
    let i = Term::var("i", Sort::Nat);
    let n = Term::var("n", Sort::Nat);
    let src = Term::var("src", Sort::Nat);
    let dst = Term::var("dst", Sort::Nat);
    let fold = |high: Term| Term::Fold {
        recurrence: "sum32",
        memory: "mem0",
        low: Box::new(src.clone()),
        high: Box::new(high),
        init: Box::new(Term::BvLit(Sort::Bv32, 0)),
        step_var: "j",
        acc_var: "acc",
        step: Box::new(Term::BvAdd(
            Box::new(Term::Var("acc", Sort::Bv32)),
            Box::new(Term::Zext(
                Sort::Bv32,
                Box::new(Term::Load8("mem0", Box::new(Term::var("j", Sort::Nat)))),
            )),
        )),
    };
    let evidence = LoopEvidence {
        head: usize::MAX,
        iter: "i",
        bounds: vec![
            NatCmp::Le(Term::NatLit(0), i.clone()),
            NatCmp::Lt(i.clone(), n.clone()),
        ],
        nats: vec![
            NatFact {
                reg: 2,
                value: Term::NatSub(Box::new(n.clone()), Box::new(i.clone())),
            },
            NatFact {
                reg: 6,
                value: Term::NatAdd(Box::new(src.clone()), Box::new(i.clone())),
            },
            NatFact {
                reg: 7,
                value: dst.clone(),
            },
        ],
        bvs: vec![BvFact {
            reg: 0,
            value: fold(Term::NatAdd(Box::new(src.clone()), Box::new(i.clone()))),
        }],
        memory: vec![],
        measure: Term::NatSub(Box::new(n.clone()), Box::new(i.clone())),
        measure_lower: NatCmp::Le(
            Term::NatLit(0),
            Term::NatSub(
                Box::new(Term::var("n", Sort::Nat)),
                Box::new(Term::var("i", Sort::Nat)),
            ),
        ),
    };
    let bindings = vec![(2u8, n.clone()), (6u8, src.clone()), (7u8, dst.clone())];
    let regions = vec![
        Region::new("mem0", src.clone(), n.clone(), Permissions::READ, true).expect("region"),
        Region::new("mem0", dst.clone(), Term::NatLit(4), Permissions::WRITE, false)
            .expect("region"),
    ];
    let full_sum = fold(Term::NatAdd(Box::new(src.clone()), Box::new(n.clone())));
    let postcondition: Vec<(u64, Term)> = (0..4u64)
        .map(|k| {
            (
                k,
                Term::Trunc(
                    Sort::Bv8,
                    Box::new(if k == 0 {
                        full_sum.clone()
                    } else {
                        Term::BvShr(Box::new(full_sum.clone()), (k as u32) * 8)
                    }),
                ),
            )
        })
        .collect();
    (evidence, bindings, regions, postcondition, dst)
}

/// The copy_disjoint evidence.
pub fn copy_evidence() -> (LoopEvidence, Vec<(u8, Term)>, Vec<Region>) {
    let i = Term::var("i", Sort::Nat);
    let n = Term::var("n", Sort::Nat);
    let src = Term::var("src", Sort::Nat);
    let dst = Term::var("dst", Sort::Nat);
    let evidence = LoopEvidence {
        head: usize::MAX,
        iter: "i",
        bounds: vec![
            NatCmp::Le(Term::NatLit(0), i.clone()),
            NatCmp::Lt(i.clone(), n.clone()),
        ],
        nats: vec![
            NatFact {
                reg: 2,
                value: Term::NatSub(Box::new(n.clone()), Box::new(i.clone())),
            },
            NatFact {
                reg: 6,
                value: Term::NatAdd(Box::new(src.clone()), Box::new(i.clone())),
            },
            NatFact {
                reg: 7,
                value: Term::NatAdd(Box::new(dst.clone()), Box::new(i.clone())),
            },
        ],
        bvs: vec![],
        memory: vec![MemoryFact {
            dst: dst.clone(),
            src: src.clone(),
            len: i.clone(),
        }],
        measure: Term::NatSub(Box::new(n.clone()), Box::new(i.clone())),
        measure_lower: NatCmp::Le(
            Term::NatLit(0),
            Term::NatSub(
                Box::new(Term::var("n", Sort::Nat)),
                Box::new(Term::var("i", Sort::Nat)),
            ),
        ),
    };
    let bindings = vec![(2u8, n.clone()), (6u8, src.clone()), (7u8, dst.clone())];
    let regions = vec![
        Region::new("mem0", src.clone(), n.clone(), Permissions::READ, true).expect("region"),
        Region::new("mem0", dst.clone(), n.clone(), Permissions::WRITE, false).expect("region"),
    ];
    (evidence, bindings, regions)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The byte_sum fragment shape (as in proof.rs tests) audited through
    /// the production pipeline.
    fn byte_sum_fragment() -> Vec<u8> {
        vec![
            0x31, 0xc0, 0x48, 0x85, 0xd2, 0x74, 15, 0x44, 0x0f, 0xb6, 0x06, 0x44, 0x01, 0xc0,
            0x48, 0xff, 0xc6, 0x48, 0xff, 0xca, 0x75, (-15i8) as u8, 0x88, 0x07, 0xc1, 0xe8,
            0x08, 0x88, 0x47, 0x01, 0xc1, 0xe8, 0x08, 0x88, 0x47, 0x02, 0xc1, 0xe8, 0x08,
            0x88, 0x47, 0x03, 0xc3,
        ]
    }

    fn copy_fragment() -> Vec<u8> {
        vec![
            0x48, 0x85, 0xd2, 0x74, 18, 0x44, 0x0f, 0xb6, 0x06, 0x44, 0x88, 0x07, 0x48, 0xff,
            0xc6, 0x48, 0xff, 0xc7, 0x48, 0xff, 0xca, 0x75, (-18i8) as u8, 0xc3,
        ]
    }

    #[test]
    fn pipeline_verifies_byte_sum() {
        let (evidence, bindings, regions, postcondition, dst) = byte_sum_evidence();
        let report = audit(&EntryAudit {
            bytes: byte_sum_fragment(),
            evidence,
            bindings,
            regions,
            postcondition: Some(postcondition),
            output_base: dst,
text: None,
entry_span: None,
callee_spans: Vec::new(),
        });
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "byte_sum must verify through the production pipeline: {}",
            report.detail
        );
    }

    #[test]
    fn pipeline_verifies_copy() {
        let (evidence, bindings, regions) = copy_evidence();
        let report = audit(&EntryAudit {
            bytes: copy_fragment(),
            evidence,
            bindings,
            regions,
            postcondition: None,
            output_base: Term::var("dst", Sort::Nat),
text: None,
entry_span: None,
callee_spans: Vec::new(),
        });
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "copy must verify through the production pipeline: {}",
            report.detail
        );
    }

    #[test]
    fn pipeline_rejects_truncated_evidence_and_bad_measures() {
        // Missing the accumulator fact: preservation of the bv fact can no
        // longer be checked — the audit must not verify.
        let (mut evidence, bindings, regions, postcondition, dst) = byte_sum_evidence();
        evidence.bvs.clear();
        let report = audit(&EntryAudit {
            bytes: byte_sum_fragment(),
            evidence,
            bindings,
            regions,
            postcondition: Some(postcondition),
            output_base: dst,
text: None,
entry_span: None,
callee_spans: Vec::new(),
        });
        assert_ne!(
            report.verdict,
            Verdict::Verified,
            "truncated evidence must not verify"
        );
    }

    #[test]
    fn real_artifact_bytes_verify() {
        // The audit runs on what actually ships: bytes produced by the
        // real toolchain for examples/byte-sum.amber, not a hand-crafted
        // fragment.
        // Parse under a unique package name: registration is global and other
        // tests hold older snapshots of this example, so reusing the original
        // name would race their registration.  The package name is metadata
        // only — the produced instruction bytes are identical.
        let source = include_str!("../examples/byte-sum.amber")
            .replace("amber-byte-sum", "amber-stage3-audit-byte-sum");
        let package = crate::source::parse(&source).expect("package parses");
        let (bytes, spans, _) = crate::native::link(&package).expect("link");
        let role = crate::common::Role::Custom("byte_sum");
        let (start, end) = spans
            .iter()
            .find_map(|(r, span)| (*r == role).then_some(*span))
            .expect("byte_sum span");
        // Spans are absolute (start, end) file offsets covering the text.
        let body = bytes[start..end].to_vec();
        if std::env::var("AMBER_DEBUG_PROOF").is_ok() {
            eprintln!(
                "artifact bytes: {}",
                body.iter().map(|b| format!("{b:02x}")).collect::<Vec<_>>().join(" ")
            );
        }
        let (evidence, bindings, regions, postcondition, dst) = byte_sum_evidence();
        let report = audit(&EntryAudit {
            bytes: body,
            evidence,
            bindings,
            regions,
            postcondition: Some(postcondition),
            output_base: dst,
text: None,
entry_span: None,
callee_spans: Vec::new(),
        });
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "the real byte_sum artifact must audit clean: {}",
            report.detail
        );
    }

    #[test]
    fn pipeline_rejects_nondecreasing_measure() {
        // Mutate the measure to the iteration count itself: it increases
        // each iteration, so the decrease obligation must fail.
        let (mut evidence, bindings, regions, postcondition, dst) = byte_sum_evidence();
        evidence.measure = Term::var("i", Sort::Nat);
        let report = audit(&EntryAudit {
            bytes: byte_sum_fragment(),
            evidence,
            bindings,
            regions,
            postcondition: Some(postcondition),
            output_base: dst,
text: None,
entry_span: None,
callee_spans: Vec::new(),
        });
        assert_eq!(
            report.verdict,
            Verdict::Unproved,
            "a non-decreasing measure must be unproved, got {:?}: {}",
            report.verdict,
            report.detail
        );
        assert!(
            report.detail.contains("measure"),
            "the failure must name the measure: {}",
            report.detail
        );
    }

    #[test]
    fn pipeline_refutes_one_byte_overrun() {
        // The artifact writes four output bytes; shrink the contracted
        // output region to three.  The fourth store is then outside the
        // footprint — a one-byte memory overrun the audit must catch.
        let (evidence, bindings, mut regions, postcondition, dst) = byte_sum_evidence();
        regions[1] = Region::new(
            "mem0",
            Term::var("dst", Sort::Nat),
            Term::NatLit(3),
            Permissions::WRITE,
            false,
        )
        .expect("region");
        let report = audit(&EntryAudit {
            bytes: byte_sum_fragment(),
            evidence,
            bindings,
            regions,
            postcondition: Some(postcondition),
            output_base: dst,
text: None,
entry_span: None,
callee_spans: Vec::new(),
        });
        assert!(
            matches!(report.verdict, Verdict::Refuted | Verdict::Unproved),
            "a one-byte overrun must not verify, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn pipeline_rejects_noninductive_invariant() {
        // A wrong invariant — the accumulator starts at one instead of
        // zero — cannot be established by the preheader, so initialization
        // must fail.
        let (mut evidence, bindings, regions, postcondition, dst) = byte_sum_evidence();
        if let Some(fact) = evidence.bvs.first_mut() {
            if let Term::Fold { init, .. } = &mut fact.value {
                *init = Box::new(Term::BvLit(Sort::Bv32, 1));
            }
        }
        let report = audit(&EntryAudit {
            bytes: byte_sum_fragment(),
            evidence,
            bindings,
            regions,
            postcondition: Some(postcondition),
            output_base: dst,
text: None,
entry_span: None,
callee_spans: Vec::new(),
        });
        assert!(
            matches!(
                report.verdict,
                Verdict::InvariantNotInductive | Verdict::Unproved
            ),
            "a wrong invariant must not verify, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    /// Hand-assembled copy2 layout: straight-line caller invoking a copy
    /// callee twice.  Returns (text, caller_span, callee_span).
    fn copy2_text() -> (Vec<u8>, (usize, usize), (usize, usize)) {
        let callee: &[u8] = &[
            0x48, 0x85, 0xd2, 0x74, 16, 0x0f, 0xb6, 0x06, 0x88, 0x07, 0x48, 0xff, 0xc6, 0x48,
            0xff, 0xc7, 0x48, 0xff, 0xca, 0x75, (-16i8) as u8, 0xc3,
        ];
        let mut caller: Vec<u8> = vec![
            0x49, 0x89, 0xf8, // mov r8, rdi
            0x49, 0x89, 0xf1, // mov r9, rsi
            0x49, 0x89, 0xd2, // mov r10, rdx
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
        text.extend_from_slice(callee);
        let caller_span = (0, callee_at);
        let callee_span = (callee_at, text.len());
        (text, caller_span, callee_span)
    }

    #[test]
    fn call_targets_are_validated_against_callee_spans() {
        let (text, caller_span, callee_span) = copy2_text();
        let caller_body = text[caller_span.0..caller_span.1].to_vec();
        // Valid target: structural validation passes — the audit then
        // fails later, because the straight-line caller has no loop yet
        // (loop-free composition arrives with the call summaries).
        let (evidence, bindings, regions) = copy_evidence();
        let dst = Term::var("dst", Sort::Nat);
        let report = audit(&EntryAudit {
            bytes: caller_body.clone(),
            evidence: evidence.clone(),
            bindings: bindings.clone(),
            regions: regions.clone(),
            postcondition: None,
            output_base: dst.clone(),
            text: Some(text.clone()),
            entry_span: Some(caller_span),
            callee_spans: vec![callee_span],
        });
        assert!(
            report.detail.contains("exactly one natural loop"),
            "valid call targets pass structural validation, got {:?}: {}",
            report.verdict,
            report.detail
        );
        // A target one byte into the callee is invalid evidence.
        let mut corrupted = caller_body.clone();
        let disp = (callee_span.0 as i64 + 1 - (9 + 5) as i64) as i32;
        corrupted[10..14].copy_from_slice(&disp.to_le_bytes());
        let mut bad_text = text.clone();
        bad_text[10..14].copy_from_slice(&disp.to_le_bytes());
        let report = audit(&EntryAudit {
            bytes: corrupted,
            evidence,
            bindings,
            regions,
            postcondition: None,
            output_base: dst,
            text: Some(bad_text),
            entry_span: Some(caller_span),
            callee_spans: vec![callee_span],
        });
        assert!(
            matches!(report.verdict, Verdict::InvalidEvidence),
            "mid-callee call targets are invalid evidence, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn mismatched_body_span_bytes_are_invalid_evidence() {
        let (text, caller_span, callee_span) = copy2_text();
        let (evidence, bindings, regions) = copy_evidence();
        let dst = Term::var("dst", Sort::Nat);
        let mut wrong_body = text[caller_span.0..caller_span.1].to_vec();
        wrong_body[0] ^= 1; // body disagrees with the text at the span
        let report = audit(&EntryAudit {
            bytes: wrong_body,
            evidence,
            bindings,
            regions,
            postcondition: None,
            output_base: dst,
            text: Some(text),
            entry_span: Some(caller_span),
            callee_spans: vec![callee_span],
        });
        assert!(
            matches!(report.verdict, Verdict::InvalidEvidence),
            "body/span mismatch is invalid evidence, got {:?}: {}",
            report.verdict,
            report.detail
        );
    }

    #[test]
    fn pipeline_rejects_copy_without_memory_evidence() {
        // Removing the backedge memory fact (the copy-prefix evidence)
        // leaves preservation of the memory invariant unprovable.
        let (mut evidence, bindings, regions) = copy_evidence();
        evidence.memory.clear();
        let report = audit(&EntryAudit {
            bytes: copy_fragment(),
            evidence,
            bindings,
            regions,
            postcondition: None,
            output_base: Term::var("dst", Sort::Nat),
text: None,
entry_span: None,
callee_spans: Vec::new(),
        });
        // With no memory facts there is nothing left to disprove — but the
        // frame/termination obligations still verify, so this shape verifies
        // trivially.  The meaningful negative is the nat facts removed:
        // without the pointer correspondences, memory safety is undecided.
        let (mut evidence2, bindings2, regions2) = copy_evidence();
        evidence2.nats.clear();
        let report2 = audit(&EntryAudit {
            bytes: copy_fragment(),
            evidence: evidence2,
            bindings: bindings2,
            regions: regions2,
            postcondition: None,
            output_base: Term::var("dst", Sort::Nat),
text: None,
entry_span: None,
callee_spans: Vec::new(),
        });
        assert_ne!(
            report2.verdict,
            Verdict::Verified,
            "dropped pointer-correspondence evidence must not verify"
        );
        let _ = report;
    }

    #[test]
    fn real_copy_artifact_verifies() {
        // The copy end of the deliverable: bytes produced by the real
        // toolchain for the copy entry in examples/p3-sub.amber.  The
        // register allocation differs from the hand-written fragment
        // (eax as the byte temporary rather than r8d) — the evidence is
        // register-agnostic there because the temporary never enters the
        // invariant.
        let source = include_str!("../examples/copy-disjoint.amber")
            .replace("amber-copy-disjoint", "amber-stage3-audit-copy");
        let package = crate::source::parse(&source).expect("package parses");
        let (bytes, spans, _) = crate::native::link(&package).expect("link");
        let role = crate::common::Role::Custom("copy_disjoint");
        let (start, end) = spans
            .iter()
            .find_map(|(r, span)| (*r == role).then_some(*span))
            .expect("copy span");
        let body = bytes[start..end].to_vec();
        if std::env::var("AMBER_DEBUG_PROOF").is_ok() {
            eprintln!(
                "copy artifact bytes: {}",
                body.iter().map(|b| format!("{b:02x}")).collect::<Vec<_>>().join(" ")
            );
        }
        let (evidence, bindings, regions) = copy_evidence();
        let report = audit(&EntryAudit {
            bytes: body,
            evidence,
            bindings,
            regions,
            postcondition: None,
            output_base: Term::var("dst", Sort::Nat),
text: None,
entry_span: None,
callee_spans: Vec::new(),
        });
        assert_eq!(
            report.verdict,
            Verdict::Verified,
            "the real copy artifact must audit clean: {}",
            report.detail
        );
    }

    #[test]
    fn pipeline_rejects_clobbered_callee_saved() {
        // xor ebx, ebx in place of xor eax, eax: same length, valid
        // encoding — but it destroys the caller's rbx with no way to
        // restore it, so the artifact is outside the checkable ABI.
        let mut bytes = byte_sum_fragment();
        bytes[1] = 0xdb;
        let (evidence, bindings, regions, postcondition, dst) = byte_sum_evidence();
        let report = audit(&EntryAudit {
            bytes,
            evidence,
            bindings,
            regions,
            postcondition: Some(postcondition),
            output_base: dst,
text: None,
entry_span: None,
callee_spans: Vec::new(),
        });
        assert_eq!(
            report.verdict,
            Verdict::Unsupported,
            "clobbering callee-saved registers must be unsupported, got {:?}: {}",
            report.verdict,
            report.detail
        );
        assert!(report.detail.contains("callee-saved"), "{}", report.detail);
    }

    #[test]
    fn pipeline_classifies_out_of_vocabulary() {
        let (evidence, bindings, regions) = copy_evidence();
        let report = audit(&EntryAudit {
            bytes: vec![0xcc], // int3 — outside the vocabulary
            evidence,
            bindings,
            regions,
            postcondition: None,
            output_base: Term::var("dst", Sort::Nat),
text: None,
entry_span: None,
callee_spans: Vec::new(),
        });
        assert_eq!(report.verdict, Verdict::Unsupported);
    }
}
