//! Loop-proof evidence and solver-less checking (Stage 3, B3/B4 driver).
//!
//! The architecture follows the design document exactly:
//!
//! - Loop heads are cut points.  Removing back edges leaves a DAG; every
//!   maximal path in that DAG is one of: entry→head (initialization),
//!   head→head (preservation), head→exit, entry→exit (bypass).  Covering
//!   all four covers every edge and every exit — the B2/B3 completion
//!   condition.
//! - The invariant is evidence, parameterized by the iteration variable.
//!   The checker never invents it; `verify` may search, `audit` only checks.
//! - Machine/integer correspondence is explicit: `BvToNat` of a register
//!   value rewrites to its natural interpretation only because the
//!   interpretation is exact.
//!
//! Nothing here is algorithm-specific: the sum shape appears only in test
//! evidence, never in the checker.

use crate::logic::{Decision, NatCmp, Sort, Term};
use crate::symexec::{simplify, State};
use crate::x86::{build_cfg, Cfg, Insn, Placed};
use std::collections::BTreeMap;

/// A register fact in an invariant or contract: the register's unsigned
/// value equals this natural term, parameterized by the iteration variable.
#[derive(Debug, Clone)]
pub struct NatFact {
    pub reg: u8,
    pub value: Term,
}

/// A bitvector fact: the low 32 bits of the register equal this bv32 term
/// (the shape of accumulator invariants).
#[derive(Debug, Clone)]
pub struct BvFact {
    pub reg: u8,
    pub value: Term,
}

/// Loop-invariant evidence, parameterized by the iteration variable `iter`
/// (a natural).  Bounds are nat comparisons over terms in `iter` and the
/// entry parameters; register facts pin the correspondence.
#[derive(Debug, Clone)]
pub struct LoopEvidence {
    /// Block index of the loop head in the CFG.
    pub head: usize,
    /// Iteration variable name — the number of completed iterations.
    pub iter: &'static str,
    /// Bounds, e.g. 0 <= i and i <= n.
    pub bounds: Vec<NatCmp>,
    /// Natural register correspondences at the head.
    pub nats: Vec<NatFact>,
    /// Bitvector (low-32) correspondences at the head.
    pub bvs: Vec<BvFact>,
    /// Termination measure in `iter`; must decrease strictly each iteration
    /// and be bounded below.
    pub measure: Term,
    /// Lower bound of the measure, typically 0 <= measure.
    pub measure_lower: NatCmp,
}

/// Entry bindings: which registers carry which contract parameters at the
/// entry point (from the ABI).  `src`/`n`-shaped parameters are logical
/// variables referenced throughout the evidence.
#[derive(Debug, Clone)]
pub struct EntryBindings {
    /// Natural interpretation per register at entry, e.g. rdx = n.
    pub nats: Vec<NatFact>,
}

/// Rewrite `BvToNat` applications using exact natural interpretations: if
/// the bitvector term inside is exactly a register value with a natural
/// correspondence, the readback is that natural.  This is the single place
/// where machine integers and mathematical integers meet, and it is exact
/// because the correspondence itself is exact.
pub fn rewrite_readbacks(term: &Term, nats: &[Option<Term>; 16], regs: &[Term; 16]) -> Term {
    match term {
        Term::BvToNat(inner) => {
            // Is the inner term exactly some register's current value?
            for (index, reg_value) in regs.iter().enumerate() {
                if inner.as_ref() == reg_value {
                    if let Some(nat) = &nats[index] {
                        return nat.clone();
                    }
                }
            }
            Term::BvToNat(Box::new(rewrite_readbacks(inner, nats, regs)))
        }
        Term::NatAdd(a, b) => Term::NatAdd(
            Box::new(rewrite_readbacks(a, nats, regs)),
            Box::new(rewrite_readbacks(b, nats, regs)),
        ),
        Term::NatSub(a, b) => Term::NatSub(
            Box::new(rewrite_readbacks(a, nats, regs)),
            Box::new(rewrite_readbacks(b, nats, regs)),
        ),
        Term::NatScale(k, inner) => {
            Term::NatScale(*k, Box::new(rewrite_readbacks(inner, nats, regs)))
        }
        Term::Zext(s, inner) => Term::Zext(*s, Box::new(rewrite_readbacks(inner, nats, regs))),
        Term::Trunc(s, inner) => Term::Trunc(*s, Box::new(rewrite_readbacks(inner, nats, regs))),
        Term::NatToBv(s, inner) => {
            Term::NatToBv(*s, Box::new(rewrite_readbacks(inner, nats, regs)))
        }
        Term::BvAdd(a, b) => Term::BvAdd(
            Box::new(rewrite_readbacks(a, nats, regs)),
            Box::new(rewrite_readbacks(b, nats, regs)),
        ),
        Term::BvSub(a, b) => Term::BvSub(
            Box::new(rewrite_readbacks(a, nats, regs)),
            Box::new(rewrite_readbacks(b, nats, regs)),
        ),
        Term::BvXor(a, b) => Term::BvXor(
            Box::new(rewrite_readbacks(a, nats, regs)),
            Box::new(rewrite_readbacks(b, nats, regs)),
        ),
        Term::BvAnd(a, b) => Term::BvAnd(
            Box::new(rewrite_readbacks(a, nats, regs)),
            Box::new(rewrite_readbacks(b, nats, regs)),
        ),
        Term::BvShr(inner, amount) => {
            Term::BvShr(Box::new(rewrite_readbacks(inner, nats, regs)), *amount)
        }
        Term::Load8(memory, index) => {
            Term::Load8(memory, Box::new(rewrite_readbacks(index, nats, regs)))
        }
        other => other.clone(),
    }
}

/// Instantiate invariant evidence at a specific iteration count: substitute
/// the concrete iteration term for the iteration variable everywhere.
impl LoopEvidence {
    pub fn instantiate_nats(&self, iter_value: &Term) -> Vec<NatFact> {
        self.nats
            .iter()
            .map(|fact| NatFact {
                reg: fact.reg,
                value: fact.value.substitute(self.iter, Sort::Nat, iter_value),
            })
            .collect()
    }

    pub fn instantiate_bvs(&self, iter_value: &Term) -> Vec<BvFact> {
        self.bvs
            .iter()
            .map(|fact| BvFact {
                reg: fact.reg,
                value: fact.value.substitute(self.iter, Sort::Nat, iter_value),
            })
            .collect()
    }

    /// The bounds as hypotheses at a given iteration.
    pub fn hypotheses(&self, iter_value: &Term) -> Vec<NatCmp> {
        self.bounds
            .iter()
            .map(|bound| match bound {
                NatCmp::Le(a, b) => NatCmp::Le(
                    a.substitute(self.iter, Sort::Nat, iter_value),
                    b.substitute(self.iter, Sort::Nat, iter_value),
                ),
                NatCmp::Lt(a, b) => NatCmp::Lt(
                    a.substitute(self.iter, Sort::Nat, iter_value),
                    b.substitute(self.iter, Sort::Nat, iter_value),
                ),
                NatCmp::Eq(a, b) => NatCmp::Eq(
                    a.substitute(self.iter, Sort::Nat, iter_value),
                    b.substitute(self.iter, Sort::Nat, iter_value),
                ),
            })
            .collect()
    }
}

/// A path through the CFG as a sequence of block indices.
#[derive(Debug, Clone)]
pub struct Path {
    pub blocks: Vec<usize>,
}

/// The four path kinds over the loop-cut DAG.
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum PathKind {
    Initialization,
    Preservation,
    LoopExit,
    Bypass,
}

/// Enumerate every maximal path in the DAG formed by removing back edges.
/// Returns paths partitioned by kind.  The DAG is exact: cycle-free by
/// construction, so enumeration terminates.
pub fn enumerate_paths(cfg: &Cfg) -> Vec<(PathKind, Path)> {
    // Edges with back edges removed.
    let back: Vec<(usize, usize)> = cfg
        .loops
        .iter()
        .map(|l| (l.latch, l.head))
        .collect();
    let forward: Vec<(usize, usize)> = cfg
        .edges
        .iter()
        .filter(|e| !back.contains(e))
        .cloned()
        .collect();
    let heads: Vec<usize> = cfg.loops.iter().map(|l| l.head).collect();
    let is_head = |b: usize| heads.contains(&b);
    let is_exit = |b: usize| cfg.exits.contains(&b);

    let mut result = Vec::new();
    // DFS every simple path starting at block 0 or at a loop head, stopping
    // at loop heads and exits.
    let mut work: Vec<Vec<usize>> = vec![vec![0]];
    for &head in &heads {
        work.push(vec![head]);
    }
    while let Some(path) = work.pop() {
        let last = *path.last().expect("non-empty path");
        let at_head_cut = is_head(last) && path.len() > 1;
        let at_exit = is_exit(last);
        if at_head_cut || at_exit {
            let first = path[0];
            let kind = if is_head(first) && at_head_cut {
                PathKind::Preservation
            } else if is_head(first) && at_exit {
                PathKind::LoopExit
            } else if !is_head(first) && at_head_cut {
                PathKind::Initialization
            } else {
                PathKind::Bypass
            };
            result.push((kind, Path { blocks: path }));
            // A path ending at a head can also continue through the head
            // into the loop body — the head itself is not a dead end.
            // Those continuations are separate paths starting at the head,
            // already seeded.  But preservation needs the back edge: extend
            // head-cut paths that end at their OWN start head?  No — a
            // path entry→head ends here; the preservation path starts at
            // the head and re-ends there via the back edge, handled below.
            if at_exit {
                continue;
            }
            // Fall through: also extend past the head into the body so that
            // entry→head→...→head preservation-with-entry is not needed;
            // we do NOT extend, because continuation paths start at heads.
            continue;
        }
        // Extend along forward edges, plus back edges out of a latch when
        // the path started at the same head (preservation shape).
        let mut extended = false;
        for &(a, b) in &forward {
            if a == last && !path.contains(&b) {
                let mut next = path.clone();
                next.push(b);
                work.push(next);
                extended = true;
            }
        }
        for &(latch, head) in &back {
            if latch == last && path[0] == head {
                let mut next = path.clone();
                next.push(head);
                let kind = PathKind::Preservation;
                result.push((kind, Path { blocks: next }));
                extended = true;
            }
        }
        if !extended && !at_exit {
            // Dead end that is neither head nor exit: in a well-formed CFG
            // this cannot happen because every block end is covered.  If it
            // does, the CFG construction has already rejected it.
        }
    }
    result
}

/// Execute the straight-line instruction content of a path, skipping
/// control-flow terminators (the driver resolves branches itself).
/// `hypotheses` are in scope for access obligations and readbacks.
pub fn execute_path(
    cfg: &Cfg,
    path: &Path,
    state: &mut State,
    hypotheses: &[NatCmp],
) -> Result<(), String> {
    // A preservation path ends with the repeated head block as the back-edge
    // target marker — a control-flow annotation, not a second execution.
    // Executing it twice would simulate two iterations.
    let executable = if path.blocks.len() > 1 && path.blocks.last() == path.blocks.first() {
        &path.blocks[..path.blocks.len() - 1]
    } else {
        &path.blocks[..]
    };
    for (position, &block) in executable.iter().enumerate() {
        for placed in &cfg.blocks[block].instructions {
            let is_last = position == path.blocks.len() - 1
                && placed.offset
                    == cfg.blocks[block]
                        .instructions
                        .last()
                        .expect("non-empty")
                        .offset;
            let _ = is_last;
            match &placed.insn {
                Insn::Jz { .. } | Insn::Jnz { .. } | Insn::Jmp { .. } | Insn::Ret => {
                    // Control transfers are resolved by the driver, but any
                    // branch in a NON-terminator position means the path is
                    // inconsistent with the CFG — unreachable by construction.
                }
                other => state.step(other, placed.offset, hypotheses)?,
            }
        }
    }
    Ok(())
}

/// Construct the symbolic state at a loop head from invariant evidence:
/// registers pinned by the invariant's correspondences, everything else
/// unknown.  This is the assume side of preservation — sound because the
/// invariant quantifies over every reachable head state.
pub fn assume_invariant(entry_memory: &'static str, evidence: &LoopEvidence, iter: &Term) -> State {
    let mut state = State::entry(entry_memory);
    for fact in evidence.instantiate_nats(iter) {
        state.nats[fact.reg as usize] = Some(fact.value.clone());
    }
    for fact in evidence.instantiate_bvs(iter) {
        // The register's low32 is the fact value; the full register is its
        // zero-extension (32-bit write rule) — represent directly.
        state.regs[fact.reg as usize] =
            Term::Zext(Sort::Bv64, Box::new(fact.value.clone()));
    }
    state
}

/// Check that a state satisfies the invariant at a given iteration: every
/// register correspondence must agree.  Three-valued per fact; the
/// conjunction is True only when all are True.
pub fn invariant_holds(
    state: &State,
    evidence: &LoopEvidence,
    iter: &Term,
    hypotheses: &[NatCmp],
) -> Result<Decision, String> {
    let mut unknown = false;
    for fact in evidence.instantiate_nats(iter) {
        let Some(actual) = &state.nats[fact.reg as usize] else {
            return Ok(if fact_is_vacuous_zero(&fact.value) {
                // A register the invariant pins but execution never
                // interpreted as a natural: the correspondence may still
                // hold structurally through the bv value — checked below.
                Decision::Unknown
            } else {
                Decision::Unknown
            });
        };
        match NatCmp::Eq(actual.clone(), fact.value.clone()).decide_under(hypotheses)? {
            Decision::True => {}
            Decision::False => return Ok(Decision::False),
            Decision::Unknown => unknown = true,
        }
    }
    for fact in evidence.instantiate_bvs(iter) {
        // Compare low32 of the actual register with the fact value, after
        // readback rewriting and simplification.
        let actual = simplify(&Term::Trunc(
            Sort::Bv32,
            Box::new(state.regs[fact.reg as usize].clone()),
        ));
        let rewritten = rewrite_readbacks(&actual, &state.nats, &state.regs);
        let simplified = simplify(&rewritten);
        let expected = simplify(&fact.value);
        if terms_congruent(&simplified, &expected) {
            continue;
        }
        // Structural mismatch: try the fold-unfold congruence — the one
        // step expansion at the upper end, which is the shape preservation
        // obligations take.
        if fold_congruent(&simplified, &expected) {
            continue;
        }
        if std::env::var("AMBER_DEBUG_PROOF").is_ok() {
            eprintln!("bv fact mismatch:
  actual   = {simplified}
  expected = {expected}");
        }
        unknown = true;
    }
    Ok(if unknown {
        Decision::Unknown
    } else {
        Decision::True
    })
}

fn fact_is_vacuous_zero(_term: &Term) -> bool {
    false
}

/// Pairwise term congruence: structural recursion with exact linear
/// equality at natural positions.  This is the equality the checker
/// trusts — exact for the linear fragment, structural elsewhere, and
/// never guessed: positions that are neither structurally identical nor
/// linearly decidable are not congruent.
pub fn terms_congruent(a: &Term, b: &Term) -> bool {
    if a == b {
        return true;
    }
    if a.sort() == Sort::Nat && b.sort() == Sort::Nat {
        return crate::logic::nats_linearly_equal(a, b);
    }
    match (a, b) {
        (Term::Zext(s1, x), Term::Zext(s2, y)) => s1 == s2 && terms_congruent(x, y),
        (Term::Trunc(s1, x), Term::Trunc(s2, y)) => s1 == s2 && terms_congruent(x, y),
        (Term::NatToBv(s1, x), Term::NatToBv(s2, y)) => s1 == s2 && terms_congruent(x, y),
        (Term::BvAdd(x1, y1), Term::BvAdd(x2, y2))
        | (Term::BvSub(x1, y1), Term::BvSub(x2, y2))
        | (Term::BvXor(x1, y1), Term::BvXor(x2, y2))
        | (Term::BvAnd(x1, y1), Term::BvAnd(x2, y2)) => {
            terms_congruent(x1, x2) && terms_congruent(y1, y2)
        }
        (Term::BvShr(x, k1), Term::BvShr(y, k2)) => k1 == k2 && terms_congruent(x, y),
        (Term::BvToNat(x), Term::BvToNat(y)) => terms_congruent(x, y),
        (Term::Load8(m1, x), Term::Load8(m2, y)) => m1 == m2 && terms_congruent(x, y),
        (
            Term::Fold {
                recurrence: r1,
                memory: m1,
                low: l1,
                high: h1,
                init: i1,
                step_var: sv1,
                acc_var: av1,
                step: st1,
            },
            Term::Fold {
                recurrence: r2,
                memory: m2,
                low: l2,
                high: h2,
                init: i2,
                step_var: sv2,
                acc_var: av2,
                step: st2,
            },
        ) => {
            r1 == r2
                && m1 == m2
                && sv1 == sv2
                && av1 == av2
                && terms_congruent(l1, l2)
                && terms_congruent(h1, h2)
                && terms_congruent(i1, i2)
                && st1 == st2
        }
        _ => false,
    }
}

/// The fold congruence: `prefix + step` matches `fold` exactly when `fold`
/// unfolds once at the upper end into that shape.  General over recurrence
/// structure — no algorithm-specific casing.
pub fn fold_congruent(actual: &Term, expected: &Term) -> bool {
    if let Term::Fold { .. } = expected {
        if let Some((_prefix, unfolded)) = crate::logic::unfold_step_once(expected) {
            return terms_congruent(actual, &unfolded);
        }
    }
    false
}

/// The outcome categories of a check, mirroring the design taxonomy.
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum Verdict {
    Verified,
    Unproved,
    Unsupported,
    InvalidCertificate,
    InvariantNotInductive,
    Refuted,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::x86::decode_all;

    /// The byte_sum fragment from x86.rs tests, with the loop-body shape
    /// the real artifact has.
    fn byte_sum_fragment() -> Vec<u8> {
        let jz_disp = 22 - 7;
        let jnz_disp = 7i32 - 22;
        vec![
            0x31, 0xc0, 0x48, 0x85, 0xd2, 0x74, jz_disp as u8, 0x44, 0x0f, 0xb6, 0x06, 0x44,
            0x01, 0xc0, 0x48, 0xff, 0xc6, 0x48, 0xff, 0xca, 0x75, jnz_disp as i8 as u8, 0x88,
            0x07, 0xc3,
        ]
    }

    #[test]
    fn paths_cover_all_four_kinds() {
        let bytes = byte_sum_fragment();
        let placed = decode_all(&bytes).unwrap();
        let cfg = build_cfg(&placed, bytes.len()).unwrap();
        let paths = enumerate_paths(&cfg);
        let kinds: Vec<PathKind> = paths.iter().map(|(k, _)| *k).collect();
        // byte_sum: entry either bypasses the loop (jz taken, n=0) or
        // enters it; the loop iterates; the loop exits to the store tail.
        assert!(
            kinds.contains(&PathKind::Initialization),
            "entry-to-head path must exist: {kinds:?}"
        );
        assert!(
            kinds.contains(&PathKind::Preservation),
            "head-to-head path must exist: {kinds:?}"
        );
        assert!(
            kinds.contains(&PathKind::LoopExit),
            "head-to-exit path must exist: {kinds:?}"
        );
        assert!(
            kinds.contains(&PathKind::Bypass),
            "entry-to-exit bypass must exist: {kinds:?}"
        );
    }

    #[test]
    fn readback_rewrite_uses_exact_correspondence() {
        let mut state = State::entry("mem0");
        state.nats[6] = Some(Term::NatAdd(
            Box::new(Term::var("src", Sort::Nat)),
            Box::new(Term::var("i", Sort::Nat)),
        ));
        let readback = Term::BvToNat(Box::new(state.regs[6].clone()));
        let rewritten = rewrite_readbacks(&readback, &state.nats, &state.regs);
        assert_eq!(
            rewritten,
            Term::NatAdd(
                Box::new(Term::var("src", Sort::Nat)),
                Box::new(Term::var("i", Sort::Nat))
            ),
            "bv2nat of a register with exact nat correspondence must rewrite"
        );
    }

    #[test]
    fn assume_then_check_invariant_roundtrip() {
        // An invariant pinning rdx = n - i must hold of a state built by
        // assume_invariant at the same iteration.
        let evidence = LoopEvidence {
            head: 1,
            iter: "i",
            bounds: vec![
                NatCmp::Le(Term::NatLit(0), Term::var("i", Sort::Nat)),
                NatCmp::Le(Term::var("i", Sort::Nat), Term::var("n", Sort::Nat)),
            ],
            nats: vec![NatFact {
                reg: 2,
                value: Term::NatSub(
                    Box::new(Term::var("n", Sort::Nat)),
                    Box::new(Term::var("i", Sort::Nat)),
                ),
            }],
            bvs: vec![],
            measure: Term::NatSub(
                Box::new(Term::var("n", Sort::Nat)),
                Box::new(Term::var("i", Sort::Nat)),
            ),
            measure_lower: NatCmp::Le(
                Term::NatLit(0),
                Term::NatSub(
                    Box::new(Term::var("n", Sort::Nat)),
                    Box::new(Term::var("i", Sort::Nat)),
                ),
            ),
        };
        let state = assume_invariant("mem0", &evidence, &Term::var("i", Sort::Nat));
        let decision = invariant_holds(&state, &evidence, &Term::var("i", Sort::Nat), &[])
            .expect("decision");
        assert_eq!(decision, Decision::True);
    }

    /// The byte_sum accumulator invariant including the fold: the exact
    /// shape of the B4 proof obligation.
    fn sum_evidence(head: usize) -> LoopEvidence {
        let i = Term::var("i", Sort::Nat);
        let n = Term::var("n", Sort::Nat);
        let src = Term::var("src", Sort::Nat);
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
        LoopEvidence {
            head,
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
            ],
            bvs: vec![BvFact {
                reg: 0,
                value: fold(Term::NatAdd(Box::new(src.clone()), Box::new(i.clone()))),
            }],
            measure: Term::NatSub(Box::new(n), Box::new(i)),
            measure_lower: NatCmp::Le(
                Term::NatLit(0),
                Term::NatSub(
                    Box::new(Term::var("n", Sort::Nat)),
                    Box::new(Term::var("i", Sort::Nat)),
                ),
            ),
        }
    }

    #[test]
    fn accumulator_preservation_with_fold() {
        let bytes = byte_sum_fragment();
        let placed = decode_all(&bytes).unwrap();
        let cfg = build_cfg(&placed, bytes.len()).unwrap();
        let paths = enumerate_paths(&cfg);
        let (_, preservation) = paths
            .iter()
            .find(|(k, _)| *k == PathKind::Preservation)
            .expect("preservation path");
        let evidence = sum_evidence(cfg.loops[0].head);
        let i = Term::var("i", Sort::Nat);
        let mut state = assume_invariant("mem0", &evidence, &i);
        let hypotheses = evidence.hypotheses(&i);
        execute_path(&cfg, preservation, &mut state, &hypotheses).expect("execution");
        let next = Term::NatAdd(Box::new(i.clone()), Box::new(Term::NatLit(1)));
        let decision =
            invariant_holds(&state, &evidence, &next, &hypotheses).expect("decision");
        assert_eq!(
            decision,
            Decision::True,
            "the accumulator fold correspondence must be preserved across one iteration"
        );
    }

    #[test]
    fn preservation_execution_shape() {
        // Execute one iteration of the byte_sum body from the invariant
        // state and confirm rdx/rsi correspondences re-establish at i+1.
        let bytes = byte_sum_fragment();
        let placed = decode_all(&bytes).unwrap();
        let cfg = build_cfg(&placed, bytes.len()).unwrap();
        let paths = enumerate_paths(&cfg);
        let (_, preservation) = paths
            .iter()
            .find(|(k, _)| *k == PathKind::Preservation)
            .expect("preservation path");
        let evidence = LoopEvidence {
            head: cfg.loops[0].head,
            iter: "i",
            bounds: vec![
                NatCmp::Le(Term::NatLit(0), Term::var("i", Sort::Nat)),
                NatCmp::Lt(Term::var("i", Sort::Nat), Term::var("n", Sort::Nat)),
            ],
            nats: vec![
                NatFact {
                    reg: 2,
                    value: Term::NatSub(
                        Box::new(Term::var("n", Sort::Nat)),
                        Box::new(Term::var("i", Sort::Nat)),
                    ),
                },
                NatFact {
                    reg: 6,
                    value: Term::NatAdd(
                        Box::new(Term::var("src", Sort::Nat)),
                        Box::new(Term::var("i", Sort::Nat)),
                    ),
                },
            ],
            bvs: vec![],
            measure: Term::NatSub(
                Box::new(Term::var("n", Sort::Nat)),
                Box::new(Term::var("i", Sort::Nat)),
            ),
            measure_lower: NatCmp::Le(
                Term::NatLit(0),
                Term::NatSub(
                    Box::new(Term::var("n", Sort::Nat)),
                    Box::new(Term::var("i", Sort::Nat)),
                ),
            ),
        };
        let i = Term::var("i", Sort::Nat);
        let mut state = assume_invariant("mem0", &evidence, &i);
        let hypotheses = evidence.hypotheses(&i);
        execute_path(&cfg, preservation, &mut state, &hypotheses).expect("execution");
        // After one iteration the invariant must hold at i+1.
        let next = Term::NatAdd(Box::new(i.clone()), Box::new(Term::NatLit(1)));
        let decision =
            invariant_holds(&state, &evidence, &next, &hypotheses).expect("decision");
        assert_eq!(
            decision,
            Decision::True,
            "rdx/rsi correspondences must be preserved across one iteration"
        );
        // The termination measure strictly decreases: m(i+1) < m(i).
        let measure_now = evidence.measure.substitute("i", Sort::Nat, &i);
        let measure_next = evidence.measure.substitute("i", Sort::Nat, &next);
        assert_eq!(
            NatCmp::Lt(measure_next, measure_now)
                .decide_under(&hypotheses)
                .unwrap(),
            Decision::True,
            "the measure must strictly decrease"
        );
    }
}
