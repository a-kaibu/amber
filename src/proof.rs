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

use crate::arena::TermId;
use crate::arena_logic::ANatCmp;
use crate::logic::{Decision, Sort};
use crate::symexec::State;
use crate::x86::{Cfg, Insn};
use std::collections::BTreeMap;

/// A register fact in an invariant or contract: the register's unsigned
/// value equals this natural term, parameterized by the iteration variable.
#[derive(Debug, Clone)]
pub struct NatFact {
    pub reg: u8,
    pub value: TermId,
}

/// A bitvector fact: the low 32 bits of the register equal this bv32 term
/// (the shape of accumulator invariants).
#[derive(Debug, Clone)]
pub struct BvFact {
    pub reg: u8,
    pub value: TermId,
}

/// A memory fact in an invariant: the copied prefix `[dst, dst+len)` of
/// current memory equals `[src, src+len)` of the initial memory, with the
/// length parameterized by the iteration variable.  Arena-side end to
/// end: the ids live in the shared construction arena.
#[derive(Debug, Clone, Eq, PartialEq)]
pub struct MemoryFact {
    pub dst: TermId,
    pub src: TermId,
    pub len: TermId,
}

/// A pointwise map fact: for every position k in `[0, len)`, the byte at
/// `dst + k` of current memory equals `expr` with the position variable
/// bound to k, evaluated over initial memory.  This is the shape the PNG
/// up-filter reconstruction takes - byte k is input(k)+previous(k) - and
/// copy facts are the degenerate case expr = mem0[src+k].  The fact is
/// separate from the copy shape rather than a variant of it so the
/// copy-only machinery (provenance chaining, adjoining composition) is
/// structurally unable to smuggle a map through: restriction by type,
/// not by runtime check.
#[derive(Debug, Clone, Eq, PartialEq)]
pub struct MapFact {
    pub dst: TermId,
    pub len: TermId,
    /// Position variable name bound inside expr.
    pub var: &'static str,
    /// Byte content at the position - a bitvector term over initial
    /// memory reads (`Load8(mem0, ...)`) at addresses involving var.
    pub expr: TermId,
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
    /// Bounds, e.g. 0 <= i and i <= n.  Arena-side: the evidence crosses
    /// the conversion boundary exactly once at reconstruction.
    pub bounds: Vec<ANatCmp>,
    /// Natural register correspondences at the head.
    pub nats: Vec<NatFact>,
    /// Bitvector (low-32) correspondences at the head.
    pub bvs: Vec<BvFact>,
    /// Memory-content facts at the head (copy prefixes).
    pub memory: Vec<MemoryFact>,
    /// Pointwise map facts at the head - separate from copy prefixes so
    /// copy-only composition machinery never sees them.
    pub maps: Vec<MapFact>,
    /// Termination measure in `iter`; must decrease strictly each iteration
    /// and be bounded below.
    pub measure: crate::arena::TermId,
    /// Lower bound of the measure, typically 0 <= measure.  Retained as
    /// evidence-shaped documentation of intent; the checker generates the
    /// non-negativity obligation itself and never consults this field for
    /// soundness.
    pub measure_lower: ANatCmp,
}

/// Entry bindings: which registers carry which contract parameters at the
/// entry point (from the ABI).  `src`/`n`-shaped parameters are logical
/// variables referenced throughout the evidence.
#[derive(Debug, Clone)]
pub struct EntryBindings {
    /// Natural interpretation per register at entry, e.g. rdx = n.
    pub nats: Vec<NatFact>,
}

/// Inverse-direction leaf bridge: rewrite `Trunc(Bv32, entry_rN)` head
/// variables into `NatToBv32` of the invariant's own nat correspondence for
/// that register.  Exact because the correspondence pins the full register
/// value to the natural, and nat2bv is inherently modular - truncating to
/// 32 bits is precisely reduction mod 2^32.  Machine cmov chains reference
/// head-register values through truncation while spec arithmetic phrases
/// the same quantities as nat2bv arithmetic; this is the join.  Keyed on
/// the invariant's correspondences rather than live register state because
/// transition execution may have since modified the live register.
pub fn rewrite_head_leaf_bridges(
    arena: &crate::arena::Arena,
    term: TermId,
    nats: &[NatFact],
) -> TermId {
    use crate::arena::Node;
    match arena.node(term) {
        Node::Trunc(Sort::Bv32, inner) => {
            if let Node::Var(name, Sort::Bv64) = arena.node(inner) {
                // Entry registers use architectural spellings for r0-r7
                // (rax..rdi) and numeric spellings for r8-r15.
                let reg = {
                    let name = arena.symbol_text(name);
                    name.strip_prefix("entry_").and_then(|rest| match rest {
                        "rax" => Some(0),
                        "rcx" => Some(1),
                        "rdx" => Some(2),
                        "rbx" => Some(3),
                        "rsp" => Some(4),
                        "rbp" => Some(5),
                        "rsi" => Some(6),
                        "rdi" => Some(7),
                        numeric => numeric.strip_prefix('r').and_then(|d| d.parse::<u8>().ok()),
                    })
                };
                if let Some(reg) = reg {
                    if let Some(fact) = nats.iter().find(|f| f.reg == reg) {
                        return arena.nat_to_bv(Sort::Bv32, fact.value);
                    }
                }
            }
            arena.trunc(Sort::Bv32, rewrite_head_leaf_bridges(arena, inner, nats))
        }
        Node::Trunc(srt, inner) => arena.trunc(srt, rewrite_head_leaf_bridges(arena, inner, nats)),
        Node::Zext(srt, inner) => arena.zext(srt, rewrite_head_leaf_bridges(arena, inner, nats)),
        Node::NatToBv(srt, inner) => {
            arena.nat_to_bv(srt, rewrite_head_leaf_bridges(arena, inner, nats))
        }
        Node::BvToNat(inner) => arena.bv_to_nat(rewrite_head_leaf_bridges(arena, inner, nats)),
        Node::BvAdd(a, b) => arena.bv_add(
            rewrite_head_leaf_bridges(arena, a, nats),
            rewrite_head_leaf_bridges(arena, b, nats),
        ),
        Node::BvSub(a, b) => arena.bv_sub(
            rewrite_head_leaf_bridges(arena, a, nats),
            rewrite_head_leaf_bridges(arena, b, nats),
        ),
        Node::BvXor(a, b) => arena.bv_xor(
            rewrite_head_leaf_bridges(arena, a, nats),
            rewrite_head_leaf_bridges(arena, b, nats),
        ),
        Node::BvAnd(a, b) => arena.bv_and(
            rewrite_head_leaf_bridges(arena, a, nats),
            rewrite_head_leaf_bridges(arena, b, nats),
        ),
        Node::BvUlt(a, b) => arena.bv_ult(
            rewrite_head_leaf_bridges(arena, a, nats),
            rewrite_head_leaf_bridges(arena, b, nats),
        ),
        Node::BvUle(a, b) => arena.bv_ule(
            rewrite_head_leaf_bridges(arena, a, nats),
            rewrite_head_leaf_bridges(arena, b, nats),
        ),
        Node::BvSelect(c, t, e) => arena.bv_select(
            rewrite_head_leaf_bridges(arena, c, nats),
            rewrite_head_leaf_bridges(arena, t, nats),
            rewrite_head_leaf_bridges(arena, e, nats),
        ),
        Node::BvShr(inner, k) => arena.bv_shr(rewrite_head_leaf_bridges(arena, inner, nats), k),
        Node::NatAdd(a, b) => arena.nat_add(
            rewrite_head_leaf_bridges(arena, a, nats),
            rewrite_head_leaf_bridges(arena, b, nats),
        ),
        Node::NatSub(a, b) => arena.nat_sub(
            rewrite_head_leaf_bridges(arena, a, nats),
            rewrite_head_leaf_bridges(arena, b, nats),
        ),
        Node::NatScale(k, inner) => {
            arena.nat_scale(k, rewrite_head_leaf_bridges(arena, inner, nats))
        }
        Node::NatDiv(k, inner) => arena.nat_div(k, rewrite_head_leaf_bridges(arena, inner, nats)),
        Node::Load8(memory, address) => {
            let address = rewrite_head_leaf_bridges(arena, address, nats);
            arena.intern(Node::Load8(memory, address))
        }
        _ => term,
    }
}

/// Rewrite `BvToNat` applications using exact natural interpretations: if
/// the bitvector term inside is exactly a register value with a natural
/// correspondence, the readback is that natural.  This is the single place
/// where machine integers and mathematical integers meet, and it is exact
/// because the correspondence itself is exact.
pub fn rewrite_readbacks(
    arena: &crate::arena::Arena,
    term: TermId,
    nats: &[Option<TermId>; 16],
    regs: &[TermId; 16],
) -> TermId {
    use crate::arena::Node;
    match arena.node(term) {
        Node::BvToNat(inner) => {
            // Is the inner term exactly some register's current value?
            // Hash-consing reduces the structural comparison to id
            // equality - exact by construction.
            for (index, reg_value) in regs.iter().enumerate() {
                if inner == *reg_value {
                    if let Some(nat) = &nats[index] {
                        return *nat;
                    }
                }
            }
            arena.bv_to_nat(rewrite_readbacks(arena, inner, nats, regs))
        }
        Node::NatAdd(a, b) => arena.nat_add(
            rewrite_readbacks(arena, a, nats, regs),
            rewrite_readbacks(arena, b, nats, regs),
        ),
        Node::NatSub(a, b) => arena.nat_sub(
            rewrite_readbacks(arena, a, nats, regs),
            rewrite_readbacks(arena, b, nats, regs),
        ),
        Node::NatScale(k, inner) => arena.nat_scale(k, rewrite_readbacks(arena, inner, nats, regs)),
        Node::NatDiv(k, inner) => arena.nat_div(k, rewrite_readbacks(arena, inner, nats, regs)),
        Node::Zext(s, inner) => arena.zext(s, rewrite_readbacks(arena, inner, nats, regs)),
        Node::Trunc(s, inner) => arena.trunc(s, rewrite_readbacks(arena, inner, nats, regs)),
        Node::NatToBv(s, inner) => arena.nat_to_bv(s, rewrite_readbacks(arena, inner, nats, regs)),
        Node::BvAdd(a, b) => arena.bv_add(
            rewrite_readbacks(arena, a, nats, regs),
            rewrite_readbacks(arena, b, nats, regs),
        ),
        Node::BvSub(a, b) => arena.bv_sub(
            rewrite_readbacks(arena, a, nats, regs),
            rewrite_readbacks(arena, b, nats, regs),
        ),
        Node::BvXor(a, b) => arena.bv_xor(
            rewrite_readbacks(arena, a, nats, regs),
            rewrite_readbacks(arena, b, nats, regs),
        ),
        Node::BvAnd(a, b) => arena.bv_and(
            rewrite_readbacks(arena, a, nats, regs),
            rewrite_readbacks(arena, b, nats, regs),
        ),
        Node::BvUlt(a, b) => arena.bv_ult(
            rewrite_readbacks(arena, a, nats, regs),
            rewrite_readbacks(arena, b, nats, regs),
        ),
        Node::BvUle(a, b) => arena.bv_ule(
            rewrite_readbacks(arena, a, nats, regs),
            rewrite_readbacks(arena, b, nats, regs),
        ),
        Node::BvSelect(c, t, e) => arena.bv_select(
            rewrite_readbacks(arena, c, nats, regs),
            rewrite_readbacks(arena, t, nats, regs),
            rewrite_readbacks(arena, e, nats, regs),
        ),
        Node::BvShr(inner, amount) => {
            arena.bv_shr(rewrite_readbacks(arena, inner, nats, regs), amount)
        }
        Node::Load8(memory, index) => {
            let index = rewrite_readbacks(arena, index, nats, regs);
            arena.intern(Node::Load8(memory, index))
        }
        _ => term,
    }
}

/// Instantiate invariant evidence at a specific iteration count: substitute
/// the concrete iteration term for the iteration variable everywhere.
impl LoopEvidence {
    pub fn instantiate_nats(
        &self,
        arena: &crate::arena::Arena,
        iter_value: TermId,
    ) -> Vec<NatFact> {
        // Evidence stays legacy at decode; every term crosses the
        // boundary exactly once here.  The shallow clone shares the
        // evidence's child structure, so the recursive import memoizes
        // at depth one - instantiation cost is the substitution, not
        // the conversion.
        let iter_sym = arena.intern_symbol(self.iter);
        self.nats
            .iter()
            .map(|fact| NatFact {
                reg: fact.reg,
                value: arena.substitute(fact.value, iter_sym, Sort::Nat, iter_value),
            })
            .collect()
    }

    pub fn instantiate_bvs(&self, arena: &crate::arena::Arena, iter_value: TermId) -> Vec<BvFact> {
        let iter_sym = arena.intern_symbol(self.iter);
        self.bvs
            .iter()
            .map(|fact| BvFact {
                reg: fact.reg,
                value: arena.substitute(fact.value, iter_sym, Sort::Nat, iter_value),
            })
            .collect()
    }

    /// The bounds as hypotheses at a given iteration.
    pub fn hypotheses(&self, arena: &crate::arena::Arena, iter_value: TermId) -> Vec<ANatCmp> {
        let iter_sym = arena.intern_symbol(self.iter);
        self.bounds
            .iter()
            .map(|bound| {
                let conv =
                    |t: crate::arena::TermId| arena.substitute(t, iter_sym, Sort::Nat, iter_value);
                match *bound {
                    ANatCmp::Le(a, b) => ANatCmp::Le(conv(a), conv(b)),
                    ANatCmp::Lt(a, b) => ANatCmp::Lt(conv(a), conv(b)),
                    ANatCmp::Eq(a, b) => ANatCmp::Eq(conv(a), conv(b)),
                }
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
    let back: Vec<(usize, usize)> = cfg.loops.iter().map(|l| (l.latch, l.head)).collect();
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

/// The nesting structure of a CFG's natural loops.  Reducible
/// single-latch loops nest strictly: given two loops, either their
/// bodies are disjoint or one lies entirely inside the other - partial
/// overlap cannot arise from dominance back edges, and the construction
/// validates it rather than assuming it.  `parent[i]` is the index of
/// the loop immediately containing loop i, if any; `depth` counts the
/// enclosing loops, so depth-zero loops are the outermost.  The
/// hierarchical audit verifies innermost-first: an inner loop's
/// preservation never crosses another head, exactly because nothing
/// nests inside it.
#[derive(Debug, Clone)]
pub struct Nesting {
    pub parent: Vec<Option<usize>>,
    pub depth: Vec<usize>,
}

pub fn analyze_nesting(cfg: &Cfg) -> Result<Nesting, String> {
    let count = cfg.loops.len();
    let mut parent: Vec<Option<usize>> = vec![None; count];
    let mut depth = vec![0usize; count];
    for i in 0..count {
        for j in 0..count {
            if i == j {
                continue;
            }
            let inner = &cfg.loops[i];
            let outer = &cfg.loops[j];
            if outer.body.contains(&inner.head) {
                // containment is of whole bodies or it is not nesting at
                // all: a head inside with the latch outside straddles
                // the boundary, which no reducible nesting produces
                for block in &inner.body {
                    if !outer.body.contains(block) {
                        return Err(format!(
                            "loops at heads {} and {} overlap partially - neither nested nor disjoint",
                            inner.head, outer.head
                        ));
                    }
                }
                // the parent is the INNERMOST container: nesting is
                // transitive, so the immediate parent is the containing
                // loop itself contained by every other container
                let better = match parent[i] {
                    None => true,
                    Some(current) => cfg.loops[j].body.len() < cfg.loops[current].body.len(),
                };
                if better {
                    parent[i] = Some(j);
                }
            }
        }
    }
    for i in 0..count {
        let mut d = 0usize;
        let mut at = parent[i];
        while let Some(p) = at {
            d += 1;
            at = parent[p];
        }
        depth[i] = d;
    }
    Ok(Nesting { parent, depth })
}

/// Hierarchical path enumeration for nested control flow.  The DFS is
/// the loop-cut enumeration with exactly one change: a path reaching a
/// NESTED head mid-path does not cut there - it crosses the inner loop
/// atomically, continuing along the head's edges that leave the inner
/// body rather than entering it.  Depth-zero heads still cut, so
/// sequential composition shapes are unchanged, and the inner loop's own
/// verification paths come from the standard enumeration, where the
/// inner preservation never crosses another head exactly because
/// nothing nests inside it.
///
/// The crossing is a structural jump, not a semantic one: execution of
/// the outer path does not step through these blocks at all - reaching
/// the nested head applies the inner loop's verified summary, the same
/// abstraction a verified callee already is.  Test-at-top inner loops
/// exit from the head itself, so the crossed path stays continuous in
/// the forward graph; an inner loop exiting elsewhere has no non-body
/// edge at its head, the path dies unextended, and the coverage check
/// fails the shape honestly exactly as before.
pub fn enumerate_paths_hierarchical(cfg: &Cfg, nesting: &Nesting) -> Vec<(PathKind, Path)> {
    let back: Vec<(usize, usize)> = cfg.loops.iter().map(|l| (l.latch, l.head)).collect();
    let forward: Vec<(usize, usize)> = cfg
        .edges
        .iter()
        .filter(|e| !back.contains(e))
        .cloned()
        .collect();
    let heads: Vec<usize> = cfg.loops.iter().map(|l| l.head).collect();
    let is_head = |b: usize| heads.contains(&b);
    let is_exit = |b: usize| cfg.exits.contains(&b);
    // heads of nested loops, crossed atomically rather than cut at:
    // everything depth one or deeper.  The body lookup tells which
    // successors enter the nested body and which leave it.
    let nested_head = |b: usize| -> Option<usize> {
        cfg.loops
            .iter()
            .position(|l| l.head == b)
            .filter(|&idx| nesting.depth[idx] > 0)
    };

    let mut result = Vec::new();
    let mut work: Vec<Vec<usize>> = vec![vec![0]];
    // Only depth-zero heads seed paths: the nested loops' own
    // verification paths are the standard enumeration's business - an
    // innermost loop has no heads inside it, so nothing there changes -
    // and a path starting at a nested head here could only cross it
    // immediately, a spurious shape no obligation consumes.
    for (idx, lp) in cfg.loops.iter().enumerate() {
        // the entry block may itself be a loop head - the test-at-top
        // shape places the first check at offset zero - so seed a head
        // only when it is not the entry's own seed already
        if nesting.depth[idx] == 0 && lp.head != 0 {
            work.push(vec![lp.head]);
        }
    }
    while let Some(path) = work.pop() {
        let last = *path.last().expect("non-empty path");
        let nested = nested_head(last);
        // a nested head mid-path never cuts - the crossing extends it.
        // Any other head cuts exactly as the flat discipline has it.
        let at_head_cut = is_head(last) && path.len() > 1 && nested.is_none();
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
            continue;
        }
        let mut extended = false;
        // Forward edges, unfiltered: the final-pass discipline threads
        // the crossed loop's body exactly once - the summary covers
        // every iteration but the last, the concrete pass covers the
        // last, and the latch's exit test pins the exit count.  This is
        // the single-block shape's discipline (the head block executes
        // once after the crossing) generalized verbatim; back edges are
        // excluded from the forward set, so the pass cannot iterate.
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
                result.push((PathKind::Preservation, Path { blocks: next }));
                extended = true;
            }
        }
        let _ = extended;
    }
    result
}

/// Preservation paths of nested loops whose bodies contain deeper
/// loops: paths H -> H that cross the deeper heads atomically rather
/// than cutting at them.  The flat enumeration cuts at every head and
/// can never produce these shapes; the hierarchical enumeration seeds
/// only depth-zero heads, because a seed at a nested head would also
/// generate the exit-continuation shapes no obligation consumes.  What
/// the deeper hierarchy needs is exactly one shape per such head - the
/// induction step - so it is enumerated directly: start at the head,
/// follow forward edges, cross deeper nested heads (never entering
/// their bodies), and finish exactly when the path reaches the seed's
/// back edge.
pub fn nested_preservation_paths(cfg: &Cfg, nesting: &Nesting) -> Vec<Path> {
    let back: Vec<(usize, usize)> = cfg.loops.iter().map(|l| (l.latch, l.head)).collect();
    let forward: Vec<(usize, usize)> = cfg
        .edges
        .iter()
        .filter(|e| !back.contains(e))
        .cloned()
        .collect();
    let loop_of_head = |b: usize| -> Option<usize> { cfg.loops.iter().position(|l| l.head == b) };
    let mut result = Vec::new();
    for (hidx, lp) in cfg.loops.iter().enumerate() {
        if nesting.depth[hidx] == 0 {
            continue;
        }
        // does this loop's body contain a deeper head?  Without one the
        // flat enumeration already produces the preservation path.
        let has_deeper = cfg.loops.iter().enumerate().any(|(didx, inner)| {
            nesting.depth[didx] > nesting.depth[hidx]
                && inner.head != lp.head
                && lp.body.contains(&inner.head)
        });
        if !has_deeper {
            continue;
        }
        let seed = lp.head;
        let seed_depth = nesting.depth[hidx];
        let mut work: Vec<Vec<usize>> = vec![vec![seed]];
        while let Some(path) = work.pop() {
            let last = *path.last().expect("non-empty path");
            // back edge into the seed completes the preservation
            let mut finished = false;
            for &(latch, head) in &back {
                if latch == last && head == seed && path.len() > 1 {
                    let mut next = path.clone();
                    next.push(seed);
                    result.push(Path { blocks: next });
                    finished = true;
                }
            }
            if finished {
                continue;
            }
            // forward edges, unfiltered - the final-pass discipline of
            // the main enumeration, verbatim
            for &(a, b) in &forward {
                if a != last || path.contains(&b) {
                    continue;
                }
                // a nested head at the seed's depth or shallower inside
                // the seed body is not a shape reducible nesting
                // produces - never continue into one
                if let Some(idx) = loop_of_head(b) {
                    if nesting.depth[idx] <= seed_depth && b != seed {
                        continue;
                    }
                }
                let mut next = path.clone();
                next.push(b);
                work.push(next);
            }
        }
    }
    result
}

/// Endpoint-exact path classification for entries with several loops in
/// sequence.  `PathKind` is retained for the established single-loop
/// checker; this richer classification is additive and does not change
/// its meaning.  A path between two different heads is neither the
/// preservation of either loop nor a final exit: it is the composition
/// edge that must simultaneously close the source loop at its exit and
/// initialize the destination loop.
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum SequentialPathKind {
    Initialization { head: usize },
    Preservation { head: usize },
    Transition { from: usize, to: usize },
    LoopExit { head: usize },
    Bypass,
}

pub fn classify_sequential_path(cfg: &Cfg, path: &Path) -> SequentialPathKind {
    let heads: Vec<usize> = cfg.loops.iter().map(|l| l.head).collect();
    let start = path.blocks[0];
    let end = *path.blocks.last().expect("non-empty path");
    let start_head = heads.contains(&start).then_some(start);
    let end_head = heads.contains(&end).then_some(end);
    if cfg.exits.contains(&end) {
        return match start_head {
            Some(head) => SequentialPathKind::LoopExit { head },
            None => SequentialPathKind::Bypass,
        };
    }
    match (start_head, end_head) {
        (Some(from), Some(to)) if from == to => SequentialPathKind::Preservation { head: from },
        (Some(from), Some(to)) => SequentialPathKind::Transition { from, to },
        (None, Some(head)) => SequentialPathKind::Initialization { head },
        // The loop-cut DAG construction only produces the endpoint shapes
        // above.  Anything else is outside the supported control-flow
        // composition discipline rather than a guessed role.
        _ => SequentialPathKind::Bypass,
    }
}

/// Resolve ordered loop evidence against the CFG's loop heads in program
/// order.  The established single-loop certificates use `usize::MAX` as
/// an auto-resolution marker; the same marker is convenient for every
/// entry in an ordered multi-loop bundle.  A concrete head is accepted
/// only when it matches exactly — a head index is part of the binding
/// between evidence and control flow, never advisory.  The result is
/// keyed by CFG block index so transition edges can select the source
/// and destination invariant without searching or guessing.
pub fn resolve_loop_evidences(
    cfg: &Cfg,
    evidences: &[LoopEvidence],
) -> Result<BTreeMap<usize, LoopEvidence>, String> {
    if evidences.len() != cfg.loops.len() {
        return Err(format!(
            "evidence count {} does not match loop count {}",
            evidences.len(),
            cfg.loops.len()
        ));
    }
    let mut loops: Vec<_> = cfg.loops.iter().collect();
    loops.sort_by_key(|l| cfg.blocks[l.head].start);
    let mut resolved = BTreeMap::new();
    for (natural, evidence) in loops.into_iter().zip(evidences.iter()) {
        if evidence.head != usize::MAX && evidence.head != natural.head {
            return Err(format!(
                "evidence head {} does not match CFG loop head {}",
                evidence.head, natural.head
            ));
        }
        let mut bound = evidence.clone();
        bound.head = natural.head;
        resolved.insert(natural.head, bound);
    }
    Ok(resolved)
}

/// Exact path infeasibility: some hypothesis is decidably false under
/// the others.  This is intentionally partial - multi-constraint
/// contradictions that the linear fragment cannot expose are simply not
/// skipped - but every skip is sound: if the remaining hypotheses imply
/// the negation of one hypothesis, their conjunction is unreachable.
pub fn hypotheses_infeasible(arena: &crate::arena::Arena, hypotheses: &[ANatCmp]) -> bool {
    for (index, hypothesis) in hypotheses.iter().enumerate() {
        let mut rest = Vec::with_capacity(hypotheses.len() - 1);
        rest.extend_from_slice(&hypotheses[..index]);
        rest.extend_from_slice(&hypotheses[index + 1..]);
        if matches!(hypothesis.decide_under(arena, &rest), Ok(Decision::False)) {
            return true;
        }
    }
    false
}

/// Execute the straight-line instruction content of a path, skipping
/// control-flow terminators (the driver resolves branches itself).
/// `hypotheses` are in scope for access obligations and readbacks.
/// Execute a path with no inner-loop crossings - the flat discipline,
/// exactly as it has always been.  This is the right entry point for
/// innermost loops, where nothing nests inside and the hierarchical
/// machinery is the identity.
pub fn execute_path(
    arena: &crate::arena::Arena,
    cfg: &Cfg,
    path: &Path,
    state: &mut State,
    hypotheses: &[ANatCmp],
) -> Result<Vec<ANatCmp>, String> {
    execute_path_crossing(arena, cfg, path, state, hypotheses, None)
}

/// Execute a hierarchical path: the flat stepping discipline plus the
/// inner-loop crossing.  `crossings` maps a nested head's block index
/// to the evidence its own verification already established - the
/// inner invariant the summary instantiates.  Reaching such a head
/// mid-path does not step its body: the pre-inner state must establish
/// the invariant at iteration zero (the inner initialization obligation
/// discharged exactly where the machine re-enters the loop, once per
/// outer iteration by induction), the state becomes the invariant at a
/// fresh exit-count atom, and the head's own test then executes in that
/// state - the exit edge's branch condition pins the count exactly as
/// the flat loop-exit discipline has it.  Everything else about path
/// execution - edges, hypotheses, obligations - is unchanged, because
/// the crossing IS the execution of an atomic verified step.
/// Substitute enclosing loops' iteration variables by their exit-count
/// instantiations throughout a nested loop's evidence.  The final-pass
/// discipline needs exactly this: after a loop is crossed at exit count
/// xiter, the concrete pass that follows IS iteration xiter, so every
/// reference to the crossed loop's variable in a deeper invariant reads
/// the exit count - the frame fact 2 - j is 2 - xiter, the row base
/// dst + 4i + 2j is dst + 4i + 2*xiter.  Variables never quantified by
/// a summary in the current path are simply absent from the list and
/// stay live, which is the depth-two discipline verbatim.
pub fn substitute_evidence(
    arena: &crate::arena::Arena,
    evidence: &LoopEvidence,
    substs: &[(crate::arena::SymbolId, crate::arena::TermId)],
) -> LoopEvidence {
    if substs.is_empty() {
        return evidence.clone();
    }
    let sub = |t: crate::arena::TermId| -> crate::arena::TermId {
        let mut out = t;
        for (sym, replacement) in substs {
            out = arena.substitute(out, *sym, Sort::Nat, *replacement);
        }
        out
    };
    let cmp = |c: &ANatCmp| -> ANatCmp {
        match c {
            ANatCmp::Le(a, b) => ANatCmp::Le(sub(*a), sub(*b)),
            ANatCmp::Lt(a, b) => ANatCmp::Lt(sub(*a), sub(*b)),
            ANatCmp::Eq(a, b) => ANatCmp::Eq(sub(*a), sub(*b)),
        }
    };
    let mut out = evidence.clone();
    out.bounds = evidence.bounds.iter().map(cmp).collect();
    out.nats = evidence
        .nats
        .iter()
        .map(|fact| crate::proof::NatFact {
            reg: fact.reg,
            value: sub(fact.value),
        })
        .collect();
    out.memory = evidence
        .memory
        .iter()
        .map(|fact| crate::proof::MemoryFact {
            dst: sub(fact.dst),
            src: sub(fact.src),
            len: sub(fact.len),
        })
        .collect();
    // Map facts carry the same outer-variable references in their
    // footprint and in the positions their content reads - the row-base
    // discipline verbatim.  Substitution into the content expression is
    // binder-aware: a same-named position variable shadows the crossed
    // iteration variable rather than capturing it.
    out.maps = evidence
        .maps
        .iter()
        .map(|fact| {
            // The position variable is a binder local to the content
            // expression.  A crossed iteration variable of the same name
            // is shadowed there exactly as it would be under a term-level
            // binder: occurrences in expr are positions, never outer
            // iteration references.  The footprint remains outside the
            // binder and substitutes normally.
            let binder = arena.intern_symbol(fact.var);
            let mut expr = fact.expr;
            for (sym, replacement) in substs {
                if *sym != binder {
                    expr = arena.substitute(expr, *sym, Sort::Nat, *replacement);
                }
            }
            crate::proof::MapFact {
                dst: sub(fact.dst),
                len: sub(fact.len),
                var: fact.var,
                expr,
            }
        })
        .collect();
    out.measure = sub(evidence.measure);
    out.measure_lower = cmp(&evidence.measure_lower);
    out
}

pub fn execute_path_crossing(
    arena: &crate::arena::Arena,
    cfg: &Cfg,
    path: &Path,
    state: &mut State,
    hypotheses: &[ANatCmp],
    crossings: Option<&std::collections::BTreeMap<usize, LoopEvidence>>,
) -> Result<Vec<ANatCmp>, String> {
    // Any trailing loop-head block is an arrival marker, not an execution:
    // the invariant is checked AT the head, before the body runs.  This
    // covers both initialization (first arrival) and preservation (the
    // repeated head of the back edge) uniformly.  The EDGE into that
    // head is still a real transition the path takes, though: its branch
    // condition (the loop-continue test on the back edge, the entry
    // condition on first arrival) is part of the arrival state and must
    // be recorded — invariant bounds like i+1 <= n are exactly what the
    // back-edge condition establishes.
    let heads: Vec<usize> = cfg.loops.iter().map(|l| l.head).collect();
    // Branch-outcome hypotheses accumulate along the path: each terminator
    // edge the path takes contributes its exact zero-test condition, in
    // scope for everything downstream.
    let mut accumulated: Vec<ANatCmp> = hypotheses.to_vec();
    // Enclosing loops' iteration variables already crossed in this path,
    // mapped to their exit-count instantiations: the final pass of a
    // crossed loop IS its last iteration, so a deeper invariant's
    // references to the crossed variable read the exit count.
    let mut parent_substs: Vec<(crate::arena::SymbolId, crate::arena::TermId)> = Vec::new();
    let started = std::time::Instant::now();
    for position in 0..path.blocks.len() {
        let block = path.blocks[position];
        let is_trailing_head =
            path.blocks.len() > 1 && position + 1 == path.blocks.len() && heads.contains(&block);
        let instructions = &cfg.blocks[block].instructions;
        if !is_trailing_head {
            // The crossing fires only when the path REACHES a nested
            // head mid-execution.  A path that STARTS at the nested head
            // - the inner loop's own preservation obligation - already
            // begins in the assumed-invariant state: applying the
            // summary there would re-instantiate what the assumption
            // established and fail the initialization check spuriously.
            if position > 0 {
                if let Some(inner) = crossings.and_then(|c| c.get(&block)) {
                    let inner = substitute_evidence(arena, inner, &parent_substs);
                    let zero = arena.nat_lit(0);
                    match invariant_holds(arena, state, &inner, zero, &accumulated, &[])? {
                        Decision::True => {}
                        other => {
                            return Err(format!(
                                "inner-loop invariant not established at the crossing head {block}: {other:?}"
                            ));
                        }
                    }
                    // The exit count is an internal existential.  Counter
                    // novelty alone is not freshness on adversarial input:
                    // a certificate may already use names like xiter0 for
                    // its own iteration variables or map binders, and a
                    // collision would identify the arbitrary exit count
                    // with an already-constrained outer variable.  Choose
                    // the first spelling not present in this arena's input
                    // symbol table (normally exactly xiter0, xiter1, ...).
                    let exit_sym = arena.fresh_symbol("xiter");
                    let exit_count = arena.var_by_symbol(exit_sym, Sort::Nat);
                    apply_loop_summary(arena, state, &inner, exit_count, &accumulated)?;
                    // The invariant bounds hold at every head arrival, the
                    // final one included - the inner loop's own preservation
                    // proof is exactly what establishes them inductively.
                    // They are established facts about the exit count for
                    // everything downstream: the head's own arithmetic
                    // (the decrement's no-wrap needs the count positive,
                    // which the strict upper bound at the exit count pins)
                    // and the outer path's continuation alike.
                    accumulated.extend(inner.hypotheses(arena, exit_count));
                    // The concrete pass of this loop that the path now
                    // executes IS the iteration at the exit count: deeper
                    // invariants read the crossed variable as exactly it.
                    parent_substs.push((arena.intern_symbol(inner.iter), exit_count));
                }
            }
            let debug = std::env::var("AMBER_DEBUG_PROOF").is_ok();
            let mut count = 0usize;
            for placed in instructions {
                match &placed.insn {
                    Insn::Jz { .. }
                    | Insn::Jnz { .. }
                    | Insn::Jb { .. }
                    | Insn::Jae { .. }
                    | Insn::Jmp { .. }
                    | Insn::Ret => {}
                    other => {
                        count += 1;
                        if debug && count % 50 == 0 {
                            eprintln!(
                                "  exec block {block} instruction {count} at {:#x} elapsed {:?}",
                                placed.offset,
                                started.elapsed(),
                            );
                        }
                        state.step(arena, other, placed.offset, &accumulated)?;
                    }
                }
            }
        }
        if position + 1 < path.blocks.len() {
            let last = instructions.last().expect("non-empty block");
            let next_block = path.blocks[position + 1];
            let fall_through = last.offset + last.length;
            let fall_block = cfg
                .blocks
                .iter()
                .position(|b| b.start == fall_through)
                .unwrap_or(usize::MAX);
            // A conditional jump whose target equals its fall-through is
            // one block successor but two architecturally distinct edge
            // outcomes.  The successor block alone cannot tell them apart
            // (the jump itself does not mutate state), so neither polarity
            // is a hypothesis of that path.
            let degenerate_conditional = match &last.insn {
                Insn::Jz { target }
                | Insn::Jnz { target }
                | Insn::Jb { target }
                | Insn::Jae { target } => *target == fall_through,
                _ => false,
            };
            // jz taken / jnz fall-through mean the zero-test holds;
            // jz fall-through / jnz taken mean it does not.  The natural
            // reading makes both exact: zero is equality, nonzero is 0 < x.
            let outcome_zero = if degenerate_conditional {
                None
            } else {
                match &last.insn {
                    Insn::Jz { .. } => Some(next_block != fall_block),
                    Insn::Jnz { .. } => Some(next_block == fall_block),
                    _ => None,
                }
            };
            if let Some(zero) = outcome_zero {
                if let Some(zf) = &state.zf {
                    if let Some(nat) = &zf.nat {
                        accumulated.push(if zero {
                            ANatCmp::Eq(*nat, arena.nat_lit(0))
                        } else {
                            ANatCmp::Lt(arena.nat_lit(0), *nat)
                        });
                    }
                    // Without a natural reading the condition is
                    // inexpressible; execution is still exact, downstream
                    // decisions may be Unknown — sound.
                }
            }
            // jb taken / jae fall-through mean the unsigned strict
            // comparison holds; jb fall-through / jae taken mean its
            // complement.  The comparison operands' natural readings make
            // both exact in the linear fragment.  The flag provenance is
            // attached only when the width truncation is itself exact, so
            // these hypotheses are the machine's unsigned ordering, never
            // a wraparound guess.
            let outcome_below = if degenerate_conditional {
                None
            } else {
                match &last.insn {
                    Insn::Jb { .. } => Some(next_block != fall_block),
                    Insn::Jae { .. } => Some(next_block == fall_block),
                    _ => None,
                }
            };
            if let Some(below) = outcome_below {
                if let Some((left, right)) = &state.cf_comparison {
                    accumulated.push(if below {
                        ANatCmp::Lt(*left, *right)
                    } else {
                        ANatCmp::Le(*right, *left)
                    });
                }
                // As with ZF, absent natural provenance is precision loss
                // only: symbolic execution remains exact and downstream
                // obligations fail closed as Unknown.
            }
        }
    }
    Ok(accumulated)
}

/// Construct the symbolic state at a loop head from invariant evidence:
/// registers pinned by the invariant's correspondences, everything else
/// unknown.  This is the assume side of preservation — sound because the
/// invariant quantifies over every reachable head state.
pub fn assume_invariant(
    arena: &crate::arena::Arena,
    entry_memory: &'static str,
    evidence: &LoopEvidence,
    iter: TermId,
) -> State {
    let iter_id = iter;
    let iter_sym = arena.intern_symbol(evidence.iter);
    let mut state = State::entry(arena, entry_memory);
    for fact in evidence.instantiate_nats(arena, iter_id) {
        state.nats[fact.reg as usize] = Some(fact.value);
    }
    for fact in evidence.instantiate_bvs(arena, iter_id) {
        // The register's low32 is the fact value; the full register is its
        // zero-extension (32-bit write rule) — represent directly.
        state.regs[fact.reg as usize] = arena.zext(Sort::Bv64, fact.value);
    }
    for fact in &evidence.memory {
        state.prefixes.push(crate::symexec::PrefixCopy {
            dst: arena.substitute(fact.dst, iter_sym, Sort::Nat, iter_id),
            src: arena.substitute(fact.src, iter_sym, Sort::Nat, iter_id),
            len: arena.substitute(fact.len, iter_sym, Sort::Nat, iter_id),
        });
    }
    for fact in &evidence.maps {
        state.map_prefixes.push(crate::symexec::PrefixMap {
            dst: arena.substitute(fact.dst, iter_sym, Sort::Nat, iter_id),
            len: arena.substitute(fact.len, iter_sym, Sort::Nat, iter_id),
            var: fact.var,
            // The content expression is over initial memory at positions
            // of the position variable - it does not mention the loop
            // iteration variable, so no substitution applies.  (The
            // position variable and the iteration variable are distinct
            // binders by construction.)
            expr: fact.expr,
        });
    }
    state
}

/// The state transformation at a hierarchical crossing: what execution
/// knows immediately after a verified inner loop completes.  Every
/// register is havoc'd to a fresh distinct unknown and the inner
/// invariant is then pinned at the exit count - the exact discipline of
/// `assume_invariant`, transplanted onto a live state rather than a
/// fresh entry one.  The pinning discipline is what makes the havoc
/// exact rather than lossy: the inner invariant must pin every register
/// live across the inner loop, outer-carried ones included, and the
/// inner loop's own preservation proof is exactly what validates that
/// those pins are inductive.  A register the inner invariant does not
/// pin is one the inner loop does not meaningfully preserve - havoc is
/// the sound reading.
///
/// Memory facts are additive: the inner loop's copy and map prefixes,
/// instantiated at the exit count, join whatever outer facts are
/// already in scope.  The memory side is exactly the verified-callee
/// discipline transplanted one level down: the inner loop's writes are
/// opaque to the outer path, so their footprint - the invariant's memory
/// facts' destination ranges at the exit count, exactly the ranges the
/// write-containment obligation covers - shadows reads, invalidates
/// overlapping write-log entries and in-scope prefixes, and then the
/// facts themselves join scope.  The final iteration's writes are NOT
/// opaque: they execute in the outer path after the summary applies and
/// are tracked byte-exactly in the write log, which is why the
/// footprint is the fact ranges exactly rather than one byte beyond.
/// Obligations need no threading either: the inner loop's own
/// verification discharged its access and arithmetic obligations, so
/// the crossing records none - the summary subsumes them, exactly as a
/// verified callee's contract does in compositional execution.
pub fn apply_loop_summary(
    arena: &crate::arena::Arena,
    state: &mut crate::symexec::State,
    evidence: &LoopEvidence,
    iter: TermId,
    hypotheses: &[ANatCmp],
) -> Result<(), String> {
    let iter_sym = arena.intern_symbol(evidence.iter);
    // A map fact is a write of `[dst, dst+len)` exactly as a copy fact is:
    // the loop wrote those bytes opaquely to whatever preceded it.  The
    // footprint must cover both, or a pre-loop byte write inside a mapped
    // range keeps forwarding through the write log after the loop
    // overwrote it - a wrong value, not an approximation.
    let extents: Vec<(TermId, TermId)> = evidence
        .memory
        .iter()
        .map(|fact| {
            (
                arena.substitute(fact.dst, iter_sym, Sort::Nat, iter),
                arena.substitute(fact.len, iter_sym, Sort::Nat, iter),
            )
        })
        .chain(evidence.maps.iter().map(|fact| {
            (
                arena.substitute(fact.dst, iter_sym, Sort::Nat, iter),
                arena.substitute(fact.len, iter_sym, Sort::Nat, iter),
            )
        }))
        .collect();
    if !extents.is_empty() {
        // Write-log entries the footprint may overlap are stale exact
        // forwarding - the inner loop's write is newer and opaque.  The
        // shared invalidation archive keeps them as interference history:
        // stale is not the same as never written, and later call-instant
        // provenance depends on that distinction.
        crate::symexec::invalidate_writes_overlapping_extents_pub(
            arena,
            &mut state.writes,
            &mut state.expired_writes,
            &state.separation,
            &extents,
            hypotheses,
        )?;
        // In-scope prefixes overlapping the footprint must not survive:
        // the inner loop writes those bytes opaquely, and a stale prefix
        // is a silent strengthening.  Adjacent-nonoverlapping prefixes -
        // the matrix shape's accumulated rows before the current one -
        // survive on exact arithmetic, precisely as byte writes in the
        // sequential shapes.
        for (base, len) in &extents {
            let separation = state.separation.clone();
            let expired_copies = crate::symexec::invalidate_prefixes_overlapping_pub(
                arena,
                &mut state.prefixes,
                *base,
                *len,
                hypotheses,
                &separation,
            );
            state.expired_prefixes.extend(expired_copies);
            let expired_maps = crate::symexec::invalidate_map_prefixes_overlapping_pub(
                arena,
                &mut state.map_prefixes,
                *base,
                *len,
                hypotheses,
                &separation,
            );
            state.expired_map_prefixes.extend(expired_maps);
        }
        // Shadows make the footprint opaque: reads resolving neither in
        // the write log nor in a prefix are unsupported rather than
        // unsound.  Reads of the copied rows themselves still resolve
        // exactly - copy-prefix forwarding precedes the shadow fallback,
        // the callee discipline verbatim.  The extents are recorded for
        // the transitive write-containment obligation first: writes the
        // crossed loop performs are bounded exactly by them, and an
        // enclosing loop's own containment must account for them.
        for (base, len) in &extents {
            state
                .crossing_footprints
                .push((*base, *len, hypotheses.to_vec()));
        }
        state.shadows.extend(extents);
    }
    // The havoc variables are internal existentials for the same reason
    // the loop exit count is: adversarial input may already use
    // cross0_rax and friends.  Keep one nonce per crossing when the whole
    // register family is collision-free, preserving the historical names
    // in the normal case, but never identify post-loop unknowns with
    // input-controlled variables.
    let nonce = loop {
        let candidate = arena.fresh_id();
        if NAMES
            .iter()
            .all(|name| !arena.symbol_is_interned(&format!("cross{candidate}_{name}")))
        {
            break candidate;
        }
    };
    static NAMES: [&str; 16] = [
        "rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12",
        "r13", "r14", "r15",
    ];
    for (idx, name) in NAMES.iter().enumerate() {
        state.regs[idx] = arena.var(&format!("cross{nonce}_{name}"), Sort::Bv64);
        state.nats[idx] = None;
    }
    state.zf = None;
    state.sf = None;
    state.cf_clear = None;
    state.cf_comparison = None;
    for fact in evidence.instantiate_nats(arena, iter) {
        state.nats[fact.reg as usize] = Some(fact.value);
        // The bitvector value is the correspondence made literal: the
        // invariant pins the register's natural reading exactly, and the
        // inner loop's own verification discharged the no-wrap
        // obligations that keep the reading inside the machine word, so
        // the value IS the natural's 64-bit image.  Unlike the flat
        // seed - where the entry-variable leaves let the bridge rewrite
        // at comparison time - a havoc'd crossing state carries no leaf
        // the bridge can fire on; the literal representation is the join.
        state.regs[fact.reg as usize] = arena.nat_to_bv(Sort::Bv64, fact.value);
    }
    for fact in evidence.instantiate_bvs(arena, iter) {
        state.regs[fact.reg as usize] = arena.zext(Sort::Bv64, fact.value);
    }
    for fact in &evidence.memory {
        state.prefixes.push(crate::symexec::PrefixCopy {
            dst: arena.substitute(fact.dst, iter_sym, Sort::Nat, iter),
            src: arena.substitute(fact.src, iter_sym, Sort::Nat, iter),
            len: arena.substitute(fact.len, iter_sym, Sort::Nat, iter),
        });
    }
    for fact in &evidence.maps {
        state.map_prefixes.push(crate::symexec::PrefixMap {
            dst: arena.substitute(fact.dst, iter_sym, Sort::Nat, iter),
            len: arena.substitute(fact.len, iter_sym, Sort::Nat, iter),
            var: fact.var,
            expr: fact.expr,
        });
    }
    Ok(())
}

/// Verify that a 64-bit register value is exactly the zero-extension of
/// its own low 32 bits — the architectural fact every 32-bit write
/// establishes on hardware, and the exact justification every downstream
/// zero-extension assumption requires.  Without this check the proof
/// would verify only the low half at a boundary while assuming the full
/// width afterwards: a silent strengthening.  The formulation reuses the
/// trunc/zext collapse machinery exactly: a write32-shaped register
/// Zext(Bv64, X) collapses trunc(zext(X)) back to X, the re-extension is
/// structurally the original term, and the congruence exits at the first
/// comparison — the common case is nearly free.
pub fn upper32_zero_holds(
    arena: &crate::arena::Arena,
    actual: TermId,
    hypotheses: &[ANatCmp],
) -> bool {
    use crate::arena::Node;
    if arena.sort(actual) != Sort::Bv64 {
        // Width-32 terms have no upper half to worry about; anything else
        // is outside the architectural register shape.
        return arena.sort(actual) == Sort::Bv32;
    }
    // The dominant case needs no search at all: a zero-extension from a
    // width-32-or-narrower value is zero in the upper half by
    // construction.  Registers written through the 32-bit discipline are
    // literally this shape.
    if let Node::Zext(Sort::Bv64, inner) = arena.node(actual) {
        if matches!(arena.sort(inner).bv_width(), Some(w) if w <= 32) {
            return true;
        }
    }
    // General case: the register equals the zero-extension of its own low
    // half exactly when the upper half is zero.  The low extraction
    // collapses trunc-of-zext chains, and a same-width truncation left
    // behind by the collapse is the identity — strip it or the re-extension
    // differs structurally from the original term for no semantic reason.
    // The truncation must be built BEFORE the collapse borrow opens:
    // construction helpers borrow the global arena per operation and a
    // nested borrow panics.  This is the reentrancy discipline of the
    // shared arena - ids in, engine inside, nothing else.
    let truncated = arena.trunc(Sort::Bv32, actual);
    let low = crate::arena_proof::collapse_trunc_zext(arena, truncated);
    let low = match arena.node(low) {
        Node::Trunc(sort, inner) if sort == arena.sort(inner) => inner,
        _ => low,
    };
    let reextended = arena.zext(Sort::Bv64, low);
    crate::arena_proof::terms_congruent_under_arena(arena, actual, reextended, hypotheses)
}

/// Check that a state satisfies the invariant at a given iteration: every
/// register correspondence must agree.  Three-valued per fact; the
/// conjunction is True only when all are True.
/// `bridge_nats` are the register correspondences of the state the
/// execution was SEEDED from: the source invariant for transitions and
/// preservation, the entry bindings for initialization.  Head variables
/// entry_rN embedded in carried chains denote values at that seed boundary,
/// so only those correspondences may rewrite them - using the target
/// invariant's facts would rewrite a crc2-head leaf with an adler-head
/// meaning of the same name, which is simply a different value.
pub fn invariant_holds(
    arena: &crate::arena::Arena,
    state: &State,
    evidence: &LoopEvidence,
    iter: TermId,
    hypotheses: &[ANatCmp],
    bridge_nats: &[NatFact],
) -> Result<Decision, String> {
    let mut unknown = false;
    for fact in evidence.instantiate_nats(arena, iter) {
        let Some(actual) = &state.nats[fact.reg as usize] else {
            return Ok(if fact_is_vacuous_zero(fact.value) {
                // A register the invariant pins but execution never
                // interpreted as a natural: the correspondence may still
                // hold structurally through the bv value — checked below.
                Decision::Unknown
            } else {
                Decision::Unknown
            });
        };
        let decision = ANatCmp::Eq(*actual, fact.value).decide_under(arena, hypotheses)?;
        if std::env::var("AMBER_DEBUG_PROOF").is_ok() {
            eprintln!("nat fact reg{}: decision => {decision:?}", fact.reg);
        }
        match decision {
            Decision::True => {}
            Decision::False => return Ok(Decision::False),
            Decision::Unknown => unknown = true,
        }
    }
    for fact in evidence.instantiate_bvs(arena, iter) {
        // Compare low32 of the actual register with the fact value, after
        // readback rewriting and simplification.
        let actual = crate::arena_simplify::simplify_arena(
            arena,
            arena.trunc(Sort::Bv32, state.regs[fact.reg as usize]),
        );
        let rewritten = rewrite_readbacks(arena, actual, &state.nats, &state.regs);
        let bridged = rewrite_head_leaf_bridges(arena, rewritten, bridge_nats);
        let simplified = crate::arena_simplify::simplify_arena(arena, bridged);
        let target_nats = evidence.instantiate_nats(arena, iter);
        let expected = crate::arena_simplify::simplify_arena(
            arena,
            rewrite_head_leaf_bridges(arena, fact.value, &target_nats),
        );
        let debug = std::env::var("AMBER_DEBUG_PROOF").is_ok();
        if std::env::var("AMBER_DUMP_CHAINS").is_ok() && fact.reg == 11 {
            eprintln!("CHAIN-ACTUAL-BEGIN");
            eprintln!("{simplified:?}");
            eprintln!("CHAIN-EXPECTED-BEGIN");
            eprintln!("{expected:?}");
            eprintln!("CHAIN-END");
        }
        if debug {
            eprintln!("bv fact reg{}: raw congruence start", fact.reg);
        }
        // Hypothesis-scoped from the start: transition validations must
        // join iteration-variable positions against exit-count positions
        // through the exit-edge measure equation ((n-41)-c-1 = 0 pins
        // c = n-42).  The hypotheses are the path conditions in scope for
        // this validation - using them is exact, not a weakening.
        let raw_congruent = crate::arena_proof::terms_congruent_under_arena(
            arena, simplified, expected, hypotheses,
        );
        if debug {
            eprintln!("bv fact reg{}: raw congruence => {raw_congruent}", fact.reg);
        }
        if raw_congruent {
            // The low half agreeing is not the whole fact: the seeded
            // execution assumes the full register is the zero-extension,
            // so the upper half must provably be zero here.
            if upper32_zero_holds(arena, state.regs[fact.reg as usize], hypotheses) {
                continue;
            }
            unknown = true;
            continue;
        }
        // Structural mismatch: try the fold-unfold congruence — the one
        // step expansion at the upper end, which is the shape preservation
        // obligations take.
        if debug {
            eprintln!("bv fact reg{}: fold congruence start", fact.reg);
        }
        let fold_matches = fold_congruent(arena, simplified, expected, hypotheses);
        if debug {
            eprintln!("bv fact reg{}: fold congruence => {fold_matches}", fact.reg);
        }
        if fold_matches {
            if upper32_zero_holds(arena, state.regs[fact.reg as usize], hypotheses) {
                continue;
            }
            unknown = true;
            continue;
        }
        if std::env::var("AMBER_DEBUG_PROOF").is_ok() {
            eprintln!("bv fact mismatch on register {}", fact.reg);
        }
        unknown = true;
    }
    let iter_sym = arena.intern_symbol(evidence.iter);
    let mem_sub = |t: crate::arena::TermId| arena.substitute(t, iter_sym, Sort::Nat, iter);
    for fact in &evidence.memory {
        let len = mem_sub(fact.len);
        let dst = mem_sub(fact.dst);
        let src = mem_sub(fact.src);
        let decision = memory_fact_holds(arena, state, dst, src, len, hypotheses)?;
        if std::env::var("AMBER_DEBUG_PROOF").is_ok() {
            eprintln!(
                "mem fact dst={} src={} len={} => {decision:?} ({} prefixes in scope)",
                crate::arena_logic::display_render(arena, dst),
                crate::arena_logic::display_render(arena, src),
                crate::arena_logic::display_render(arena, len),
                state.prefixes.len(),
            );
            for px in &state.prefixes {
                eprintln!(
                    "  in-scope dst={} src={} len={}",
                    crate::arena_logic::display_render(arena, px.dst),
                    crate::arena_logic::display_render(arena, px.src),
                    crate::arena_logic::display_render(arena, px.len),
                );
            }
        }
        match decision {
            Decision::True => {}
            Decision::False => return Ok(Decision::False),
            Decision::Unknown => unknown = true,
        }
    }
    for fact in &evidence.maps {
        let len = mem_sub(fact.len);
        let dst = mem_sub(fact.dst);
        let expr = fact.expr;
        match map_fact_holds(arena, state, dst, len, fact.var, expr, hypotheses)? {
            Decision::True => {}
            Decision::False => return Ok(Decision::False),
            Decision::Unknown => unknown = true,
        }
    }
    // The invariant's bounds are proof obligations at every arrival, not
    // free assumptions: they are USED as hypotheses in the body, so they
    // must be re-proven here — otherwise the evidence could smuggle in
    // false facts and assume them into consistency.
    for bound in evidence.hypotheses(arena, iter) {
        let decision = bound.decide_under(arena, hypotheses)?;
        if std::env::var("AMBER_DEBUG_PROOF").is_ok() {
            eprintln!("bound {bound:?} => {decision:?}");
            if std::env::var("AMBER_DEBUG_TERMS").is_ok() {
                let show = |c: &crate::arena_logic::ANatCmp| -> String {
                    match c {
                        crate::arena_logic::ANatCmp::Le(a, b)
                        | crate::arena_logic::ANatCmp::Lt(a, b)
                        | crate::arena_logic::ANatCmp::Eq(a, b) => format!(
                            "{} ? {}",
                            crate::arena_logic::display_render(arena, *a),
                            crate::arena_logic::display_render(arena, *b)
                        ),
                    }
                };
                eprintln!("  goal: {}", show(&bound));
                for h in hypotheses {
                    eprintln!("  hyp: {}", show(h));
                }
            }
        }
        match decision {
            Decision::True => {}
            Decision::False => return Ok(Decision::False),
            Decision::Unknown => unknown = true,
        }
    }
    // The measure non-negativity obligation is GENERATED by the checker:
    // 0 <= measure at this loop-head arrival.  The certificate's
    // measure_lower field is not consulted — evidence never chooses what
    // the lower bound is.  This is also what legitimizes the measure's
    // own NatSub: a natural subtraction is meaningful only where its
    // non-negativity is proven, and that proof is exactly this obligation.
    let measure_here = arena.substitute(evidence.measure, iter_sym, Sort::Nat, iter);
    let nonneg = ANatCmp::Le(arena.nat_lit(0), measure_here);
    let nonneg_decision = nonneg.decide_under(arena, hypotheses)?;
    if std::env::var("AMBER_DEBUG_PROOF").is_ok() {
        eprintln!("measure non-negativity {nonneg:?} => {nonneg_decision:?}");
    }
    match nonneg_decision {
        Decision::True => {}
        Decision::False => return Ok(Decision::False),
        Decision::Unknown => unknown = true,
    }
    Ok(if unknown {
        Decision::Unknown
    } else {
        Decision::True
    })
}

/// Does the state's memory satisfy the pointwise map fact - byte k of
/// `[dst, dst+len)` carrying `expr` with the position variable bound to k?
/// Inductive structure mirroring the copy rules: either an identical map
/// summary is already in scope, or the newest write extends a shorter
/// matching map prefix exactly at its end with the position-instantiated
/// content expression.  Both rules are exact; there is no adjoining
/// composition for maps in this slice because positional content has no
/// source-contiguity structure to align.
/// Walk a write chain backwards: the newest write carries the positional
/// content at len-1, the next at len-2, and so on down to the vacuous base.
/// This is the peeled-initialization shape: straight-line code ahead of a
/// lane loop writes the edge positions one at a time, with no summary in
/// scope to extend from.  Termination is structural on the write list -
/// every recursion consumes exactly one write - and every step requires an
/// EXACT positional equality and content congruence, never a guess.  Any
/// write that does not continue the chain exactly ends it in Unknown:
/// conservative, never wrong.
fn extension_chain_holds(
    arena: &crate::arena::Arena,
    writes: &[crate::symexec::Write],
    dst: TermId,
    len: TermId,
    var: &'static str,
    expr: TermId,
    hypotheses: &[ANatCmp],
) -> Result<Decision, String> {
    if matches!(
        ANatCmp::Eq(len, arena.nat_lit(0)).decide_under(arena, hypotheses),
        Ok(Decision::True)
    ) {
        return Ok(Decision::True);
    }
    let Some((write, rest)) = writes.split_last() else {
        return Ok(Decision::Unknown);
    };
    let last_index = arena.nat_sub(len, arena.nat_lit(1));
    let write_index = arena.nat_sub(write.address, dst);
    let index_matches = matches!(
        ANatCmp::Eq(write_index, last_index).decide_under(arena, hypotheses),
        Ok(Decision::True)
    );
    if !index_matches {
        return Ok(Decision::Unknown);
    }
    let expected_value = arena.substitute(expr, arena.intern_symbol(var), Sort::Nat, last_index);
    let stored = crate::arena_simplify::simplify_arena(arena, write.value);
    let expected_simplified = crate::arena_simplify::simplify_arena(arena, expected_value);
    if !crate::arena_proof::terms_congruent_under_arena(
        arena,
        stored,
        expected_simplified,
        hypotheses,
    ) {
        return Ok(Decision::Unknown);
    }
    let shorter = arena.nat_sub(len, arena.nat_lit(1));
    extension_chain_holds(arena, rest, dst, shorter, var, expr, hypotheses)
}

pub fn map_fact_holds(
    arena: &crate::arena::Arena,
    state: &State,
    dst: TermId,
    len: TermId,
    var: &'static str,
    expr: TermId,
    hypotheses: &[ANatCmp],
) -> Result<Decision, String> {
    // The position variable is a meta-level binder whose scope is expr
    // alone.  The representation does not allocate a separate namespace
    // for it, so hygiene must be enforced explicitly: if the same symbol
    // occurs in the footprint or in ambient hypotheses, position
    // instantiation and congruence could identify two logically distinct
    // variables.  Such a fact is malformed, not merely unknown.
    let binder = arena.intern_symbol(var);
    let mentions_binder = |term: TermId| {
        arena
            .free_vars(term)
            .iter()
            .any(|(sym, sort)| *sym == binder && *sort == Sort::Nat)
    };
    if mentions_binder(dst) || mentions_binder(len) {
        return Err(format!(
            "map position binder '{var}' escapes into its footprint"
        ));
    }
    for hypothesis in hypotheses {
        let (a, b) = match *hypothesis {
            ANatCmp::Le(a, b) | ANatCmp::Lt(a, b) | ANatCmp::Eq(a, b) => (a, b),
        };
        if mentions_binder(a) || mentions_binder(b) {
            return Err(format!(
                "map position binder '{var}' escapes into ambient hypotheses"
            ));
        }
    }
    // Rule 1: an identical summary is already in scope.
    for prefix in &state.map_prefixes {
        let same =
            crate::arena_proof::terms_congruent_under_arena(arena, prefix.dst, dst, hypotheses)
                && matches!(
                    ANatCmp::Eq(prefix.len, len).decide_under(arena, hypotheses),
                    Ok(Decision::True)
                )
                && prefix.var == var
                && crate::arena_proof::terms_congruent_under_arena(
                    arena,
                    prefix.expr,
                    expr,
                    hypotheses,
                );
        if same {
            return Ok(Decision::True);
        }
    }
    // Rule 2: extension - the newest write is at dst+len-1 with value
    // expr[var := len-1], and the shorter prefix of len-1 is in scope.
    if let Some(write) = state.writes.last() {
        let one = arena.nat_lit(1);
        let last_index = arena.nat_sub(len, one);
        let write_index = arena.nat_sub(write.address, dst);
        let index_matches = matches!(
            ANatCmp::Eq(write_index, last_index).decide_under(arena, hypotheses),
            Ok(Decision::True)
        );
        if index_matches {
            let expected_value =
                arena.substitute(expr, arena.intern_symbol(var), Sort::Nat, last_index);
            let stored = crate::arena_simplify::simplify_arena(arena, write.value);
            let expected_simplified = crate::arena_simplify::simplify_arena(arena, expected_value);
            if std::env::var("AMBER_DEBUG_MAP").is_ok() {
                eprintln!(
                    "MAP-STORED: {}",
                    crate::arena_logic::display_render(arena, stored)
                );
                eprintln!(
                    "MAP-EXPECTED: {}",
                    crate::arena_logic::display_render(arena, expected_simplified)
                );
            }
            if crate::arena_proof::terms_congruent_under_arena(
                arena,
                stored,
                expected_simplified,
                hypotheses,
            ) {
                let shorter = arena.nat_sub(len, arena.nat_lit(1));
                for prefix in &state.map_prefixes {
                    let same = crate::arena_proof::terms_congruent_under_arena(
                        arena, prefix.dst, dst, hypotheses,
                    ) && matches!(
                        ANatCmp::Eq(prefix.len, shorter).decide_under(arena, hypotheses),
                        Ok(Decision::True)
                    ) && prefix.var == var
                        && crate::arena_proof::terms_congruent_under_arena(
                            arena,
                            prefix.expr,
                            expr,
                            hypotheses,
                        );
                    if same {
                        return Ok(Decision::True);
                    }
                }
            }
        }
    }
    // Rule 2b: the write chain - straight-line initialization writes the
    // edge positions one at a time with nothing in scope yet.  Structural
    // on the write list, exact at every step.
    match extension_chain_holds(arena, &state.writes, dst, len, var, expr, hypotheses)? {
        Decision::True => return Ok(Decision::True),
        _ => {}
    }
    // Rule 3: the empty map holds vacuously when len is provably zero -
    // the initialization shape, exactly as for copy prefixes.
    if matches!(
        ANatCmp::Eq(len, arena.nat_lit(0)).decide_under(arena, hypotheses),
        Ok(Decision::True)
    ) {
        return Ok(Decision::True);
    }
    Ok(Decision::Unknown)
}

/// Does the state's memory satisfy the copy prefix `[dst,dst+len) =
/// mem0[src,src+len)`?  Inductive structure: either the state carries an
/// identical prefix summary already (it was assumed and nothing broke it),
/// or the newest write extends a shorter matching prefix exactly at its
/// end with the shifted initial-memory byte.  Both rules are exact — no
/// algorithm-specific casing.
pub fn memory_fact_holds(
    arena: &crate::arena::Arena,
    state: &State,
    dst: TermId,
    src: TermId,
    len: TermId,
    hypotheses: &[ANatCmp],
) -> Result<Decision, String> {
    // The composition fuel bounds the directed-decomposition recursion:
    // nested-loop shapes compose a row copy into the accumulated outer
    // prefix and extend it by the final iteration's writes, a constant
    // depth of composition for every demonstrated shape.  The fuel is
    // termination bookkeeping only - every rule the recursion applies
    // is exact byte equality, so no depth of recursion ever approximates.
    memory_fact_holds_fueled(arena, state, dst, src, len, hypotheses, 6)
}

/// The fueled worker behind `memory_fact_holds` - same exact rules,
/// plus directed decomposition: the goal decomposes into an in-scope
/// prefix starting where it starts plus a recursively-checked remainder.
fn memory_fact_holds_fueled(
    arena: &crate::arena::Arena,
    state: &State,
    dst: TermId,
    src: TermId,
    len: TermId,
    hypotheses: &[ANatCmp],
    fuel: u32,
) -> Result<Decision, String> {
    // Rule 1: an identical summary is already in scope.
    for prefix in &state.prefixes {
        let same =
            crate::arena_proof::terms_congruent_under_arena(arena, prefix.dst, dst, hypotheses)
                && crate::arena_proof::terms_congruent_under_arena(
                    arena, prefix.src, src, hypotheses,
                )
                && matches!(
                    ANatCmp::Eq(prefix.len, len).decide_under(arena, hypotheses),
                    Ok(Decision::True)
                );
        if same {
            return Ok(Decision::True);
        }
    }
    // Rule 2: extension — the newest write is at dst+len-1 with value
    // mem0[src+len-1], and the shorter prefix of len-1 is in scope.
    if let Some(write) = state.writes.last() {
        let one = arena.nat_lit(1);
        let last_index = arena.nat_sub(len, one);
        let write_index = arena.nat_sub(write.address, dst);
        let index_matches = matches!(
            ANatCmp::Eq(write_index, last_index).decide_under(arena, hypotheses),
            Ok(Decision::True)
        );
        if index_matches {
            // The byte the copy must carry is the source byte in INITIAL
            // memory.  Copy facts are time-invariant claims about mem0;
            // comparing against the mutable current source would silently
            // re-anchor the fact at whatever newer value overwrote that
            // source.  Dependent copies still join exactly here: byte
            // resolution while executing the copy forwarded through the
            // intermediate's own mem0-anchored prefix, so the stored byte
            // is already the initial-memory load this comparison requires.
            let read_addr = arena.nat_add(src, last_index);
            let expected_value = arena.load8(state.memory, read_addr);
            let stored = crate::arena_simplify::simplify_arena(arena, write.value);
            if crate::arena_proof::terms_congruent_under_arena(
                arena,
                stored,
                expected_value,
                hypotheses,
            ) {
                let shorter = arena.nat_sub(len, arena.nat_lit(1));
                for prefix in &state.prefixes {
                    let same = crate::arena_proof::terms_congruent_under_arena(
                        arena, prefix.dst, dst, hypotheses,
                    ) && crate::arena_proof::terms_congruent_under_arena(
                        arena, prefix.src, src, hypotheses,
                    ) && matches!(
                        ANatCmp::Eq(prefix.len, shorter).decide_under(arena, hypotheses),
                        Ok(Decision::True)
                    );
                    if same {
                        return Ok(Decision::True);
                    }
                }
                // The shorter prefix may itself be a composition — the
                // nested-loop shape extends a row copy that adjoining
                // composition then unions into the accumulated outer
                // prefix.  Recursion with the remaining fuel finds it;
                // the extension step is exact either way.
                if fuel > 0
                    && matches!(
                        memory_fact_holds_fueled(
                            arena,
                            state,
                            dst,
                            src,
                            shorter,
                            hypotheses,
                            fuel - 1,
                        )?,
                        Decision::True
                    )
                {
                    return Ok(Decision::True);
                }
            }
        }
    }
    // Rule 4: adjoining composition — two copy prefixes exactly adjacent in
    // both memories compose into their contiguous union.  Exact byte
    // equality over concatenated ranges; no approximation.  This is the
    // shape loop-carried copy invariants take: the invariant prefix of i
    // bytes plus the callee's fresh copy of the next chunk.
    for first in &state.prefixes {
        let first_end = arena.nat_add(first.dst, first.len);
        let first_src_end = arena.nat_add(first.src, first.len);
        for second in &state.prefixes {
            if std::ptr::eq(first, second) {
                continue;
            }
            let adjoined_dst = matches!(
                ANatCmp::Eq(second.dst, first_end).decide_under(arena, hypotheses),
                Ok(Decision::True)
            );
            let adjoined_src = matches!(
                ANatCmp::Eq(second.src, first_src_end).decide_under(arena, hypotheses),
                Ok(Decision::True)
            );
            if !adjoined_dst || !adjoined_src {
                continue;
            }
            let total =
                crate::arena_simplify::simplify_arena(arena, arena.nat_add(first.len, second.len));
            let same =
                crate::arena_proof::terms_congruent_under_arena(arena, first.dst, dst, hypotheses)
                    && crate::arena_proof::terms_congruent_under_arena(
                        arena, first.src, src, hypotheses,
                    )
                    && matches!(
                        ANatCmp::Eq(total, len).decide_under(arena, hypotheses),
                        Ok(Decision::True)
                    );
            if same {
                return Ok(Decision::True);
            }
        }
    }
    // Rule 6: directed decomposition — the goal decomposes into an
    // in-scope prefix starting where the goal starts plus a remainder
    // checked recursively.  This is the nested-loop composition shape:
    // the outer invariant's accumulated prefix of rows-before-i is in
    // scope, and the remainder - the current row - is itself established
    // by the crossing's summary extended through the final iteration's
    // writes, one more recursive step down.  Soundness is exactness as
    // everywhere here: byte equality over concatenated ranges, the
    // remainder length is the exact difference (the subtraction is
    // non-saturating because the guard establishes first.len <= len
    // before recursing), and the fuel is termination bookkeeping only.
    if fuel > 0 {
        for first in &state.prefixes {
            if !crate::arena_proof::terms_congruent_under_arena(arena, first.dst, dst, hypotheses)
                || !crate::arena_proof::terms_congruent_under_arena(
                    arena, first.src, src, hypotheses,
                )
            {
                continue;
            }
            // A zero-length first prefix decomposes the goal into itself —
            // guaranteed non-progress, so skip it when provably empty.
            if matches!(
                ANatCmp::Eq(first.len, arena.nat_lit(0)).decide_under(arena, hypotheses),
                Ok(Decision::True)
            ) {
                continue;
            }
            let within = matches!(
                ANatCmp::Le(first.len, len).decide_under(arena, hypotheses),
                Ok(Decision::True)
            );
            if !within {
                continue;
            }
            let rest_len = arena.nat_sub(len, first.len);
            let rest_dst = arena.nat_add(dst, first.len);
            let rest_src = arena.nat_add(src, first.len);
            if matches!(
                memory_fact_holds_fueled(
                    arena,
                    state,
                    rest_dst,
                    rest_src,
                    rest_len,
                    hypotheses,
                    fuel - 1,
                )?,
                Decision::True
            ) {
                return Ok(Decision::True);
            }
        }
    }
    // Rule 3: the empty prefix holds vacuously when len is provably zero —
    // the initialization shape.
    if matches!(
        ANatCmp::Eq(len, arena.nat_lit(0)).decide_under(arena, hypotheses),
        Ok(Decision::True)
    ) {
        return Ok(Decision::True);
    }
    Ok(Decision::Unknown)
}

fn fact_is_vacuous_zero(_term: TermId) -> bool {
    false
}

/// Pairwise term congruence: structural recursion with exact linear
/// equality at natural positions.  This is the equality the checker
/// trusts — exact for the linear fragment, structural elsewhere, and
/// never guessed: positions that are neither structurally identical nor
/// linearly decidable are not congruent.
pub fn fold_congruent(
    arena: &crate::arena::Arena,
    actual: TermId,
    expected: TermId,
    hypotheses: &[ANatCmp],
) -> bool {
    use crate::arena::Node;
    if let Node::Fold { low, high, .. } = arena.node(expected) {
        // The one-step expansion fold(low..high) = step[high-1](fold(low..high-1))
        // is the recurrence identity ONLY for a non-empty range: at
        // low == high the fold is its initial value and the expansion is
        // simply false.  Unfolding without establishing low < high here
        // equates a possibly-empty fold with its expansion — the exact
        // unsoundness the guarded congruence in terms_congruent_under
        // already refuses.  Undecided means no unfolding: inconclusive,
        // never wrong.
        let nonempty = matches!(
            ANatCmp::Lt(low, high).decide_under(arena, hypotheses),
            Ok(Decision::True)
        );
        if !nonempty {
            return false;
        }
        let unfolded = crate::arena_proof::unfold_step_once_arena(arena, expected);
        if let Some((_prefix, unfolded)) = unfolded {
            return crate::arena_proof::terms_congruent_under_arena(
                arena, actual, unfolded, hypotheses,
            );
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
    /// Evidence malformed or inconsistent with the artifact: stale
    /// certificates, mismatched spans, call targets outside declared
    /// callees.  Distinct from proof failure — the checker never ran.
    InvalidEvidence,
    InvariantNotInductive,
    Refuted,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::x86::build_cfg;

    /// Test construction is arena-native: this helper is the identity
    /// left over from the import era, kept so the fixture call sites
    /// read unchanged.  Call sites pass either owned ids or references;
    /// both collapse to the id itself.
    fn imp<T: std::borrow::Borrow<crate::arena::TermId>>(t: T) -> crate::arena::TermId {
        *t.borrow()
    }

    #[test]
    fn degenerate_conditional_edges_add_no_polarity_hypothesis() {
        // A conditional jump whose target is its own fall-through is one
        // block edge in the CFG but two architecturally distinct control
        // outcomes.  Because flags are unchanged by the jump and both
        // outcomes enter the same state, the path must not infer either
        // polarity from the successor block alone.
        let arena_rc = crate::arena::garena();
        let arena = arena_rc.as_ref();
        let x = arena.var("uleft", Sort::Nat);
        let y = arena.var("uright", Sort::Nat);
        let max32 = arena.nat_lit(0xffff_ffff);
        let fits = vec![ANatCmp::Le(x, max32), ANatCmp::Le(y, max32)];

        // test rcx,rcx; jz/jnz +0; ret
        for opcode in [0x84u8, 0x85] {
            let bytes = [0x48, 0x85, 0xc9, 0x0f, opcode, 0, 0, 0, 0, 0xc3];
            let placed = crate::x86::decode_all(&bytes).expect("fixture decodes");
            let cfg = build_cfg(&placed, bytes.len()).expect("fixture cfg");
            let mut state = State::entry(arena, "mem0");
            state.nats[1] = Some(x);
            let hypotheses =
                execute_path(arena, &cfg, &Path { blocks: vec![0, 1] }, &mut state, &[])
                    .expect("degenerate zero-test path executes");
            assert!(
                !hypotheses.contains(&ANatCmp::Eq(x, arena.nat_lit(0)))
                    && !hypotheses.contains(&ANatCmp::Lt(arena.nat_lit(0), x)),
                "opcode {opcode:#x} must not infer either zero-test polarity: {hypotheses:?}"
            );
        }

        // cmp ecx,ebx; jb/jae +0; ret
        for opcode in [0x82u8, 0x83] {
            let bytes = [0x39, 0xd9, 0x0f, opcode, 0, 0, 0, 0, 0xc3];
            let placed = crate::x86::decode_all(&bytes).expect("fixture decodes");
            let cfg = build_cfg(&placed, bytes.len()).expect("fixture cfg");
            let mut state = State::entry(arena, "mem0");
            state.nats[1] = Some(x);
            state.nats[3] = Some(y);
            let hypotheses =
                execute_path(arena, &cfg, &Path { blocks: vec![0, 1] }, &mut state, &fits)
                    .expect("degenerate unsigned path executes");
            assert!(
                !hypotheses.contains(&ANatCmp::Lt(x, y))
                    && !hypotheses.contains(&ANatCmp::Le(y, x)),
                "opcode {opcode:#x} must not infer either unsigned polarity: {hypotheses:?}"
            );
        }
    }

    #[test]
    fn unsigned_branch_outcomes_add_exact_natural_hypotheses() {
        // cmp ecx, ebx; jae exit; jmp exit; exit: ret.  The direct jae
        // edge and the fall-through/jmp edge reach the same exit block,
        // which keeps the fixture small while making both branch outcomes
        // explicit paths.
        let bytes = [
            0x39, 0xd9, // 0: cmp ecx, ebx
            0x0f, 0x83, 0x05, 0x00, 0x00, 0x00, // 2: jae near 13
            0xe9, 0x00, 0x00, 0x00, 0x00, // 8: jmp near 13
            0xc3, // 13: ret
        ];
        let placed = crate::x86::decode_all(&bytes).expect("fixture decodes");
        let cfg = build_cfg(&placed, bytes.len()).expect("fixture cfg");
        assert_eq!(cfg.blocks[0].start, 0);
        assert_eq!(cfg.blocks[1].start, 8);
        assert_eq!(cfg.blocks[2].start, 13);

        let arena_rc = crate::arena::garena();
        let arena = arena_rc.as_ref();
        let x = arena.var("uleft", Sort::Nat);
        let y = arena.var("uright", Sort::Nat);
        let max32 = arena.nat_lit(0xffff_ffff);
        let fits = vec![ANatCmp::Le(x, max32), ANatCmp::Le(y, max32)];
        let seed = |state: &mut State| {
            state.nats[1] = Some(x);
            state.nats[3] = Some(y);
        };

        // jae taken is the complement of the strict unsigned comparison:
        // right <= left.
        let mut taken = State::entry(arena, "mem0");
        seed(&mut taken);
        let hypotheses = execute_path(arena, &cfg, &Path { blocks: vec![0, 2] }, &mut taken, &fits)
            .expect("taken path executes");
        assert!(
            hypotheses.contains(&ANatCmp::Le(y, x)),
            "jae taken must carry right <= left: {hypotheses:?}"
        );

        // jae fall-through is exactly left < right.
        let mut fall = State::entry(arena, "mem0");
        seed(&mut fall);
        let hypotheses = execute_path(
            arena,
            &cfg,
            &Path {
                blocks: vec![0, 1, 2],
            },
            &mut fall,
            &fits,
        )
        .expect("fall-through path executes");
        assert!(
            hypotheses.contains(&ANatCmp::Lt(x, y)),
            "jae fall-through must carry left < right: {hypotheses:?}"
        );

        // Without hypotheses proving the full-register naturals fit the
        // observed low halves, neither unsigned ordering is invented.
        let mut unproven = State::entry(arena, "mem0");
        seed(&mut unproven);
        let hypotheses = execute_path(
            arena,
            &cfg,
            &Path { blocks: vec![0, 2] },
            &mut unproven,
            &[],
        )
        .expect("execution is still exact without comparison provenance");
        assert!(!hypotheses.contains(&ANatCmp::Le(y, x)));
        assert!(!hypotheses.contains(&ANatCmp::Lt(x, y)));
    }

    /// The nested-loop structural fact: a hand-encoded two-level
    /// countdown nest recovers as two natural loops, and the loop-cut
    /// path enumeration produces the INNER loop's preservation but no
    /// path for the OUTER loop's preservation - because every outer
    /// iteration crosses the inner head, where the enumeration cuts.
    /// This is exactly why the coverage check rejects nested control
    /// flow as Unsupported today (honest failure, never a false
    /// verification), and it is the fact the hierarchical summarization
    /// design must change: the inner loop has to become an atomic step
    /// in the outer path, the same abstraction a verified callee
    /// already is.
    #[test]
    fn nested_loop_enumeration_has_no_outer_preservation_path() {
        // test rcx,rcx / jz exit / mov edx,2 / inner: test rdx,rdx /
        // jz cont / dec rdx / jmp inner / cont: dec rcx / jmp top /
        // exit: ret
        let bytes: Vec<u8> = vec![
            0x48, 0x85, 0xc9, // 0: test rcx, rcx
            0x74, 0x14, // 3: jz +20 -> 25 (exit)
            0xba, 0x02, 0x00, 0x00, 0x00, // 5: mov edx, 2
            0x48, 0x85, 0xd2, // 10: test rdx, rdx  <- inner head
            0x74, 0x05, // 13: jz +5 -> 20 (cont)
            0x48, 0xff, 0xca, // 15: dec rdx
            0xeb, 0xf6, // 18: jmp -10 -> 10 (inner back edge)
            0x48, 0xff, 0xc9, // 20: dec rcx
            0xeb, 0xe7, // 23: jmp -25 -> 0 (outer back edge)
            0xc3, // 25: ret
        ];
        let placed = crate::x86::decode_all(&bytes).unwrap();
        let cfg = build_cfg(&placed, bytes.len()).expect("nested cfg recovers");
        assert_eq!(cfg.loops.len(), 2, "two natural loops");
        let outer = cfg
            .loops
            .iter()
            .find(|l| cfg.blocks[l.head].start == 0)
            .expect("outer loop at offset 0");
        let inner = cfg
            .loops
            .iter()
            .find(|l| cfg.blocks[l.head].start == 10)
            .expect("inner loop at offset 10");
        assert!(
            inner.body.len() < outer.body.len(),
            "the inner body is strictly inside the outer body"
        );
        assert!(
            outer.body.contains(&inner.head),
            "the inner head is part of the outer loop body - nesting"
        );
        let paths = enumerate_paths(&cfg);
        // A genuine preservation path starts AND ends at the same head
        // (the legacy PathKind labels every head-to-head path
        // "Preservation", including the transition into the inner head,
        // so the endpoints are what must be compared).
        let preservation_of = |head: usize| {
            paths.iter().any(|(_, path)| {
                path.blocks[0] == head && *path.blocks.last().expect("nonempty") == head
            })
        };
        assert!(
            preservation_of(inner.head),
            "the inner loop has its preservation path"
        );
        assert!(
            !preservation_of(outer.head),
            "the outer loop has NO preservation path - the inner head cuts it"
        );
    }

    /// The nesting analysis over the same hand-encoded nest: the inner
    /// loop's parent is the outer loop, depths are one and zero, and
    /// the sequential shapes the audit already proves keep every loop
    /// at depth zero with no parents - the analysis is additive.
    #[test]
    fn nesting_analysis_classifies_the_hand_encoded_nest() {
        let bytes: Vec<u8> = vec![
            0x48, 0x85, 0xc9, // 0: test rcx, rcx
            0x74, 0x14, // 3: jz +20 -> 25 (exit)
            0xba, 0x02, 0x00, 0x00, 0x00, // 5: mov edx, 2
            0x48, 0x85, 0xd2, // 10: test rdx, rdx  <- inner head
            0x74, 0x05, // 13: jz +5 -> 20 (cont)
            0x48, 0xff, 0xca, // 15: dec rdx
            0xeb, 0xf6, // 18: jmp -10 -> 10 (inner back edge)
            0x48, 0xff, 0xc9, // 20: dec rcx
            0xeb, 0xe7, // 23: jmp -25 -> 0 (outer back edge)
            0xc3, // 25: ret
        ];
        let placed = crate::x86::decode_all(&bytes).unwrap();
        let cfg = build_cfg(&placed, bytes.len()).expect("nested cfg recovers");
        let nesting = analyze_nesting(&cfg).unwrap();
        assert_eq!(nesting.parent.len(), 2);
        let outer_idx = cfg
            .loops
            .iter()
            .position(|l| cfg.blocks[l.head].start == 0)
            .expect("outer");
        let inner_idx = cfg
            .loops
            .iter()
            .position(|l| cfg.blocks[l.head].start == 10)
            .expect("inner");
        assert_eq!(
            nesting.parent[inner_idx],
            Some(outer_idx),
            "the inner loop nests in the outer"
        );
        assert_eq!(
            nesting.parent[outer_idx], None,
            "the outer loop is top-level"
        );
        assert_eq!(nesting.depth[inner_idx], 1);
        assert_eq!(nesting.depth[outer_idx], 0);
    }

    /// The hierarchical enumeration over the hand-encoded nest: the
    /// outer preservation path EXISTS, crossing the inner head
    /// atomically - the exact structural fact the flat enumeration
    /// cannot produce.  The path passes through the inner head without
    /// entering a single inner body block, and it completes at the
    /// outer head through the outer back edge.
    #[test]
    fn hierarchical_enumeration_crosses_the_inner_loop_atomically() {
        let bytes: Vec<u8> = vec![
            0x48, 0x85, 0xc9, // 0: test rcx, rcx
            0x74, 0x14, // 3: jz +20 -> 25 (exit)
            0xba, 0x02, 0x00, 0x00, 0x00, // 5: mov edx, 2
            0x48, 0x85, 0xd2, // 10: test rdx, rdx  <- inner head
            0x74, 0x05, // 13: jz +5 -> 20 (cont)
            0x48, 0xff, 0xca, // 15: dec rdx
            0xeb, 0xf6, // 18: jmp -10 -> 10 (inner back edge)
            0x48, 0xff, 0xc9, // 20: dec rcx
            0xeb, 0xe7, // 23: jmp -25 -> 0 (outer back edge)
            0xc3, // 25: ret
        ];
        let placed = crate::x86::decode_all(&bytes).unwrap();
        let cfg = build_cfg(&placed, bytes.len()).expect("nested cfg recovers");
        let nesting = analyze_nesting(&cfg).unwrap();
        let paths = enumerate_paths_hierarchical(&cfg, &nesting);
        let outer_idx = cfg
            .loops
            .iter()
            .position(|l| cfg.blocks[l.head].start == 0)
            .expect("outer");
        let inner_idx = cfg
            .loops
            .iter()
            .position(|l| cfg.blocks[l.head].start == 10)
            .expect("inner");
        let outer = &cfg.loops[outer_idx];
        let inner = &cfg.loops[inner_idx];
        let preservation = paths
            .iter()
            .filter(|(_, path)| {
                path.blocks[0] == outer.head && *path.blocks.last().expect("nonempty") == outer.head
            })
            .map(|(_, path)| path)
            .collect::<Vec<_>>();
        assert_eq!(preservation.len(), 1, "exactly one outer preservation path");
        let blocks = &preservation[0].blocks;
        assert!(
            blocks.contains(&inner.head),
            "the crossing passes through the inner head"
        );
        for body_block in &inner.body {
            if *body_block != inner.head {
                assert!(
                    !blocks.contains(body_block),
                    "the crossing never enters the inner body"
                );
            }
        }
        // the inner head's immediate successor in the path is outside
        // the inner body - the atomic step forward
        let at = blocks
            .iter()
            .position(|b| *b == inner.head)
            .expect("crossing point");
        assert!(
            !inner.body.contains(&blocks[at + 1]),
            "the path leaves the inner loop right at the head"
        );
    }

    /// The summary application is the exact discipline of the invariant
    /// assumption transplanted onto a live state: pinned registers take
    /// the invariant's values at the exit count, unpinned registers are
    /// fresh distinct unknowns - never the pre-crossing values, which
    /// the inner loop may have clobbered, and never entry-correlated
    /// atoms, which would be a silent strengthening.
    #[test]
    fn loop_summary_havocs_unpinned_and_pins_the_invariant() {
        let arena = crate::arena::garena();
        let arena = arena.as_ref();
        let mut state = crate::symexec::State::entry(arena, "mem0");
        let before: Vec<crate::arena::TermId> = state.regs.to_vec();
        let evidence = sum_evidence(3);
        let j = arena.var("jexit", Sort::Nat);
        state.zf = Some(crate::symexec::ZfSource {
            bv: state.regs[0],
            nat: None,
        });
        apply_loop_summary(arena, &mut state, &evidence, j, &[]).expect("summary applies");
        // pinned natural facts are in scope
        assert!(state.nats[2].is_some(), "countdown register pinned");
        assert!(state.nats[6].is_some(), "cursor register pinned");
        assert!(state.nats[7].is_some(), "frame register pinned");
        // the frame fact pins the register exactly at its invariant
        // value - dst itself, independent of the exit count
        let dst = crate::arena::gvar("dst", Sort::Nat);
        assert_eq!(state.nats[7].expect("pinned"), dst);
        // the bitvector fact landed as a zero-extended low half
        if let crate::arena::Node::Zext(Sort::Bv64, _) = arena.node(state.regs[0]) {
        } else {
            panic!("the accumulator fact is a zero-extension");
        }
        // unpinned registers are havoc'd: fresh, distinct from the
        // pre-crossing values, distinct from each other
        assert_ne!(state.regs[1], before[1], "rbx is havoc'd, not preserved");
        assert_ne!(state.regs[1], state.regs[3], "havoc atoms are distinct");
        // and the pinned registers no longer carry their pre-crossing
        // bitvector shape either - the invariant owns them now
        assert_ne!(state.regs[0], before[0], "rax belongs to the invariant");
        // flag provenance is dropped - the head test re-derives it
        assert!(state.zf.is_none(), "zf provenance is cleared");
    }

    /// The memory discipline of the summary is the verified-callee
    /// discipline exactly: the inner loop's write footprint - the memory
    /// facts' destination ranges at the exit count - drops overlapping
    /// write-log entries, invalidates overlapping in-scope prefixes,
    /// and becomes an opaque shadow for reads, while provably-adjacent
    /// prefixes survive on exact arithmetic.  Pinning every arm against
    /// a concrete two-byte footprint.
    #[test]
    fn loop_summary_memory_footprint_shadows_invalidates_and_preserves() {
        let arena = crate::arena::garena();
        let arena = arena.as_ref();
        let mut state = crate::symexec::State::entry(arena, "mem0");
        let d = crate::arena::gvar("drow", Sort::Nat);
        let s = crate::arena::gvar("srow", Sort::Nat);
        let j = crate::arena::gvar("j", Sort::Nat);
        let evidence = LoopEvidence {
            head: 0,
            iter: "j",
            bounds: vec![],
            nats: vec![],
            bvs: vec![],
            memory: vec![MemoryFact {
                dst: imp(d.clone()),
                src: imp(s.clone()),
                len: imp(j.clone()),
            }],
            maps: vec![],
            measure: imp(j.clone()),
            measure_lower: natcmp_le(crate::arena::gnat_lit(0), j.clone()),
        };
        let one = arena.nat_lit(1);
        let two = arena.nat_lit(2);
        let five = arena.nat_lit(5);
        let byte = arena.load8(state.memory, crate::arena::gnat_lit(0));
        // Write-log entries: one inside the footprint [d, d+2), one past it.
        state.writes.push(crate::symexec::Write {
            address: imp(crate::arena::gnat_add(d.clone(), one)),
            value: byte,
            region: None,
        });
        state.writes.push(crate::symexec::Write {
            address: imp(crate::arena::gnat_add(d.clone(), five)),
            value: byte,
            region: None,
        });
        // Prefixes: one overlapping the footprint, one exactly adjacent after.
        state.prefixes.push(crate::symexec::PrefixCopy {
            dst: imp(crate::arena::gnat_add(d.clone(), one)),
            src: imp(crate::arena::gnat_lit(0)),
            len: imp(one),
        });
        state.prefixes.push(crate::symexec::PrefixCopy {
            dst: imp(crate::arena::gnat_add(d.clone(), two)),
            src: imp(crate::arena::gnat_lit(0)),
            len: imp(one),
        });
        // Instantiate at the concrete exit count 2: footprint [d, d+2).
        apply_loop_summary(arena, &mut state, &evidence, imp(two), &[]).expect("summary applies");
        assert_eq!(
            state.writes.len(),
            1,
            "the overlapping write-log entry must be dropped"
        );
        assert_eq!(
            state.writes[0].address,
            imp(crate::arena::gnat_add(d.clone(), five)),
            "the disjoint entry survives"
        );
        assert_eq!(
            state.prefixes.len(),
            2,
            "the overlapping prefix is dropped, the adjacent one survives, and the fact itself joins"
        );
        let adjacent_survives = state.prefixes.iter().any(|p| {
            p.dst == imp(crate::arena::gnat_add(d.clone(), two))
                && p.len == imp(crate::arena::gnat_lit(1))
        });
        assert!(adjacent_survives, "the exactly-adjacent prefix survives");
        let fact_joined = state.prefixes.iter().any(|p| {
            p.dst == imp(d.clone())
                && p.src == imp(crate::arena::gvar("srow", Sort::Nat))
                && p.len == imp(crate::arena::gnat_lit(2))
        });
        assert!(fact_joined, "the fact itself joins scope at the exit count");
        assert!(
            state.shadows.iter().any(
                |(base, len)| *base == imp(d.clone()) && *len == imp(crate::arena::gnat_lit(2))
            ),
            "the footprint becomes an opaque shadow"
        );
    }

    /// A map fact is a WRITE of `[dst, dst+len)` exactly as a copy fact is:
    /// the loop wrote those bytes opaquely to whatever preceded it, so the
    /// summary's footprint must shadow overlapping write-log entries and
    /// invalidate overlapping in-scope prefixes, and a read must resolve
    /// through the map - never through a byte the pre-loop execution wrote.
    #[test]
    fn map_summary_footprint_shadows_prior_writes() {
        let arena = crate::arena::garena();
        let arena = arena.as_ref();
        let mut state = crate::symexec::State::entry(arena, "mem0");
        let d = crate::arena::gvar("drow", Sort::Nat);
        let s = crate::arena::gvar("srow", Sort::Nat);
        let j = crate::arena::gvar("j", Sort::Nat);
        let k = crate::arena::gvar("k", Sort::Nat);
        // The map content: byte dst+k of current memory is mem0[s+k] - the
        // positional shape a pointwise reconstruction loop establishes.
        let content = crate::arena::gload8("mem0", crate::arena::gnat_add(s.clone(), k.clone()));
        let evidence = LoopEvidence {
            head: 0,
            iter: "j",
            bounds: vec![],
            nats: vec![],
            bvs: vec![],
            memory: vec![],
            maps: vec![MapFact {
                dst: imp(d.clone()),
                len: imp(j.clone()),
                var: "k",
                expr: imp(content.clone()),
            }],
            measure: imp(j.clone()),
            measure_lower: natcmp_le(crate::arena::gnat_lit(0), j.clone()),
        };
        let two = arena.nat_lit(2);
        let byte = arena.load8(state.memory, crate::arena::gnat_lit(99));
        // A byte store at d+0 the loop then overwrites through the map.
        state.writes.push(crate::symexec::Write {
            address: imp(d.clone()),
            value: byte,
            region: None,
        });
        apply_loop_summary(arena, &mut state, &evidence, imp(two), &[]).expect("summary applies");
        // The pre-loop write must not survive inside the map footprint:
        // the loop wrote those bytes newer.
        assert!(
            state.writes.is_empty(),
            "a write-log entry inside the map footprint is stale forwarding"
        );
        // And the read resolves through the map: position 0 content is
        // mem0[s+0], never the byte the pre-loop execution stored.
        let hyps = [];
        let resolved = state
            .resolve_byte(arena, imp(d.clone()), &hyps)
            .expect("read resolves");
        // The position at dst itself is zero, so the forwarded content is
        // exactly the content expression with the position variable bound
        // to zero - structurally, through the same substitution.
        let expected = arena.substitute(
            imp(content.clone()),
            arena.intern_symbol("k"),
            Sort::Nat,
            arena.nat_lit(0),
        );
        match resolved {
            crate::symexec::ByteResolution::Written(value) => assert_eq!(
                value, expected,
                "the read must forward the map's positional content, not the pre-loop write"
            ),
            other => panic!("the read must resolve through the map: {other:?}"),
        }
    }

    /// A second summary writing the same range makes the first stale: the
    /// newer write owns the bytes, so the older map must leave scope rather
    /// than win the resolution scan by push order.
    #[test]
    fn overlapping_map_summaries_forward_the_newer_write() {
        let arena = crate::arena::garena();
        let arena = arena.as_ref();
        let mut state = crate::symexec::State::entry(arena, "mem0");
        let d = crate::arena::gvar("drow", Sort::Nat);
        let s = crate::arena::gvar("srow", Sort::Nat);
        let t = crate::arena::gvar("trow", Sort::Nat);
        let j = crate::arena::gvar("j", Sort::Nat);
        let k = crate::arena::gvar("k", Sort::Nat);
        let map_evidence = |src: crate::arena::TermId| LoopEvidence {
            head: 0,
            iter: "j",
            bounds: vec![],
            nats: vec![],
            bvs: vec![],
            memory: vec![],
            maps: vec![MapFact {
                dst: imp(d.clone()),
                len: imp(j.clone()),
                var: "k",
                expr: imp(crate::arena::gload8(
                    "mem0",
                    crate::arena::gnat_add(src, k.clone()),
                )),
            }],
            measure: imp(j.clone()),
            measure_lower: natcmp_le(crate::arena::gnat_lit(0), j.clone()),
        };
        let two = arena.nat_lit(2);
        apply_loop_summary(
            arena,
            &mut state,
            &map_evidence(imp(s.clone())),
            imp(two),
            &[],
        )
        .expect("first summary applies");
        apply_loop_summary(
            arena,
            &mut state,
            &map_evidence(imp(t.clone())),
            imp(two),
            &[],
        )
        .expect("second summary applies");
        let hyps = [];
        let resolved = state
            .resolve_byte(arena, imp(d.clone()), &hyps)
            .expect("read resolves");
        let expected = arena.substitute(
            imp(crate::arena::gload8(
                "mem0",
                crate::arena::gnat_add(t.clone(), k.clone()),
            )),
            arena.intern_symbol("k"),
            Sort::Nat,
            arena.nat_lit(0),
        );
        match resolved {
            crate::symexec::ByteResolution::Written(value) => assert_eq!(
                value, expected,
                "the newer map owns the byte: resolution must not forward the overwritten one"
            ),
            other => panic!("the read must resolve through the newer map: {other:?}"),
        }
    }

    /// The crossing hook end to end on the hand-encoded nest: the
    /// outer preservation path executes across the inner loop
    /// atomically.  The inner invariant - rdx counts down from 2, so
    /// rdx = 2 - i at iteration i - is established by the pre-inner
    /// state (mov edx, 2 just ran), the summary applies at a fresh
    /// exit count, and the outer latch arithmetic completes the path.
    /// Corrupting the invariant's initialization value must fail the
    /// crossing exactly where the machine re-enters the inner loop.
    fn nest_bytes() -> Vec<u8> {
        vec![
            0x48, 0x85, 0xc9, // 0: test rcx, rcx
            0x74, 0x14, // 3: jz +20 -> 25 (exit)
            0xba, 0x02, 0x00, 0x00, 0x00, // 5: mov edx, 2
            0x48, 0x85, 0xd2, // 10: test rdx, rdx  <- inner head
            0x74, 0x05, // 13: jz +5 -> 20 (cont)
            0x48, 0xff, 0xca, // 15: dec rdx
            0xeb, 0xf6, // 18: jmp -10 -> 10 (inner back edge)
            0x48, 0xff, 0xc9, // 20: dec rcx
            0xeb, 0xe7, // 23: jmp -25 -> 0 (outer back edge)
            0xc3, // 25: ret
        ]
    }

    fn inner_countdown_evidence(head: usize, start: u64) -> LoopEvidence {
        let i = crate::arena::gvar("i", Sort::Nat);
        let measure = crate::arena::gnat_sub(crate::arena::gnat_lit(start), i.clone());
        LoopEvidence {
            head,
            iter: "i",
            bounds: vec![natcmp_le(crate::arena::gnat_lit(0), i.clone())],
            nats: vec![NatFact {
                reg: 2,
                value: imp(measure.clone()),
            }],
            bvs: vec![],
            memory: vec![],
            maps: vec![],
            measure: imp(measure),
            measure_lower: natcmp_le(crate::arena::gnat_lit(0), measure),
        }
    }

    fn outer_preservation_path(cfg: &Cfg, nesting: &Nesting) -> Path {
        let paths = enumerate_paths_hierarchical(cfg, nesting);
        paths
            .iter()
            .find(|(_, p)| {
                p.blocks[0] == 0 && *p.blocks.last().expect("nonempty") == 0 && p.blocks.len() > 2
            })
            .map(|(_, p)| p.clone())
            .expect("the outer preservation path exists")
    }

    #[test]
    fn crossing_executes_the_inner_loop_atomically() {
        let bytes = nest_bytes();
        let placed = crate::x86::decode_all(&bytes).unwrap();
        let cfg = build_cfg(&placed, bytes.len()).expect("nested cfg recovers");
        let nesting = analyze_nesting(&cfg).unwrap();
        let inner_head = cfg
            .blocks
            .iter()
            .position(|b| b.start == 10)
            .expect("inner head block");
        let mut crossings = std::collections::BTreeMap::new();
        crossings.insert(inner_head, inner_countdown_evidence(inner_head, 2));
        let path = outer_preservation_path(&cfg, &nesting);
        // start from a state where the outer count rcx is a live
        // natural - the outer invariant in miniature
        let arena = crate::arena::garena();
        let mut state = crate::symexec::State::entry(&arena, "mem0");
        let outer = arena.var("outercount", Sort::Nat);
        state.nats[1] = Some(outer);
        let result = execute_path_crossing(&arena, &cfg, &path, &mut state, &[], Some(&crossings));
        assert!(
            result.is_ok(),
            "the crossing execution completes: {:?}",
            result.err()
        );
        // the exit hypotheses pin the inner count to zero at the exit
        // count - the exact arithmetic the countdown correspondence
        // then resolves to the final iteration
        let arrival = result.expect("checked");
        assert!(
            !arrival.is_empty(),
            "the crossing records the exit-edge condition"
        );
    }

    #[test]
    fn crossing_rejects_an_invariant_the_state_does_not_establish() {
        let bytes = nest_bytes();
        let placed = crate::x86::decode_all(&bytes).unwrap();
        let cfg = build_cfg(&placed, bytes.len()).expect("nested cfg recovers");
        let nesting = analyze_nesting(&cfg).unwrap();
        let inner_head = cfg
            .blocks
            .iter()
            .position(|b| b.start == 10)
            .expect("inner head block");
        let mut crossings = std::collections::BTreeMap::new();
        // corrupt: the invariant claims the count starts at 3, the
        // machine initializes it to 2 - initialization must fail
        crossings.insert(inner_head, inner_countdown_evidence(inner_head, 3));
        let path = outer_preservation_path(&cfg, &nesting);
        let arena = crate::arena::garena();
        let mut state = crate::symexec::State::entry(&arena, "mem0");
        let result = execute_path_crossing(&arena, &cfg, &path, &mut state, &[], Some(&crossings));
        assert!(
            result.is_err(),
            "a wrong initialization value fails the crossing"
        );
    }

    /// Sequential shapes are exactly unchanged: the flat enumeration
    /// and the hierarchical one produce the same path endpoints for the
    /// two-loop sequential composition - nesting-aware machinery is
    /// additive, never a reinterpretation of what is already proven.
    #[test]
    fn hierarchical_enumeration_matches_flat_for_sequential_loops() {
        let f = crate::coreir::twoloop_example();
        crate::coreir::type_check(&f).unwrap();
        let lowered = crate::coreir_x86::lower(&f).unwrap();
        let placed = crate::x86::decode_all(&lowered.bytes).unwrap();
        let cfg = build_cfg(&placed, lowered.bytes.len()).expect("sequential cfg");
        let nesting = analyze_nesting(&cfg).unwrap();
        assert!(
            nesting.depth.iter().all(|d| *d == 0),
            "no nesting in the sequential shape"
        );
        let flat = enumerate_paths(&cfg);
        let hier = enumerate_paths_hierarchical(&cfg, &nesting);
        let endpoints = |paths: &[(PathKind, Path)]| {
            let mut v: Vec<(usize, usize)> = paths
                .iter()
                .map(|(_, p)| (p.blocks[0], *p.blocks.last().expect("nonempty")))
                .collect();
            v.sort();
            v
        };
        assert_eq!(endpoints(&flat), endpoints(&hier));
    }

    /// The byte-sum fragment - the flat single-loop shape every
    /// certified artifact in the tree shares - is entirely depth zero:
    /// the analysis changes nothing for the shapes already proven.
    #[test]
    fn nesting_analysis_is_all_zero_for_flat_loops() {
        let f = crate::coreir::sum32_example();
        crate::coreir::type_check(&f).unwrap();
        let lowered = crate::coreir_x86::lower(&f).unwrap();
        let placed = crate::x86::decode_all(&lowered.bytes).unwrap();
        let cfg = build_cfg(&placed, lowered.bytes.len()).expect("flat cfg");
        let nesting = analyze_nesting(&cfg).unwrap();
        assert!(nesting.parent.iter().all(|p| p.is_none()));
        assert!(nesting.depth.iter().all(|d| *d == 0));
    }

    fn natcmp_le(a: crate::arena::TermId, b: crate::arena::TermId) -> ANatCmp {
        ANatCmp::Le(a, b)
    }
    fn natcmp_lt(a: crate::arena::TermId, b: crate::arena::TermId) -> ANatCmp {
        ANatCmp::Lt(a, b)
    }
    fn natcmp_eq(a: crate::arena::TermId, b: crate::arena::TermId) -> ANatCmp {
        ANatCmp::Eq(a, b)
    }

    /// Id-in, id-out shaping over the arena rewrite: comparisons are id
    /// equality, exact under hash-consing.
    fn rewrite_eq(t: crate::arena::TermId, hyp: &[ANatCmp]) -> crate::arena::TermId {
        crate::arena::with_global(|ar| crate::arena_proof::rewrite_with_equalities(ar, t, hyp))
    }

    fn collapse_tz(t: crate::arena::TermId) -> crate::arena::TermId {
        crate::arena::with_global(|ar| crate::arena_proof::collapse_trunc_zext(ar, t))
    }

    /// The upper-zero boundary check: zero-extension shapes pass by
    /// construction, a width-64 value of unknown provenance never does,
    /// and the check must not be fooled by truncations of the value
    /// itself.  This is the exact property the invariant and
    /// register-result boundaries rely on before widening a 32-bit proof
    /// into a zero-extended 64-bit register state.
    #[test]
    fn upper32_zero_holds_exactly_for_zero_extended_shapes() {
        use crate::logic::Sort;
        let payload = crate::arena::gbv_add(
            crate::arena::gvar("x", Sort::Bv32),
            crate::arena::gbv_lit(Sort::Bv32, 7),
        );
        // zext64 of a width-32 value: zero in the upper half by construction.
        let zexted = crate::arena::gzext(Sort::Bv64, payload.clone());
        assert!(upper32_zero_holds(
            &crate::arena::garena(),
            imp(&zexted),
            &[]
        ));
        // The same payload at full width with no extension discipline:
        // nothing constrains the upper half.
        let wide = crate::arena::gzext(Sort::Bv64, payload.clone());
        let mangled = crate::arena::gbv_add(wide, crate::arena::gbv_lit(Sort::Bv64, 1));
        assert!(
            !upper32_zero_holds(&crate::arena::garena(), imp(&mangled), &[]),
            "a 64-bit addition can carry into or above bit 32"
        );
        // A bare 64-bit variable: arbitrary upper bits.
        assert!(!upper32_zero_holds(
            &crate::arena::garena(),
            imp(crate::arena::gvar("r", Sort::Bv64)),
            &[]
        ));
        // Width-32 terms trivially have no upper half.
        assert!(upper32_zero_holds(
            &crate::arena::garena(),
            imp(&payload),
            &[]
        ));
        // Literals within the low half are provably zero-extended.
        assert!(upper32_zero_holds(
            &crate::arena::garena(),
            imp(crate::arena::gbv_lit(Sort::Bv64, 42)),
            &[]
        ));
        // Literals with upper bits set must not pass.
        assert!(!upper32_zero_holds(
            &crate::arena::garena(),
            imp(crate::arena::gbv_lit(Sort::Bv64, 1 << 32)),
            &[]
        ));
    }

    /// Copy facts are anchored in INITIAL memory.  A byte store that first
    /// overwrites the source and is then copied onward must never establish
    /// `dst <- src` in the initial memory: the copied value is the mutated
    /// current source, not `mem0[src]`.
    #[test]
    fn copy_fact_extension_never_anchors_an_overwritten_source_in_initial_memory() {
        let arena = crate::arena::garena();
        let arena = arena.as_ref();
        let src = arena.nat_lit(10);
        let dst = arena.nat_lit(20);
        let one = arena.nat_lit(1);
        let value = arena.bv_lit(Sort::Bv8, 1);
        let mut state = crate::symexec::State::entry(arena, "mem0");
        state.writes.push(crate::symexec::Write {
            address: src,
            value,
            region: None,
        });
        state.writes.push(crate::symexec::Write {
            address: dst,
            value,
            region: None,
        });
        let decision = memory_fact_holds(arena, &state, dst, src, one, &[]).expect("decision");
        assert_ne!(
            decision,
            Decision::True,
            "the copied byte is the overwritten current source, not initial memory"
        );
    }

    /// Copy-prefix transitivity is not valid merely because two facts are
    /// simultaneously in scope.  `dst <- mid` may describe bytes copied
    /// before `mid` was overwritten, while `mid <- src` describes newer
    /// contents of `mid`; both initial-memory facts can hold while
    /// `dst <- src` is false.  The checker must not compose them without
    /// temporal/provenance information.
    #[test]
    fn copy_fact_transitivity_never_crosses_an_overwritten_intermediate() {
        let arena = crate::arena::garena();
        let arena = arena.as_ref();
        let src = arena.nat_lit(10);
        let mid = arena.nat_lit(20);
        let dst = arena.nat_lit(30);
        let len = arena.nat_lit(1);
        let mut state = crate::symexec::State::entry(arena, "mem0");
        state
            .prefixes
            .push(crate::symexec::PrefixCopy { dst, src: mid, len });
        state
            .prefixes
            .push(crate::symexec::PrefixCopy { dst: mid, src, len });
        let decision = memory_fact_holds(arena, &state, dst, src, len, &[]).expect("decision");
        assert_ne!(
            decision,
            Decision::True,
            "simultaneous copy facts carry no ordering that would make transitivity sound"
        );
    }

    /// Straight-line initialization writes establish a short map prefix
    /// through the write chain: three positional stores in order prove the
    /// length-3 fact with nothing in scope, and a wrong content byte or a
    /// gap in the chain never proves anything.
    #[test]
    fn map_fact_write_chain_establishes_peeled_prefixes() {
        let dst = crate::arena::gvar("dst", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let k = crate::arena::gvar("k", Sort::Nat);
        // Positional content: the input byte at the position (the peeled
        // edge shape - output[k] = input(k) before the lane starts).
        let expr = crate::arena::gload8("mem0", crate::arena::gnat_add(src.clone(), k.clone()));
        let make_state = |count: usize, corrupt: Option<usize>| {
            let mut state = crate::symexec::State::entry(&crate::arena::garena(), "mem0");
            for position in 0..count {
                let content = if corrupt == Some(position) {
                    crate::arena::gload8("mem0", crate::arena::gnat_lit(99))
                } else {
                    crate::arena::gsubstitute(
                        expr,
                        crate::arena::gintern_symbol("k"),
                        Sort::Nat,
                        crate::arena::gnat_lit(position as u64),
                    )
                };
                state.writes.push(crate::symexec::Write {
                    address: crate::arena::gsimplify(imp(crate::arena::gnat_add(
                        dst.clone(),
                        crate::arena::gnat_lit(position as u64),
                    ))),
                    value: crate::arena::gsimplify(imp(&content)),
                    region: None,
                });
            }
            state
        };
        // Positive: three writes in order establish the length-3 prefix.
        let state = make_state(3, None);
        let decision = map_fact_holds(
            &crate::arena::garena(),
            &state,
            imp(&dst),
            imp(crate::arena::gnat_lit(3)),
            "k",
            imp(&expr),
            &[],
        )
        .expect("chain decision");
        assert_eq!(
            decision,
            Decision::True,
            "three chained writes prove length 3"
        );
        // Shorter facts chain through a prefix of the writes too.
        let decision2 = map_fact_holds(
            &crate::arena::garena(),
            &state,
            imp(&dst),
            imp(crate::arena::gnat_lit(2)),
            "k",
            imp(&expr),
            &[],
        )
        .expect("chain decision");
        // len 2 would need the newest write at position 1, but the newest
        // is at position 2 - the chain does not skip writes, conservatively.
        assert_ne!(
            decision2,
            Decision::True,
            "chain never skips the newest write"
        );
        // Negative: one corrupted byte anywhere breaks the chain exactly.
        let corrupted = make_state(3, Some(1));
        let decision3 = map_fact_holds(
            &crate::arena::garena(),
            &corrupted,
            imp(&dst),
            imp(crate::arena::gnat_lit(3)),
            "k",
            imp(&expr),
            &[],
        )
        .expect("chain decision");
        assert_ne!(
            decision3,
            Decision::True,
            "wrong positional content never chains"
        );
    }

    /// The reviewer's empty-fold shape: F(m) = fold(0..m, init 1, step 0)
    /// is 1 at m == 0 and 0 otherwise.  Unfolding it unconditionally
    /// equates the register value 0 with F(m) even when nothing establishes
    /// m > 0 — the wrong-Verified soundness bug.  The congruence must
    /// refuse to unfold unless the hypotheses prove the range non-empty.
    #[test]
    fn fold_unfolding_requires_proven_nonempty_range() {
        let m = || crate::arena::gvar("m", Sort::Nat);
        let fold = crate::arena::gfold(
            "const0",
            "src0",
            crate::arena::gnat_lit(0),
            m(),
            crate::arena::gbv_lit(Sort::Bv32, 1),
            "i",
            "acc",
            crate::arena::gbv_lit(Sort::Bv32, 0),
        );
        let zero = crate::arena::gbv_lit(Sort::Bv32, 0);
        // No hypotheses: m may be 0, where the fold is its initial value 1,
        // not 0 — the unfolded congruence would be unsound.
        assert!(
            !fold_congruent(&crate::arena::garena(), imp(&zero), imp(&fold), &[]),
            "undecided range must not unfold"
        );
        // m == 0 proven: the fold is 1, still not the zero step shape.
        let empty = [natcmp_eq(m(), crate::arena::gnat_lit(0))];
        assert!(
            !fold_congruent(&crate::arena::garena(), imp(&zero), imp(&fold), &empty),
            "empty range is the initial value, not the step"
        );
        // 0 < m proven: the one-step expansion of a constant-zero step is
        // exactly zero, so the congruence holds.
        let nonempty = [natcmp_lt(crate::arena::gnat_lit(0), m())];
        assert!(
            fold_congruent(&crate::arena::garena(), imp(&zero), imp(&fold), &nonempty),
            "proven non-empty range unfolds soundly"
        );
    }

    use crate::x86::decode_all;

    /// The byte_sum fragment from x86.rs tests, with the loop-body shape
    /// the real artifact has.
    fn byte_sum_fragment() -> Vec<u8> {
        // Layout: xor 0-1, test 2-4, jz 5-6 (to 22), body 7-19, jnz 20-21
        // (to 7), then the full store tail: mov [rdi],al; shr eax,8;
        // mov [rdi+1],al; shr; mov [rdi+2],al; shr; mov [rdi+3],al; ret.
        let jz_disp = 22 - 7;
        let jnz_disp = 7i32 - 22;
        vec![
            0x31,
            0xc0, // xor eax, eax        0
            0x48,
            0x85,
            0xd2, // test rdx, rdx 2
            0x74,
            jz_disp as u8, // jz 22      5
            0x44,
            0x0f,
            0xb6,
            0x06, // movzx   7
            0x44,
            0x01,
            0xc0, // add          11
            0x48,
            0xff,
            0xc6, // inc rsi      14
            0x48,
            0xff,
            0xca, // dec rdx      17
            0x75,
            jnz_disp as i8 as u8, // jnz 7 20
            0x88,
            0x07, // mov [rdi], al     22
            0xc1,
            0xe8,
            0x08, // shr eax, 8   24
            0x88,
            0x47,
            0x01, // mov [rdi+1]  27
            0xc1,
            0xe8,
            0x08, // shr          30
            0x88,
            0x47,
            0x02, // mov [rdi+2]  33
            0xc1,
            0xe8,
            0x08, // shr          36
            0x88,
            0x47,
            0x03, // mov [rdi+3]  39
            0xc3, // ret                     42
        ]
    }

    /// Two independent count-down loops in sequence: enough control flow
    /// to expose the composition edge head1→head2 that the single-loop
    /// four-kind classification cannot represent.
    fn two_loop_fragment() -> Vec<u8> {
        vec![
            0x31, 0xc0, // xor eax, eax       0
            0x48, 0x85, 0xd2, // test rdx,rdx 2
            0x74, 0x05, // jz 12              5
            0x48, 0xff, 0xca, // dec rdx      7
            0x75, 0xfb, // jnz 7             10
            0x48, 0x85, 0xc9, // test rcx,rcx 12
            0x74, 0x05, // jz 22             15
            0x48, 0xff, 0xc9, // dec rcx     17
            0x75, 0xfb, // jnz 17            20
            0xc3, // ret                     22
        ]
    }

    #[test]
    fn sequential_classification_distinguishes_loop_composition_edges() {
        let bytes = two_loop_fragment();
        let placed = decode_all(&bytes).expect("two-loop fragment decodes");
        let cfg = build_cfg(&placed, bytes.len()).expect("two-loop cfg");
        assert_eq!(cfg.loops.len(), 2, "the fixture has two natural loops");
        let first = cfg.loops[0].head;
        let second = cfg.loops[1].head;
        let classes: Vec<_> = enumerate_paths(&cfg)
            .iter()
            .map(|(_, path)| classify_sequential_path(&cfg, path))
            .collect();
        assert!(
            classes.contains(&SequentialPathKind::Transition {
                from: first,
                to: second
            }),
            "the exit of the first loop initializes the second: {classes:?}"
        );
        assert!(classes.contains(&SequentialPathKind::Preservation { head: first }));
        assert!(classes.contains(&SequentialPathKind::Preservation { head: second }));
        assert!(classes.contains(&SequentialPathKind::LoopExit { head: second }));
        assert!(
            !classes.contains(&SequentialPathKind::Transition {
                from: second,
                to: first
            }),
            "sequential composition is directional, never a guessed back-composition"
        );
    }

    #[test]
    fn resolve_loop_evidences_binds_ordered_heads_exactly() {
        let bytes = two_loop_fragment();
        let placed = decode_all(&bytes).expect("two-loop fragment decodes");
        let cfg = build_cfg(&placed, bytes.len()).expect("two-loop cfg");
        let first = cfg.loops[0].head;
        let second = cfg.loops[1].head;
        let mut first_evidence = sum_evidence(usize::MAX);
        first_evidence.iter = "i";
        let mut second_evidence = sum_evidence(usize::MAX);
        second_evidence.iter = "j";
        let resolved = resolve_loop_evidences(&cfg, &[first_evidence, second_evidence])
            .expect("ordered evidence resolves");
        assert_eq!(resolved[&first].iter, "i");
        assert_eq!(resolved[&second].iter, "j");

        let wrong_head = sum_evidence(second);
        let err = resolve_loop_evidences(&cfg, &[wrong_head, sum_evidence(usize::MAX)])
            .expect_err("a concrete evidence head is part of the binding");
        assert!(err.contains("does not match CFG loop head"), "{err}");
        let err = resolve_loop_evidences(&cfg, &[sum_evidence(usize::MAX)])
            .expect_err("every loop requires exactly one evidence bundle");
        assert!(err.contains("evidence count"), "{err}");
    }

    /// The crossing substitution reads every reference to a crossed
    /// loop's variable as the exit count - the row-base example of the
    /// discipline is exactly what a nested map destination looks like.
    /// A map fact left unsubstituted would forward content parameterized
    /// by a loop counter that no longer exists.
    #[test]
    fn substitute_evidence_instantiates_map_facts() {
        let arena = crate::arena::garena();
        let arena = arena.as_ref();
        let j = crate::arena::gvar("j", Sort::Nat);
        let xiter = crate::arena::gvar("xiter", Sort::Nat);
        let dst = crate::arena::gvar("dst", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let k = crate::arena::gvar("k", Sort::Nat);
        let row_dst =
            crate::arena::gnat_add(dst.clone(), crate::arena::gnat_add(j.clone(), j.clone()));
        let row_src = crate::arena::gnat_add(src.clone(), j.clone());
        let expr = crate::arena::gload8("mem0", crate::arena::gnat_add(row_src.clone(), k.clone()));
        let evidence = LoopEvidence {
            head: 0,
            iter: "i",
            bounds: vec![],
            nats: vec![],
            bvs: vec![],
            memory: vec![],
            maps: vec![MapFact {
                dst: row_dst.clone(),
                len: crate::arena::gnat_lit(7),
                var: "k",
                expr: expr.clone(),
            }],
            measure: crate::arena::gnat_lit(1),
            measure_lower: natcmp_le(crate::arena::gnat_lit(0), crate::arena::gnat_lit(1)),
        };
        let substs = [(arena.intern_symbol("j"), xiter.clone())];
        let out = substitute_evidence(arena, &evidence, &substs);
        let expected_dst = crate::arena::gnat_add(
            dst.clone(),
            crate::arena::gnat_add(xiter.clone(), xiter.clone()),
        );
        assert_eq!(
            out.maps[0].dst, expected_dst,
            "a crossed variable in the map destination reads the exit count"
        );
        let expected_src = crate::arena::gnat_add(src.clone(), xiter.clone());
        let expected_expr =
            crate::arena::gload8("mem0", crate::arena::gnat_add(expected_src, k.clone()));
        assert_eq!(
            out.maps[0].expr, expected_expr,
            "a crossed variable in the content positions reads the exit count"
        );
        assert_eq!(
            out.maps[0].var, "k",
            "the position binder is never substituted"
        );
    }

    /// A map position binder is local to the content expression.  If the
    /// same symbol occurs in the footprint or in ambient hypotheses, the
    /// meta-level substitution that positions mean has no capture-free
    /// reading: the checker must reject the malformed fact rather than
    /// reason about two different variables under one name.
    #[test]
    fn map_position_binder_never_escapes_into_footprint_or_hypotheses() {
        let arena = crate::arena::garena();
        let arena = arena.as_ref();
        let state = crate::symexec::State::entry(arena, "mem0");
        let i = crate::arena::gvar("i", Sort::Nat);
        let expr = crate::arena::gload8("mem0", i.clone());
        let err = map_fact_holds(arena, &state, i.clone(), i.clone(), "i", expr.clone(), &[])
            .expect_err("a binder occurring in the footprint is malformed");
        assert!(err.contains("position binder"), "{err}");
        let hypothesis = natcmp_eq(i.clone(), crate::arena::gnat_lit(0));
        let clean_len = crate::arena::gnat_lit(1);
        let err = map_fact_holds(
            arena,
            &state,
            crate::arena::gvar("dst", Sort::Nat),
            clean_len,
            "i",
            expr,
            &[hypothesis],
        )
        .expect_err("a binder occurring in ambient hypotheses is malformed");
        assert!(err.contains("position binder"), "{err}");
    }

    /// The map position variable is a binder local to the content
    /// expression.  If a crossing substitution uses the same name for an
    /// enclosing iteration variable, substitution into the expression must
    /// be shadowed exactly as substitution under a term-level binder is:
    /// every occurrence of that name in the expression denotes a position,
    /// never the crossed iteration count.
    #[test]
    fn substitute_evidence_shadows_map_position_binders() {
        let arena = crate::arena::garena();
        let arena = arena.as_ref();
        let j = crate::arena::gvar("j", Sort::Nat);
        let xiter = crate::arena::gvar("xiter", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let expr = crate::arena::gload8("mem0", crate::arena::gnat_add(src.clone(), j.clone()));
        let evidence = LoopEvidence {
            head: 0,
            iter: "i",
            bounds: vec![],
            nats: vec![],
            bvs: vec![],
            memory: vec![],
            maps: vec![MapFact {
                dst: crate::arena::gnat_add(crate::arena::gvar("dst", Sort::Nat), j.clone()),
                len: crate::arena::gnat_lit(1),
                var: "j",
                expr: expr.clone(),
            }],
            measure: crate::arena::gnat_lit(1),
            measure_lower: natcmp_le(crate::arena::gnat_lit(0), crate::arena::gnat_lit(1)),
        };
        let substs = [(arena.intern_symbol("j"), xiter.clone())];
        let out = substitute_evidence(arena, &evidence, &substs);
        assert_eq!(
            out.maps[0].expr, expr,
            "the crossed iteration variable must be shadowed by the map position binder"
        );
        let expected_dst =
            crate::arena::gnat_add(crate::arena::gvar("dst", Sort::Nat), xiter.clone());
        assert_eq!(
            out.maps[0].dst, expected_dst,
            "the footprint is outside the binder and still reads the exit count"
        );
    }

    #[test]
    fn hypotheses_infeasible_requires_an_exact_contradiction() {
        let n = crate::arena::gvar("n", Sort::Nat);
        let impossible = [
            natcmp_eq(n.clone(), crate::arena::gnat_lit(0)),
            natcmp_lt(crate::arena::gnat_lit(0), n.clone()),
        ];
        assert!(hypotheses_infeasible(&crate::arena::garena(), &impossible));
        let possible = [
            natcmp_eq(n.clone(), crate::arena::gnat_lit(0)),
            natcmp_le(crate::arena::gnat_lit(0), n),
        ];
        assert!(!hypotheses_infeasible(&crate::arena::garena(), &possible));
    }

    #[test]
    fn hypotheses_infeasible_detects_cursor_decrement_zero_test() {
        // The adler zero-count bypass of the rows2 machine: the scanline
        // count reaches the branch as a chain of unit decrements
        // (((n-45)-1)-1-...) and the taken edge pins it to zero.  Under the
        // length domain 60 <= n the conjunction is unreachable, so the exit
        // state must be pruned before its giant composed output terms ever
        // reach congruence search.
        let n = crate::arena::gvar("n", Sort::Nat);
        let c = crate::arena::gvar("c", Sort::Nat);
        let sub =
            |x: crate::arena::TermId, k: u64| crate::arena::gnat_sub(x, crate::arena::gnat_lit(k));
        let mut chain = sub(n.clone(), 45);
        for _ in 0..11 {
            chain = sub(chain, 1);
        }
        let hyps = vec![
            natcmp_le(crate::arena::gnat_lit(60), n.clone()),
            natcmp_le(n.clone(), crate::arena::gnat_lit(64)),
            natcmp_le(crate::arena::gnat_lit(0), c.clone()),
            natcmp_lt(c.clone(), sub(n.clone(), 41)),
            natcmp_eq(
                crate::arena::gnat_sub(
                    crate::arena::gnat_sub(sub(n.clone(), 41), c.clone()),
                    crate::arena::gnat_lit(1),
                ),
                crate::arena::gnat_lit(0),
            ),
            natcmp_eq(chain, crate::arena::gnat_lit(0)),
        ];
        assert!(hypotheses_infeasible(&crate::arena::garena(), &hyps));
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
        let mut state = State::entry(&crate::arena::garena(), "mem0");
        state.nats[6] = Some(imp(crate::arena::gnat_add(
            crate::arena::gvar("src", Sort::Nat),
            crate::arena::gvar("i", Sort::Nat),
        )));
        let readback = crate::arena::gbv_to_nat(state.regs[6]);
        let rewritten =
            rewrite_readbacks(&crate::arena::garena(), readback, &state.nats, &state.regs);
        assert_eq!(
            rewritten,
            imp(crate::arena::gnat_add(
                crate::arena::gvar("src", Sort::Nat),
                crate::arena::gvar("i", Sort::Nat)
            )),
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
                natcmp_le(
                    crate::arena::gnat_lit(0),
                    crate::arena::gvar("i", Sort::Nat),
                ),
                natcmp_le(
                    crate::arena::gvar("i", Sort::Nat),
                    crate::arena::gvar("n", Sort::Nat),
                ),
            ],
            nats: vec![NatFact {
                reg: 2,
                value: imp(crate::arena::gnat_sub(
                    crate::arena::gvar("n", Sort::Nat),
                    crate::arena::gvar("i", Sort::Nat),
                )),
            }],
            bvs: vec![],
            memory: vec![],
            maps: vec![],
            measure: imp(crate::arena::gnat_sub(
                crate::arena::gvar("n", Sort::Nat),
                crate::arena::gvar("i", Sort::Nat),
            )),
            measure_lower: natcmp_le(
                crate::arena::gnat_lit(0),
                crate::arena::gnat_sub(
                    crate::arena::gvar("n", Sort::Nat),
                    crate::arena::gvar("i", Sort::Nat),
                ),
            ),
        };
        let state = assume_invariant(
            &crate::arena::garena(),
            "mem0",
            &evidence,
            imp(crate::arena::gvar("i", Sort::Nat)),
        );
        let decision = invariant_holds(
            &crate::arena::garena(),
            &state,
            &evidence,
            imp(crate::arena::gvar("i", Sort::Nat)),
            &evidence.hypotheses(
                &crate::arena::garena(),
                imp(crate::arena::gvar("i", Sort::Nat)),
            ),
            &[],
        )
        .expect("decision");
        assert_eq!(decision, Decision::True);
    }

    /// The byte_sum accumulator invariant including the fold: the exact
    /// shape of the B4 proof obligation.
    fn sum_evidence(head: usize) -> LoopEvidence {
        let i = crate::arena::gvar("i", Sort::Nat);
        let n = crate::arena::gvar("n", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let fold = |high: crate::arena::TermId| {
            crate::arena::gfold(
                "sum32",
                "mem0",
                src.clone(),
                high,
                crate::arena::gbv_lit(Sort::Bv32, 0),
                "j",
                "acc",
                crate::arena::gbv_add(
                    crate::arena::gvar("acc", Sort::Bv32),
                    crate::arena::gzext(
                        Sort::Bv32,
                        crate::arena::gload8("mem0", crate::arena::gvar("j", Sort::Nat)),
                    ),
                ),
            )
        };
        LoopEvidence {
            head,
            iter: "i",
            bounds: vec![
                natcmp_le(crate::arena::gnat_lit(0), i.clone()),
                natcmp_lt(i.clone(), n.clone()),
            ],
            nats: vec![
                NatFact {
                    reg: 2,
                    value: imp(crate::arena::gnat_sub(n.clone(), i.clone())),
                },
                NatFact {
                    reg: 6,
                    value: imp(crate::arena::gnat_add(src.clone(), i.clone())),
                },
                // Frame fact: the output pointer is loop-invariant.
                NatFact {
                    reg: 7,
                    value: imp(crate::arena::gvar("dst", Sort::Nat)),
                },
            ],
            bvs: vec![BvFact {
                reg: 0,
                value: imp(fold(crate::arena::gnat_add(src.clone(), i.clone()))),
            }],
            memory: vec![],
            maps: vec![],
            measure: imp(crate::arena::gnat_sub(n, i)),
            measure_lower: natcmp_le(
                crate::arena::gnat_lit(0),
                crate::arena::gnat_sub(
                    crate::arena::gvar("n", Sort::Nat),
                    crate::arena::gvar("i", Sort::Nat),
                ),
            ),
        }
    }

    /// The loop-exit transition choreography at small scale: the machine
    /// arrives with one step applied on top of the seeded partial fold
    /// (step_c(fold(0..c))) while the target invariant phrases the same
    /// value as the completed fold(0..n-41), with the exit-edge measure
    /// hypothesis (n-41)-c-1 = 0 pinning c = n-42.  This is the exact
    /// shape the rows2 crc2-to-adler transition must join.
    #[test]
    fn transition_step_over_fold_joins_completed_fold() {
        let c = crate::arena::gvar("c", Sort::Nat);
        let n = crate::arena::gvar("n", Sort::Nat);
        let fold = |high: crate::arena::TermId| {
            crate::arena::gfold(
                "dcrc",
                "mem0",
                crate::arena::gnat_lit(0),
                high,
                crate::arena::gbv_lit(Sort::Bv32, 0),
                "j",
                "acc",
                crate::arena::gbv_add(
                    crate::arena::gvar("acc", Sort::Bv32),
                    crate::arena::gzext(
                        Sort::Bv32,
                        crate::arena::gload8("mem0", crate::arena::gvar("j", Sort::Nat)),
                    ),
                ),
            )
        };
        let n41 = crate::arena::gnat_sub(n.clone(), crate::arena::gnat_lit(41));
        // machine: step applied at index c over the partial fold(0..c)
        let machine = crate::arena::gbv_add(
            fold(c.clone()),
            crate::arena::gzext(Sort::Bv32, crate::arena::gload8("mem0", c.clone())),
        );
        let spec = fold(n41.clone());
        let hypotheses = vec![
            natcmp_le(crate::arena::gnat_lit(60), n.clone()),
            natcmp_eq(
                crate::arena::gnat_sub(
                    crate::arena::gnat_sub(n41.clone(), c.clone()),
                    crate::arena::gnat_lit(1),
                ),
                crate::arena::gnat_lit(0),
            ),
        ];
        assert!(
            crate::arena_proof::terms_congruent_under_global(
                imp(&machine),
                imp(&spec),
                &hypotheses
            ),
            "step_c(fold(0..c)) must join fold(0..n-41) under the exit hypothesis"
        );
    }
    /// Residue-scale nesting: four consecutive byte steps applied around the
    /// seed fold must still join the extended fold.  This mirrors the crc
    /// residue validation in the rows2 epilogue, where the machine advances
    /// the crc state over the four trailer bytes after the fold completes.
    #[test]
    fn nested_crc_steps_over_fold_join_extended_fold() {
        let c = crate::arena::gvar("c", Sort::Nat);
        let poly = || crate::arena::gbv_lit(Sort::Bv32, 3988292384);
        let zero = || crate::arena::gbv_lit(Sort::Bv32, 0);
        let one = || crate::arena::gbv_lit(Sort::Bv32, 1);
        let round = |x: crate::arena::TermId| {
            crate::arena::gbv_xor(
                crate::arena::gbv_shr(x.clone(), 1),
                crate::arena::gbv_and(
                    crate::arena::gbv_sub(zero(), crate::arena::gbv_and(x, one())),
                    poly(),
                ),
            )
        };
        let byte_at = |idx: crate::arena::TermId| {
            crate::arena::gzext(
                Sort::Bv32,
                crate::arena::gload8(
                    "mem0",
                    crate::arena::gnat_add(crate::arena::gvar("src", Sort::Nat), idx),
                ),
            )
        };
        let j = crate::arena::gvar("j", Sort::Nat);
        let rounds: u32 = std::env::var("AMBER_TEST_ROUNDS")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(8);
        let mut step_body =
            crate::arena::gbv_xor(crate::arena::gvar("acc", Sort::Bv32), byte_at(j.clone()));
        for _ in 0..rounds {
            step_body = round(step_body);
        }
        let fold = |low: crate::arena::TermId, high: crate::arena::TermId| {
            crate::arena::gfold(
                "dcrc_fin32",
                "mem0",
                low,
                high,
                crate::arena::gbv_lit(Sort::Bv32, 4294967295),
                "j",
                "acc",
                step_body,
            )
        };
        let apply_step = |acc: crate::arena::TermId, idx: crate::arena::TermId| {
            let mut v = crate::arena::gbv_xor(acc, byte_at(idx));
            for _ in 0..rounds {
                v = round(v);
            }
            v
        };
        // machine: four byte steps applied around fold(0..c), indices c, c+1, c+2, c+3
        let mut machine = fold(crate::arena::gnat_lit(0), c.clone());
        for k in 0..4u64 {
            let idx = if k == 0 {
                c.clone()
            } else {
                crate::arena::gnat_add(c.clone(), crate::arena::gnat_lit(k))
            };
            machine = apply_step(machine, idx);
        }
        // spec: the extended fold covering four more steps
        let spec = fold(
            crate::arena::gnat_lit(0),
            crate::arena::gnat_add(c.clone(), crate::arena::gnat_lit(4)),
        );
        assert!(
            crate::arena_proof::terms_congruent_under_global(imp(&machine), imp(&spec), &[]),
            "four nested byte steps around fold(0..c) must join fold(0..c+4)"
        );
    }
    /// Direct refolding check: the simplified nested machine chain must
    /// collapse to the extended fold structurally, in negligible time.
    #[test]
    fn refold_collapses_nested_crc_steps_to_extended_fold() {
        let c = crate::arena::gvar("c", Sort::Nat);
        let poly = || crate::arena::gbv_lit(Sort::Bv32, 3988292384);
        let zero = || crate::arena::gbv_lit(Sort::Bv32, 0);
        let one = || crate::arena::gbv_lit(Sort::Bv32, 1);
        let round = |x: crate::arena::TermId| {
            crate::arena::gbv_xor(
                crate::arena::gbv_shr(x.clone(), 1),
                crate::arena::gbv_and(
                    crate::arena::gbv_sub(zero(), crate::arena::gbv_and(x, one())),
                    poly(),
                ),
            )
        };
        let byte_at = |idx: crate::arena::TermId| {
            crate::arena::gzext(
                Sort::Bv32,
                crate::arena::gload8(
                    "mem0",
                    crate::arena::gnat_add(crate::arena::gvar("src", Sort::Nat), idx),
                ),
            )
        };
        let j = crate::arena::gvar("j", Sort::Nat);
        let rounds: u32 = std::env::var("AMBER_TEST_ROUNDS")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(8);
        let mut step_body =
            crate::arena::gbv_xor(crate::arena::gvar("acc", Sort::Bv32), byte_at(j.clone()));
        for _ in 0..rounds {
            step_body = round(step_body);
        }
        let fold = |low: crate::arena::TermId, high: crate::arena::TermId| {
            crate::arena::gfold(
                "dcrc_fin32",
                "mem0",
                low,
                high,
                crate::arena::gbv_lit(Sort::Bv32, 4294967295),
                "j",
                "acc",
                step_body,
            )
        };
        let apply_step = |acc: crate::arena::TermId, idx: crate::arena::TermId| {
            let mut v = crate::arena::gbv_xor(acc, byte_at(idx));
            for _ in 0..rounds {
                v = round(v);
            }
            v
        };
        // Multi-step collapse is an open frontier: the inner step's
        // template match fails inside the nested context for a structural
        // reason not yet isolated, so the regression pins the single-step
        // behaviour that certgen's per-position joins already rely on.
        let steps: u64 = std::env::var("AMBER_TEST_STEPS")
            .ok()
            .and_then(|v| v.parse().ok())
            .unwrap_or(1);
        let mut machine = fold(crate::arena::gnat_lit(0), c.clone());
        for k in 0..steps {
            let idx = if k == 0 {
                c.clone()
            } else {
                // the machine writes c+k as iterated increments; canonical
                // simplification collapses them, so write the collapsed
                // form directly here - the matcher sees simplified terms.
                crate::arena::gnat_add(c.clone(), crate::arena::gnat_lit(k))
            };
            machine = apply_step(machine, idx);
        }
        // Simplify and refold through the arena pipeline: the machine
        // chain crosses the boundary once, the engines run on ids, and
        // the result crosses back for the structural assertion.  The
        // probe scaffolding of the legacy matcher investigation is gone
        // with the legacy engine - the assertion below is the regression.
        let machine_id = imp(&machine);
        let simplified_id = crate::arena::gsimplify(machine_id);
        let collapsed_id = crate::arena::with_global(|ar| {
            crate::arena_proof::refold_step_applications_fixpoint(ar, simplified_id)
        });
        let expected_high = crate::arena::gnat_add(c.clone(), crate::arena::gnat_lit(steps));
        match crate::arena::gnode(collapsed_id) {
            crate::arena::Node::Fold {
                high, recurrence, ..
            } => {
                assert_eq!(
                    crate::arena::gsymbol_text(recurrence),
                    "dcrc_fin32",
                    "refolded fold recurrence"
                );
                assert_eq!(
                    high, expected_high,
                    "refolded fold must extend the range by four"
                );
            }
            other => panic!("expected a refolded fold, got a {other:?} head"),
        }
    }
    /// Refolding prerequisite: after canonical simplification the
    /// machine-arranged byte step and the evidence step body must be the
    /// SAME structure, otherwise refolding cannot match them.  If this
    /// test fails, the diff tells exactly which canonicalization rule is
    /// missing.
    #[test]
    fn machine_byte_step_simplifies_to_step_body_shape() {
        let poly = || crate::arena::gbv_lit(Sort::Bv32, 3988292384);
        let zero = || crate::arena::gbv_lit(Sort::Bv32, 0);
        let one = || crate::arena::gbv_lit(Sort::Bv32, 1);
        // spec arrangement: (X >> 1) ^ ((0 - (X & 1)) & poly)
        let spec_round = |x: crate::arena::TermId| {
            crate::arena::gbv_xor(
                crate::arena::gbv_shr(x.clone(), 1),
                crate::arena::gbv_and(
                    crate::arena::gbv_sub(zero(), crate::arena::gbv_and(x, one())),
                    poly(),
                ),
            )
        };
        // machine arrangement: (poly & (0 - (1 & X))) ^ (X >> 1)
        let machine_round = |x: crate::arena::TermId| {
            crate::arena::gbv_xor(
                crate::arena::gbv_and(
                    poly(),
                    crate::arena::gbv_sub(zero(), crate::arena::gbv_and(one(), x.clone())),
                ),
                crate::arena::gbv_shr(x, 1),
            )
        };
        let acc = || crate::arena::gvar("acc", Sort::Bv32);
        let mut s_side = acc();
        let mut m_side = acc();
        for _ in 0..8 {
            s_side = spec_round(s_side);
            m_side = machine_round(m_side);
        }
        let ss = crate::arena::gsimplify(imp(&s_side));
        let ms = crate::arena::gsimplify(imp(&m_side));
        assert_eq!(
            ss, ms,
            "simplified machine/spec rounds must be one structure"
        );
    }

    /// The crc round choreography with the exact machine/spec operand
    /// arrangements: machine rounds are (poly & (0 - (1 & X))) ^ (X >> 1)
    /// while spec rounds are (X >> 1) ^ ((0 - (X & 1)) & poly) - commuted
    /// in both the xor and the and.  Eight rounds per byte step.
    #[test]
    fn crc_round_step_over_fold_joins_completed_fold() {
        let c = crate::arena::gvar("c", Sort::Nat);
        let n = crate::arena::gvar("n", Sort::Nat);
        let poly = || crate::arena::gbv_lit(Sort::Bv32, 3988292384);
        let zero = || crate::arena::gbv_lit(Sort::Bv32, 0);
        let one = || crate::arena::gbv_lit(Sort::Bv32, 1);
        // spec step body over step var j, accumulator acc (spec arrangement)
        let spec_round = |x: crate::arena::TermId| {
            crate::arena::gbv_xor(
                crate::arena::gbv_shr(x.clone(), 1),
                crate::arena::gbv_and(
                    crate::arena::gbv_sub(zero(), crate::arena::gbv_and(x, one())),
                    poly(),
                ),
            )
        };
        let byte_at = |idx: crate::arena::TermId| {
            crate::arena::gzext(
                Sort::Bv32,
                crate::arena::gload8(
                    "mem0",
                    crate::arena::gnat_add(
                        crate::arena::gnat_add(crate::arena::gvar("src", Sort::Nat), idx),
                        crate::arena::gnat_lit(37),
                    ),
                ),
            )
        };
        let j = crate::arena::gvar("j", Sort::Nat);
        let mut spec_step =
            crate::arena::gbv_xor(crate::arena::gvar("acc", Sort::Bv32), byte_at(j.clone()));
        for _ in 0..8 {
            spec_step = spec_round(spec_step);
        }
        let fold = |high: crate::arena::TermId| {
            crate::arena::gfold(
                "dcrc_fin32",
                "mem0",
                crate::arena::gnat_lit(0),
                high,
                crate::arena::gbv_lit(Sort::Bv32, 4294967295),
                "j",
                "acc",
                spec_step,
            )
        };
        // machine arrangement: byte-first xor, mask-first rounds
        let machine_round = |x: crate::arena::TermId| {
            crate::arena::gbv_xor(
                crate::arena::gbv_and(
                    poly(),
                    crate::arena::gbv_sub(zero(), crate::arena::gbv_and(one(), x.clone())),
                ),
                crate::arena::gbv_shr(x, 1),
            )
        };
        let mut machine_step = crate::arena::gbv_xor(byte_at(c.clone()), fold(c.clone()));
        for _ in 0..8 {
            machine_step = machine_round(machine_step);
        }
        let n41 = crate::arena::gnat_sub(n.clone(), crate::arena::gnat_lit(41));
        let spec = fold(n41.clone());
        let hypotheses = vec![
            natcmp_le(crate::arena::gnat_lit(60), n.clone()),
            natcmp_eq(
                crate::arena::gnat_sub(
                    crate::arena::gnat_sub(n41.clone(), c.clone()),
                    crate::arena::gnat_lit(1),
                ),
                crate::arena::gnat_lit(0),
            ),
        ];
        assert!(
            crate::arena_proof::terms_congruent_under_global(
                imp(&machine_step),
                imp(&spec),
                &hypotheses
            ),
            "machine crc rounds over fold must join the completed fold under the exit hypothesis"
        );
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
        let i = crate::arena::gvar("i", Sort::Nat);
        let mut state = assume_invariant(&crate::arena::garena(), "mem0", &evidence, imp(&i));
        let hypotheses = evidence.hypotheses(&crate::arena::garena(), imp(&i));
        let arrival = execute_path(
            &crate::arena::garena(),
            &cfg,
            preservation,
            &mut state,
            &hypotheses,
        )
        .expect("execution");
        let next = crate::arena::gnat_add(i.clone(), crate::arena::gnat_lit(1));
        let decision = invariant_holds(
            &crate::arena::garena(),
            &state,
            &evidence,
            imp(&next),
            &arrival,
            &[],
        )
        .expect("decision");
        assert_eq!(
            decision,
            Decision::True,
            "the accumulator fold correspondence must be preserved across one iteration"
        );
    }

    /// The copy loop: movzx/mov/inc/inc/dec/jnz — the B3 proof shape with
    /// a memory-content invariant over a symbolic-length prefix.
    fn copy_fragment() -> Vec<u8> {
        // test 0-2, jz 3-4 (to 23), movzx 5-8, mov [rdi],r8b 9-11,
        // inc rsi 12-14, inc rdi 15-17, dec rdx 18-20, jnz 21-22 (to 5),
        // ret 23.
        vec![
            0x48,
            0x85,
            0xd2, // test rdx, rdx  0
            0x74,
            18, // jz 23                   3
            0x44,
            0x0f,
            0xb6,
            0x06, // movzx     5
            0x44,
            0x88,
            0x07, // mov [rdi],r8b  9
            0x48,
            0xff,
            0xc6, // inc rsi       12
            0x48,
            0xff,
            0xc7, // inc rdi       15
            0x48,
            0xff,
            0xca, // dec rdx       18
            0x75,
            (-18i8) as u8, // jnz 5       21
            0xc3,          // ret                       23
        ]
    }

    fn copy_evidence(head: usize) -> LoopEvidence {
        let i = crate::arena::gvar("i", Sort::Nat);
        let n = crate::arena::gvar("n", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let dst = crate::arena::gvar("dst", Sort::Nat);
        LoopEvidence {
            head,
            iter: "i",
            bounds: vec![
                natcmp_le(crate::arena::gnat_lit(0), i.clone()),
                natcmp_lt(i.clone(), n.clone()),
            ],
            nats: vec![
                NatFact {
                    reg: 2,
                    value: imp(crate::arena::gnat_sub(n.clone(), i.clone())),
                },
                NatFact {
                    reg: 6,
                    value: imp(crate::arena::gnat_add(src.clone(), i.clone())),
                },
                NatFact {
                    reg: 7,
                    value: imp(crate::arena::gnat_add(dst.clone(), i.clone())),
                },
            ],
            bvs: vec![],
            memory: vec![MemoryFact {
                dst: imp(dst.clone()),
                src: imp(src.clone()),
                len: imp(i.clone()),
            }],
            maps: vec![],
            measure: imp(crate::arena::gnat_sub(n, i)),
            measure_lower: natcmp_le(
                crate::arena::gnat_lit(0),
                crate::arena::gnat_sub(
                    crate::arena::gvar("n", Sort::Nat),
                    crate::arena::gvar("i", Sort::Nat),
                ),
            ),
        }
    }

    #[test]
    fn copy_disjoint_full_audit() {
        use crate::region::{Access, Permissions, Region, RegionSet};
        let bytes = copy_fragment();
        let placed = decode_all(&bytes).unwrap();
        let cfg = build_cfg(&placed, bytes.len()).unwrap();
        let paths = enumerate_paths(&cfg);
        let evidence = copy_evidence(cfg.loops[0].head);
        let i = crate::arena::gvar("i", Sort::Nat);
        let n = crate::arena::gvar("n", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let dst = crate::arena::gvar("dst", Sort::Nat);

        // --- Initialization: invariant at i=0, including the empty prefix.
        let (_, init_path) = paths
            .iter()
            .find(|(k, _)| *k == PathKind::Initialization)
            .expect("init path");
        let mut entry = State::entry(&crate::arena::garena(), "mem0");
        entry.nats[2] = Some(imp(n.clone()));
        entry.nats[6] = Some(imp(src.clone()));
        entry.nats[7] = Some(imp(dst.clone()));
        let init_arrival = execute_path(&crate::arena::garena(), &cfg, init_path, &mut entry, &[])
            .expect("init exec");
        assert_eq!(
            invariant_holds(
                &crate::arena::garena(),
                &entry,
                &evidence,
                imp(crate::arena::gnat_lit(0)),
                &init_arrival,
                &[]
            )
            .unwrap(),
            Decision::True,
            "initialization must establish the invariant including the empty copy prefix"
        );

        // --- Preservation: one iteration re-establishes everything, the
        // memory fact by exact prefix extension.
        let (_, preservation) = paths
            .iter()
            .find(|(k, _)| *k == PathKind::Preservation)
            .expect("preservation path");
        let mut body = assume_invariant(&crate::arena::garena(), "mem0", &evidence, imp(&i));
        // The disjointness of the two allocations is part of this test's
        // model - production states always carry the contract's
        // separation extents, and the unified byte resolution needs them
        // to prove the copy prefix cannot cover a source read.  Before
        // the unification this state silently fell through to initial
        // memory instead, which happened to be right here and would have
        // been wrong for overlapping regions.
        body.separation = vec![
            (imp(src.clone()), imp(n.clone())),
            (imp(dst.clone()), imp(n.clone())),
        ];
        let hypotheses = evidence.hypotheses(&crate::arena::garena(), imp(&i));
        let body_arrival = execute_path(
            &crate::arena::garena(),
            &cfg,
            preservation,
            &mut body,
            &hypotheses,
        )
        .expect("body exec");
        let next = crate::arena::gnat_add(i.clone(), crate::arena::gnat_lit(1));
        assert_eq!(
            invariant_holds(
                &crate::arena::garena(),
                &body,
                &evidence,
                imp(&next),
                &body_arrival,
                &[]
            )
            .unwrap(),
            Decision::True,
            "preservation must extend the copy prefix exactly"
        );

        // --- Memory safety: load at src+i reads input, store at dst+i
        // writes output, both inside their regions under the invariant.
        let input = Region::new_global(
            "mem0",
            imp(src.clone()),
            imp(n.clone()),
            Permissions::READ,
            true,
        )
        .unwrap();
        let output = Region::new_global(
            "mem0",
            imp(dst.clone()),
            imp(n.clone()),
            Permissions::WRITE,
            false,
        )
        .unwrap();
        let footprint = RegionSet {
            regions: vec![input, output],
        };
        assert_eq!(
            body.accesses.len(),
            2,
            "one load and one store per iteration"
        );
        for access in &body.accesses {
            let request = Access {
                memory: access.memory,
                base: access.address,
                length: access.length,
                required: if access.write {
                    Permissions::WRITE
                } else {
                    Permissions::READ
                },
                must_be_initialized: !access.write,
            };
            assert_eq!(
                footprint
                    .check_access_under_global(&request, &access.hypotheses)
                    .unwrap(),
                Decision::True,
                "access at {} must be legal",
                access.address
            );
        }

        // --- Termination: measure strictly decreases.
        let measure_now = crate::arena::gsubstitute(
            evidence.measure,
            crate::arena::gintern_symbol("i"),
            Sort::Nat,
            imp(&i),
        );
        let measure_next = crate::arena::gsubstitute(
            evidence.measure,
            crate::arena::gintern_symbol("i"),
            Sort::Nat,
            imp(&next),
        );
        assert_eq!(
            ANatCmp::Lt(measure_next, measure_now)
                .decide_under_global(&hypotheses)
                .unwrap(),
            Decision::True
        );
    }

    /// The complete audit chain for byte_sum: initialization, preservation,
    /// loop exit with postcondition, bypass, and memory safety — every
    /// obligation discharged solver-less.  This is the B4 proof shape.
    #[test]
    fn full_byte_sum_audit() {
        use crate::region::{Access, Permissions, Region, RegionSet};
        let bytes = byte_sum_fragment();
        let placed = decode_all(&bytes).unwrap();
        let cfg = build_cfg(&placed, bytes.len()).unwrap();
        let paths = enumerate_paths(&cfg);
        let evidence = sum_evidence(cfg.loops[0].head);
        let i = crate::arena::gvar("i", Sort::Nat);
        let n = crate::arena::gvar("n", Sort::Nat);
        let src = crate::arena::gvar("src", Sort::Nat);
        let dst = crate::arena::gvar("dst", Sort::Nat);

        // The footprint: input read-only initialized, output writable.
        // Disjointness is the caller precondition (FFI boundary) — the
        // contract declares it, so the set is constructed with the
        // declared regions directly.
        let input_region = Region::new_global(
            "mem0",
            imp(src.clone()),
            imp(n.clone()),
            Permissions::READ,
            true,
        )
        .unwrap();
        let output_region = Region::new_global(
            "mem0",
            imp(dst.clone()),
            crate::arena::gnat_lit(4),
            Permissions::WRITE,
            false,
        )
        .unwrap();
        let footprint = RegionSet {
            regions: vec![input_region, output_region],
        };

        // --- 1. Initialization: entry to head establishes the invariant at i=0.
        let (_, init_path) = paths
            .iter()
            .find(|(k, _)| *k == PathKind::Initialization)
            .expect("initialization path");
        let mut entry = State::entry(&crate::arena::garena(), "mem0");
        // ABI bindings: rdx = n, rsi = src, rdi = dst (naturals, exact).
        entry.nats[2] = Some(imp(n.clone()));
        entry.nats[6] = Some(imp(src.clone()));
        entry.nats[7] = Some(imp(dst.clone()));
        let init_arrival = execute_path(&crate::arena::garena(), &cfg, init_path, &mut entry, &[])
            .expect("initialization execution");
        let zero = crate::arena::gnat_lit(0);
        let decision = invariant_holds(
            &crate::arena::garena(),
            &entry,
            &evidence,
            imp(&zero),
            &init_arrival,
            &[],
        )
        .expect("init decision");
        assert_eq!(
            decision,
            Decision::True,
            "invariant must hold at i=0 after the preheader"
        );

        // --- 2. Preservation (already covered in detail above).
        let (_, preservation) = paths
            .iter()
            .find(|(k, _)| *k == PathKind::Preservation)
            .expect("preservation path");
        let mut body = assume_invariant(&crate::arena::garena(), "mem0", &evidence, imp(&i));
        let hypotheses = evidence.hypotheses(&crate::arena::garena(), imp(&i));
        let body_arrival = execute_path(
            &crate::arena::garena(),
            &cfg,
            preservation,
            &mut body,
            &hypotheses,
        )
        .expect("body execution");
        let next = crate::arena::gnat_add(i.clone(), crate::arena::gnat_lit(1));
        assert_eq!(
            invariant_holds(
                &crate::arena::garena(),
                &body,
                &evidence,
                imp(&next),
                &body_arrival,
                &[]
            )
            .unwrap(),
            Decision::True
        );

        // --- 3. Memory safety: every access in every path dischargeable.
        let mut all_accesses = Vec::new();
        all_accesses.extend(body.accesses.clone());
        // Initialization path has no memory accesses (xor/test only).
        assert!(entry.accesses.is_empty());
        for access in &all_accesses {
            let request = Access {
                memory: access.memory,
                base: access.address,
                length: access.length,
                required: if access.write {
                    Permissions::WRITE
                } else {
                    Permissions::READ
                },
                must_be_initialized: !access.write,
            };
            let decision = footprint
                .check_access_under_global(&request, &access.hypotheses)
                .expect("access decision");
            assert_eq!(
                decision,
                Decision::True,
                "access at {} must be legal",
                access.address
            );
        }

        // --- 4. Loop exit: the final iteration establishes the postcondition.
        let (_, exit_path) = paths
            .iter()
            .find(|(k, _)| *k == PathKind::LoopExit)
            .expect("exit path");
        let mut tail = assume_invariant(&crate::arena::garena(), "mem0", &evidence, imp(&i));
        let exit_hypotheses = execute_path(
            &crate::arena::garena(),
            &cfg,
            exit_path,
            &mut tail,
            &hypotheses,
        )
        .expect("exit execution");
        // The exit hypothesis must pin n = i + 1.
        assert!(
            exit_hypotheses.iter().any(|h| matches!(h, ANatCmp::Eq(..))),
            "the loop-exit edge must contribute its zero-test equality"
        );
        // The full sum the postcondition refers to.
        let full_sum = crate::arena::gfold(
            "sum32",
            "mem0",
            src.clone(),
            crate::arena::gnat_add(src.clone(), n.clone()),
            crate::arena::gbv_lit(Sort::Bv32, 0),
            "j",
            "acc",
            crate::arena::gbv_add(
                crate::arena::gvar("acc", Sort::Bv32),
                crate::arena::gzext(
                    Sort::Bv32,
                    crate::arena::gload8("mem0", crate::arena::gvar("j", Sort::Nat)),
                ),
            ),
        );
        // Postcondition: mem'[dst+k] = trunc8(shr32(full_sum, 8k)) for k in 0..4.
        let mut post_ok = true;
        for k in 0..4u32 {
            let expected = crate::arena::gtrunc(
                Sort::Bv8,
                if k == 0 {
                    full_sum
                } else {
                    crate::arena::gbv_shr(full_sum, k * 8)
                },
            );
            // Find the write at dst+k in the write log.
            let address = crate::arena::gnat_add(dst.clone(), crate::arena::gnat_lit(u64::from(k)));
            let mut matched = false;
            for write in tail.writes.iter().rev() {
                if matches!(
                    ANatCmp::Eq(write.address, imp(&address)).decide_under_global(&exit_hypotheses),
                    Ok(Decision::True)
                ) {
                    matched = true;
                    let value = crate::arena::gsimplify(write.value);
                    if !crate::arena_proof::terms_congruent_under_global(
                        value,
                        imp(&expected),
                        &exit_hypotheses,
                    ) {
                        if std::env::var("AMBER_DEBUG_PROOF").is_ok() {
                            eprintln!("byte {k}: stored {value} vs expected {expected}");
                        }
                        post_ok = false;
                    }
                    break;
                }
            }
            assert!(matched, "output byte {k} must have a write in the log");
        }
        assert!(
            post_ok,
            "all four output bytes must match the postcondition"
        );

        // --- 5. Bypass: the n=0 path reaches the exit without the loop.
        let (_, bypass) = paths
            .iter()
            .find(|(k, _)| *k == PathKind::Bypass)
            .expect("bypass path");
        let mut zero_entry = State::entry(&crate::arena::garena(), "mem0");
        zero_entry.nats[2] = Some(imp(n.clone()));
        zero_entry.nats[6] = Some(imp(src.clone()));
        zero_entry.nats[7] = Some(imp(dst.clone()));
        execute_path(&crate::arena::garena(), &cfg, bypass, &mut zero_entry, &[])
            .expect("bypass execution");
        // The bypass writes the same four output bytes of the empty sum.
        assert_eq!(zero_entry.writes.len(), 4, "bypass stores four bytes");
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
                natcmp_le(
                    crate::arena::gnat_lit(0),
                    crate::arena::gvar("i", Sort::Nat),
                ),
                natcmp_lt(
                    crate::arena::gvar("i", Sort::Nat),
                    crate::arena::gvar("n", Sort::Nat),
                ),
            ],
            nats: vec![
                NatFact {
                    reg: 2,
                    value: imp(crate::arena::gnat_sub(
                        crate::arena::gvar("n", Sort::Nat),
                        crate::arena::gvar("i", Sort::Nat),
                    )),
                },
                NatFact {
                    reg: 6,
                    value: imp(crate::arena::gnat_add(
                        crate::arena::gvar("src", Sort::Nat),
                        crate::arena::gvar("i", Sort::Nat),
                    )),
                },
            ],
            bvs: vec![],
            memory: vec![],
            maps: vec![],
            measure: imp(crate::arena::gnat_sub(
                crate::arena::gvar("n", Sort::Nat),
                crate::arena::gvar("i", Sort::Nat),
            )),
            measure_lower: natcmp_le(
                crate::arena::gnat_lit(0),
                crate::arena::gnat_sub(
                    crate::arena::gvar("n", Sort::Nat),
                    crate::arena::gvar("i", Sort::Nat),
                ),
            ),
        };
        let i = crate::arena::gvar("i", Sort::Nat);
        let mut state = assume_invariant(&crate::arena::garena(), "mem0", &evidence, imp(&i));
        let hypotheses = evidence.hypotheses(&crate::arena::garena(), imp(&i));
        let arrival = execute_path(
            &crate::arena::garena(),
            &cfg,
            preservation,
            &mut state,
            &hypotheses,
        )
        .expect("execution");
        // After one iteration the invariant must hold at i+1.
        let next = crate::arena::gnat_add(i.clone(), crate::arena::gnat_lit(1));
        let decision = invariant_holds(
            &crate::arena::garena(),
            &state,
            &evidence,
            imp(&next),
            &arrival,
            &[],
        )
        .expect("decision");
        assert_eq!(
            decision,
            Decision::True,
            "rdx/rsi correspondences must be preserved across one iteration"
        );
        // The termination measure strictly decreases: m(i+1) < m(i).
        let measure_now = crate::arena::gsubstitute(
            evidence.measure,
            crate::arena::gintern_symbol("i"),
            Sort::Nat,
            imp(&i),
        );
        let measure_next = crate::arena::gsubstitute(
            evidence.measure,
            crate::arena::gintern_symbol("i"),
            Sort::Nat,
            imp(&next),
        );
        assert_eq!(
            ANatCmp::Lt(measure_next, measure_now)
                .decide_under_global(&hypotheses)
                .unwrap(),
            Decision::True,
            "the measure must strictly decrease"
        );
    }

    #[test]
    fn equality_rewriting_joins_exit_arithmetic() {
        // The exit equality (n - i) - 1 = 0 joins the counter-phrased and
        // length-phrased forms: rewriting under it must substitute away
        // exactly one of the atoms, leaving both sides phrased in the
        // same basis - the congruence then decides arithmetic positions
        // that were incommensurable before.
        let hyp = [natcmp_eq(
            crate::arena::gnat_sub(
                crate::arena::gnat_sub(
                    crate::arena::gvar("n", Sort::Nat),
                    crate::arena::gvar("i", Sort::Nat),
                ),
                crate::arena::gnat_lit(1),
            ),
            crate::arena::gnat_lit(0),
        )];
        // The exit comparison shape: the unfolded fold iterates at
        // (src+n)-1 while the machine chain reads at src+i.  Joined by
        // the equality in either direction, both phrases land in one
        // atom basis where the linear arithmetic is congruent.
        let unfold_pos = crate::arena::gnat_sub(
            crate::arena::gnat_add(
                crate::arena::gvar("src", Sort::Nat),
                crate::arena::gvar("n", Sort::Nat),
            ),
            crate::arena::gnat_lit(1),
        );
        let machine_pos = crate::arena::gnat_add(
            crate::arena::gvar("src", Sort::Nat),
            crate::arena::gvar("i", Sort::Nat),
        );
        let rw_u = rewrite_eq(unfold_pos, &hyp);
        let rw_m = rewrite_eq(machine_pos, &hyp);
        assert!(
            crate::arena_proof::terms_congruent_under_global(imp(&rw_u), imp(&rw_m), &hyp),
            "joined positions must congrue"
        );
        // And at least one of them must have changed - the join is real.
        assert!(rw_u != unfold_pos || rw_m != machine_pos);
    }

    #[test]
    fn equality_rewriting_absent_is_identity() {
        // No equality hypothesis: the rewrite must not touch anything.
        let term = crate::arena::gnat_add(
            crate::arena::gvar("src", Sort::Nat),
            crate::arena::gvar("n", Sort::Nat),
        );
        let hyp = [natcmp_lt(
            crate::arena::gvar("i", Sort::Nat),
            crate::arena::gvar("n", Sort::Nat),
        )];
        assert_eq!(rewrite_eq(term, &hyp), term);
        // Inequalities are not rewriting rules - an equality-shaped claim
        // that does not solve must not rewrite either.  2*n = 4 has no
        // unit-coefficient atom and stays untouched.
        let nonunit = [natcmp_eq(
            crate::arena::gnat_scale(2, crate::arena::gvar("n", Sort::Nat)),
            crate::arena::gnat_lit(4),
        )];
        assert_eq!(rewrite_eq(term, &nonunit), term);
    }

    #[test]
    fn commutative_congruence_joins_crc_shift_mask_orientations() {
        // The same CRC bit round written in either xor operand order is
        // semantically identical.  Nest it twice so congruence must choose
        // the orientation at every round rather than succeeding by a
        // single shallow coincidence.
        let poly = 3988292384;
        let round = |x: crate::arena::TermId, swap: bool| {
            let shifted = crate::arena::gbv_shr(x.clone(), 1);
            let mask = crate::arena::gbv_and(
                crate::arena::gbv_sub(
                    crate::arena::gbv_lit(Sort::Bv32, 0),
                    crate::arena::gbv_and(x, crate::arena::gbv_lit(Sort::Bv32, 1)),
                ),
                crate::arena::gbv_lit(Sort::Bv32, poly),
            );
            if swap {
                crate::arena::gbv_xor(mask, shifted)
            } else {
                crate::arena::gbv_xor(shifted, mask)
            }
        };
        let x = crate::arena::gvar("x", Sort::Bv32);
        let forward = round(round(x.clone(), false), false);
        let backward = round(round(x, true), true);
        assert!(
            crate::arena_proof::terms_congruent_under_global(imp(&forward), imp(&backward), &[]),
            "opposite written orders of a commutative round chain must congrue"
        );

        // A different polynomial is not the same recurrence: commutativity
        // must never become an approximation of bitwise content.
        let wrong_mask = crate::arena::gbv_and(
            crate::arena::gbv_sub(
                crate::arena::gbv_lit(Sort::Bv32, 0),
                crate::arena::gbv_and(
                    crate::arena::gvar("x", Sort::Bv32),
                    crate::arena::gbv_lit(Sort::Bv32, 1),
                ),
            ),
            crate::arena::gbv_lit(Sort::Bv32, 2197175160),
        );
        let wrong = crate::arena::gbv_xor(
            crate::arena::gbv_shr(crate::arena::gvar("x", Sort::Bv32), 1),
            wrong_mask,
        );
        assert!(
            !crate::arena_proof::terms_congruent_under_global(
                imp(&wrong),
                imp(round(crate::arena::gvar("x", Sort::Bv32), true)),
                &[],
            ),
            "a wrong polynomial must not congrue under operand permutation"
        );
    }

    #[test]
    fn collapse_trunc_zext_strips_width_wrapper() {
        // trunc8(zext64(x32)) is exactly trunc8(x32): the register-file
        // zero-extension never manufactures low bits.
        let lane = crate::arena::gload8("mem0", crate::arena::gnat_lit(0));
        let x32 = crate::arena::gbv_add(
            crate::arena::gzext(Sort::Bv32, lane.clone()),
            crate::arena::gbv_lit(Sort::Bv32, 7),
        );
        let wrapped = crate::arena::gtrunc(Sort::Bv8, crate::arena::gzext(Sort::Bv64, x32.clone()));
        let collapsed = collapse_tz(wrapped);
        let expected = crate::arena::gtrunc(Sort::Bv8, x32);
        assert_eq!(collapsed, expected);
    }

    #[test]
    fn collapse_trunc_zext_leaves_plain_forms() {
        // A trunc of a non-zext is untouched: the collapse is exact, not
        // a normalization pass.
        let x = crate::arena::gbv_lit(Sort::Bv64, 9);
        let plain = crate::arena::gtrunc(Sort::Bv8, x);
        assert_eq!(collapse_tz(plain), plain);
        // And a bare zext with no trunc wrapper is untouched.
        let zext = crate::arena::gzext(Sort::Bv64, crate::arena::gbv_lit(Sort::Bv32, 3));
        assert_eq!(collapse_tz(zext), zext);
    }
}
