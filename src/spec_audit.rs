//! Translation from a surface `spec` contract to the inductive audit
//! contract: ABI bindings, memory regions, per-byte postconditions and
//! copy-shape memory facts.  This is the mechanized half of the one-contract
//! discipline — the same declaration the bounded evidence checker lowers to
//! canonical `Bv` DAGs also drives the stage-3 audit, so users never
//! double-manage a spec and a hand-written contract JSON.
//!
//! The derivation rules follow docs/generalization-design.md exactly:
//!
//! - `output-input-len` fixes SysV bindings `rdi=dst, rsi=src, rdx=n`.
//! - The input region is read-only initialized over exactly the consumed
//!   extent (`n`, or `n*k` for a scaled copy, plus declared slack); the
//!   output region is write-only uninitialized and fixed-position write
//!   prefixes must be covered exactly.  Scratch is read-write uninitialized
//!   memory rooted at `src+n`.
//! - A memory-indexing spec fold iterates an address variable over
//!   `[src+low, src+high)`, so its whole-position `input(i)` read becomes
//!   exactly `Load8(mem0, j)`.  Logical folds are unshifted; mixed
//!   positional/arithmetic uses are rejected, and binder resolution is
//!   lexical and capture-aware.
//! - Copies are copies because the spec says so: `output[0..len] = input`
//!   derives memory-prefix facts, while per-byte equations - even a
//!   contiguous copy-shaped enumeration - stay per-byte obligations.
//!   Silent promotion would equate fixed positions with a symbolic-length
//!   claim the spec never made.
//! - Every unsupported form is a precise error; the hand-written custom
//!   evidence input remains the escape hatch.

use crate::logic::Sort;
use crate::proof::MemoryFact;
use crate::region::{Permissions, Region};
use crate::spec::{Abi, Expr, Index, OutputRule, Spec};
use std::collections::HashMap;

/// The audit-contract pieces derivable from a spec: everything except the
/// loop evidence, which stays user-written in this slice.
pub struct DerivedContract {
    pub length_domain: Option<crate::stage3::LengthDomain>,
    pub bindings: Vec<(u8, crate::arena::TermId)>,
    pub regions: Vec<Region>,
    pub postcondition: Option<Vec<(u64, crate::arena::TermId)>>,
    pub output_base: crate::arena::TermId,
    pub memory_postcondition: Vec<MemoryFact>,
    pub map_postcondition: Vec<crate::proof::MapFact>,
    pub register_postcondition: Vec<(u8, crate::arena::TermId)>,
}

use crate::arena::TermId;

fn n(arena: &crate::arena::Arena) -> TermId {
    arena.var("n", Sort::Nat)
}

fn src(arena: &crate::arena::Arena) -> TermId {
    arena.var("src", Sort::Nat)
}

fn dst(arena: &crate::arena::Arena) -> TermId {
    arena.var("dst", Sort::Nat)
}

fn prev(arena: &crate::arena::Arena) -> TermId {
    arena.var("prev", Sort::Nat)
}

/// Natural addition that drops zero literals: the canonical contract shape
/// writes `src` rather than `src + 0` for a fold whose lower bound is zero.
/// len scaled by the copy factor, as repeated addition - the additive
/// fragment the audit speaks, exactly like the row width in the nested
/// evidence.  k is always positive here (the extraction rejects zero and
/// negative widths), so the term is never empty.
fn scaled_len(arena: &crate::arena::Arena, k: u64) -> TermId {
    let mut term = n(arena);
    for _ in 1..k {
        term = nat_add(arena, term, n(arena));
    }
    term
}

fn nat_add(arena: &crate::arena::Arena, left: TermId, right: TermId) -> TermId {
    use crate::arena::Node;
    match (arena.node(left), arena.node(right)) {
        (Node::NatLit(0), _) => right,
        (_, Node::NatLit(0)) => left,
        // Left-nested canonical form: machine address arithmetic is
        // inherently left-nested (the cursor advance (src+4i)+4), so the
        // translation reassociates x+(a+b) into (x+a)+b - linear-equal
        // either way, and the shared shape keeps structural congruence
        // exact where the proof engine compares fold interiors.
        (_, Node::NatAdd(a, b)) => arena.nat_add(nat_add(arena, left, a), b),
        _ => arena.nat_add(left, right),
    }
}

/// Region construction: the derivation machinery is arena-native, and the
/// region surface consumes the same ids directly.
fn gregion(
    arena: &crate::arena::Arena,
    memory: &'static str,
    base: TermId,
    length: TermId,
    permissions: crate::region::Permissions,
    initialized: bool,
) -> Result<crate::region::Region, String> {
    crate::region::Region::new(arena, memory, base, length, permissions, initialized)
}

/// One lexical binder in the surface-specification scope.  Logical fold
/// variables keep their surface names as unshifted naturals; memory-position
/// fold variables denote the shifted address src+i and therefore carry a
/// distinct arena symbol.  A vector plus innermost-last lookup is the point:
/// same-named nested folds are legal surface shadowing, so resolution must
/// be lexical rather than a flat set of names.
#[derive(Clone)]
enum ScopeBinding {
    Logical(String),
    Memory { surface: String, step: &'static str },
}

enum LoopResolution {
    Logical,
    Memory(&'static str),
}

fn resolve_loop(scope: &[ScopeBinding], name: &str) -> Option<LoopResolution> {
    scope.iter().rev().find_map(|binding| match binding {
        ScopeBinding::Logical(surface) if surface == name => Some(LoopResolution::Logical),
        ScopeBinding::Memory { surface, step } if surface == name => {
            Some(LoopResolution::Memory(step))
        }
        _ => None,
    })
}

/// Translate an affine index expression to a natural term.  Loop variables
/// are meaningful only inside the fold scope that binds them.  Division and
/// negative scales are outside the fragment.
///
/// Memory-indexing variables resolve to their shifted address symbol; logical
/// fold variables (the rows of a rowsum, say) carry their spec names as
/// unshifted natural variables - they iterate logical units, never byte
/// addresses, so no src shift applies to them.
fn index_term(
    arena: &crate::arena::Arena,
    index: &Index,
    scope: &[ScopeBinding],
) -> Result<TermId, String> {
    Ok(match index {
        Index::Const(value) => {
            if *value < 0 {
                return Err(format!(
                    "negative index {value} is outside the audit fragment"
                ));
            }
            arena.nat_lit(*value as u64)
        }
        Index::Len => n(arena),
        Index::Loop(name) => match resolve_loop(scope, name) {
            Some(LoopResolution::Memory(step)) => arena.var(step, Sort::Nat),
            Some(LoopResolution::Logical) => arena.var(name, Sort::Nat),
            None => {
                return Err(format!(
                    "loop variable {name} outside its fold step is outside the audit fragment"
                ));
            }
        },
        Index::Add(left, right) => nat_add(
            arena,
            index_term(arena, left, scope)?,
            index_term(arena, right, scope)?,
        ),
        Index::Sub(left, right) => arena.nat_sub(
            index_term(arena, left, scope)?,
            index_term(arena, right, scope)?,
        ),
        Index::Mul(base, scale) => {
            if *scale <= 0 {
                return Err(format!(
                    "index scale {scale} is outside the affine audit fragment"
                ));
            }
            let inner = index_term(arena, base, scope)?;
            if *scale == 1 {
                inner
            } else {
                arena.nat_scale(*scale as u64, inner)
            }
        }
        Index::Div(base, scale) => {
            if *scale <= 0 {
                return Err(format!(
                    "index divisor {scale} is outside the positive-constant audit fragment"
                ));
            }
            let inner = index_term(arena, base, scope)?;
            // Floor division by a positive constant: rowsum's row count is
            // len/4.  The quotient stays an opaque linear atom in
            // normalization - sound, and exact for the multiples-of-scale
            // lengths strided shapes declare.
            arena.nat_div(*scale as u64, inner)
        }
    })
}

/// The address of input byte `index`: an exact memory-position occurrence
/// already denotes the absolute address; every other shape is `src` plus the
/// affine index.  Resolution is lexical, so a same-named nested logical fold
/// shadowing the memory variable cannot accidentally read at the shifted
/// outer address.
fn input_address(
    arena: &crate::arena::Arena,
    index: &Index,
    scope: &[ScopeBinding],
) -> Result<TermId, String> {
    if let Index::Loop(name) = index {
        if let Some(LoopResolution::Memory(step)) = resolve_loop(scope, name) {
            return Ok(arena.var(step, Sort::Nat));
        }
    }
    Ok(nat_add(arena, src(arena), index_term(arena, index, scope)?))
}

/// Width of a fold accumulator in bits, inferred from its initial
/// expression: the recurrence key is the definition name plus this width.
fn init_width(init: &Expr) -> Result<u32, String> {
    Ok(match init {
        Expr::Const8(_) => 8,
        Expr::Const32(_)
        | Expr::Add32(..)
        | Expr::Sub32(..)
        | Expr::Xor32(..)
        | Expr::And32(..)
        | Expr::Shr32(..)
        | Expr::Shr32One(_)
        | Expr::Shl32(..)
        | Expr::Len32
        | Expr::Zext32(_)
        | Expr::Select32(..)
        | Expr::Absdiff32(..) => 32,
        other => {
            return Err(format!(
                "cannot determine the accumulator width of fold init {other:?}"
            ));
        }
    })
}

fn require_bv_sort(
    arena: &crate::arena::Arena,
    term: TermId,
    sort: Sort,
    what: &str,
) -> Result<TermId, String> {
    if arena.sort(term) != sort {
        return Err(format!(
            "{what} has width {:?}, expected {:?}",
            arena.sort(term),
            sort
        ));
    }
    Ok(term)
}

fn require_bv32(arena: &crate::arena::Arena, term: TermId, what: &str) -> Result<TermId, String> {
    require_bv_sort(arena, term, Sort::Bv32, what)
}

/// Translate a spec expression to an audit term.  `scope` is the lexical
/// fold/map binder stack at this expression; innermost bindings win, so
/// memory-position and logical uses of the same surface spelling resolve
/// exactly as the surface language's shadowing specifies.
fn expr_term(
    arena: &crate::arena::Arena,
    expr: &Expr,
    spec: &Spec,
    scope: &[ScopeBinding],
    depth: usize,
    memo: &mut HashMap<String, TermId>,
) -> Result<TermId, String> {
    if depth > 128 {
        return Err("definition expansion exceeds the depth bound".into());
    }
    let mut recur = |inner: &Expr| expr_term(arena, inner, spec, scope, depth, memo);
    Ok(match expr {
        Expr::Const32(value) => arena.bv_lit(Sort::Bv32, *value as u64),
        Expr::Const8(value) => arena.bv_lit(Sort::Bv8, *value as u64),
        Expr::Len32 => arena.nat_to_bv(Sort::Bv32, n(arena)),
        Expr::Input(index) => arena.load8("mem0", input_address(arena, index, scope)?),
        Expr::Zext32(inner) => arena.zext(
            Sort::Bv32,
            require_bv_sort(arena, recur(inner)?, Sort::Bv8, "zext32 operand")?,
        ),
        Expr::Trunc8(inner) => arena.trunc(
            Sort::Bv8,
            require_bv32(arena, recur(inner)?, "trunc8 operand")?,
        ),
        Expr::Shr32(inner, count) => {
            arena.bv_shr(require_bv32(arena, recur(inner)?, "shr32 operand")?, *count)
        }
        Expr::Add32(left, right) => arena.bv_add(
            require_bv32(arena, recur(left)?, "add32 left operand")?,
            require_bv32(arena, recur(right)?, "add32 right operand")?,
        ),
        Expr::Sub32(left, right) => arena.bv_sub(
            require_bv32(arena, recur(left)?, "sub32 left operand")?,
            require_bv32(arena, recur(right)?, "sub32 right operand")?,
        ),
        Expr::Xor32(left, right) => arena.bv_xor(
            require_bv32(arena, recur(left)?, "xor32 left operand")?,
            require_bv32(arena, recur(right)?, "xor32 right operand")?,
        ),
        Expr::And32(inner, mask) => arena.bv_and(
            require_bv32(arena, recur(inner)?, "and32 operand")?,
            arena.bv_lit(Sort::Bv32, *mask as u64),
        ),
        Expr::Acc => arena.var("acc", Sort::Bv32),
        Expr::Ref(name) => {
            let body = spec
                .definition(name)
                .ok_or_else(|| format!("unknown definition reference {name}"))?;
            // Definition references at top level are context-independent:
            // translating the same reference again must produce the same
            // term, so share it rather than duplicating the whole DAG.
            // Inside fold/map binders the translation depends on the binder
            // context (`input(i)` and loop-variable arithmetic change
            // meaning), so those expansions deliberately bypass the cache.
            let cacheable = scope.is_empty();
            if cacheable {
                if let Some(shared) = memo.get(name) {
                    return Ok(shared.clone());
                }
            }
            // A reference to a fold carries the recurrence key derived from
            // the definition name and accumulator width; other references
            // expand transparently.
            let expanded = if let Expr::Fold { .. } = body {
                fold_term(
                    arena,
                    body,
                    spec,
                    Some(name.as_str()),
                    scope,
                    depth + 1,
                    memo,
                )?
            } else {
                expr_term(arena, body, spec, scope, depth + 1, memo)?
            };
            if cacheable {
                memo.insert(name.clone(), expanded.clone());
            }
            expanded
        }
        Expr::Fold { .. } => {
            // An anonymous fold has no definition name to key the recurrence
            // on; structural equality needs the stable key, so require the
            // definition-reference shape.
            return Err(
                "folds must be named through a `def` reference to carry their recurrence key"
                    .into(),
            );
        }
        Expr::Iter32 => {
            return Err(
                "bare iteration-variable values are outside the audit translation fragment".into(),
            );
        }
        Expr::Previous(index) => {
            // previous(k) reads the prior-row region at byte position k:
            // Load8(mem0, prev + k).  There is no shifted previous-address
            // fold variable - the single `j` is the INPUT address src+i -
            // so a memory-indexing fold variable at this position is a
            // precise rejection.  Ranged-map position variables ARE in
            // scope here: they are plain byte positions, and the map fact
            // carries exactly this read shape.
            if let Index::Loop(name) = index {
                if matches!(resolve_loop(scope, name), Some(LoopResolution::Memory(_))) {
                    return Err(
                        "previous-region reads at memory-indexing fold positions have no                          shifted address variable - use the ranged-map shape".into(),
                    );
                }
            }
            let address = index_term(arena, index, scope)?;
            arena.load8("mem0", nat_add(arena, prev(arena), address))
        }
        Expr::InitialOutput(_) => {
            return Err("initial-output reads are outside the first translation slice".into());
        }
        Expr::State(_) => return Err("state fields are outside the first translation slice".into()),
        Expr::Shr32One(inner) => {
            // The one-bit shift is exactly the constant shift at count 1:
            // same logical-right-shift semantics, same Term form.
            arena.bv_shr(require_bv32(arena, recur(inner)?, "shr32one operand")?, 1)
        }
        Expr::Shl32(..) => return Err("left shifts are outside the first translation slice".into()),
        Expr::Absdiff32(..) => {
            return Err("absolute differences are outside the first translation slice".into());
        }
        Expr::Ult32(left, right) => arena.bv_ult(
            require_bv32(arena, recur(left)?, "ult32 left operand")?,
            require_bv32(arena, recur(right)?, "ult32 right operand")?,
        ),
        Expr::Ule32(left, right) => arena.bv_ule(
            require_bv32(arena, recur(left)?, "ule32 left operand")?,
            require_bv32(arena, recur(right)?, "ule32 right operand")?,
        ),
        Expr::Select32(condition, then, otherwise) => arena.bv_select(
            require_bv32(arena, recur(condition)?, "select32 condition")?,
            require_bv32(arena, recur(then)?, "select32 then branch")?,
            require_bv32(arena, recur(otherwise)?, "select32 otherwise branch")?,
        ),
        Expr::Signbit32(_) | Expr::Nonzero32(_) => {
            return Err(
                "sign/nonzero boolean materialization is outside the first translation slice"
                    .into(),
            );
        }
        Expr::Repeat32(count, init, body) => {
            // Fixed-count iteration on a pure value unrolls at translation
            // time: the count is a concrete constant bounded at parse time
            // (1..=64), so the rounds expand into nested applications of
            // the body with the accumulator substituted by the previous
            // round's term - exactly the evaluation semantics, at term
            // level.  Inside the body `acc` is the repeat accumulator -
            // shadowing any outer fold accumulator, matching eval - so the
            // init expression translates with the surrounding accumulator
            // still symbolic while the body's acc references all bind to
            // the round value.  A body containing a nested fold would make
            // the substitution capture the fold's own accumulator; that
            // shape is outside the slice and rejected.
            fn contains_fold(expr: &Expr) -> bool {
                match expr {
                    Expr::Fold { .. } => true,
                    Expr::Const8(_)
                    | Expr::Const32(_)
                    | Expr::Len32
                    | Expr::Iter32
                    | Expr::Acc
                    | Expr::Input(_)
                    | Expr::Previous(_)
                    | Expr::InitialOutput(_)
                    | Expr::State(_) => false,
                    Expr::Ref(_) => false,
                    Expr::Zext32(inner)
                    | Expr::Trunc8(inner)
                    | Expr::Shr32(inner, _)
                    | Expr::Shr32One(inner)
                    | Expr::And32(inner, _)
                    | Expr::Shl32(inner, _)
                    | Expr::Signbit32(inner)
                    | Expr::Nonzero32(inner) => contains_fold(inner),
                    Expr::Add32(a, b)
                    | Expr::Sub32(a, b)
                    | Expr::Xor32(a, b)
                    | Expr::Absdiff32(a, b)
                    | Expr::Ult32(a, b)
                    | Expr::Ule32(a, b) => contains_fold(a) || contains_fold(b),
                    Expr::Select32(a, b, c) => {
                        contains_fold(a) || contains_fold(b) || contains_fold(c)
                    }
                    Expr::Repeat32(_, a, b) => contains_fold(a) || contains_fold(b),
                }
            }
            if contains_fold(body) {
                return Err(
                    "repeat bodies containing folds are outside the translation slice".into(),
                );
            }
            let mut value = recur(init)?;
            for _ in 0..*count {
                let round = expr_term(arena, body, spec, scope, depth + 1, memo)?;
                value = arena.substitute(round, arena.intern_symbol("acc"), Sort::Bv32, value);
            }
            value
        }
    })
}

fn index_mentions_loop(index: &Index, variable: &str) -> bool {
    match index {
        Index::Loop(name) => name == variable,
        Index::Const(_) | Index::Len => false,
        Index::Add(left, right) | Index::Sub(left, right) => {
            index_mentions_loop(left, variable) || index_mentions_loop(right, variable)
        }
        Index::Mul(inner, _) | Index::Div(inner, _) => index_mentions_loop(inner, variable),
    }
}

fn exact_loop_index(index: &Index, variable: &str) -> bool {
    matches!(index, Index::Loop(name) if name == variable)
}

/// Whether a memory-position fold variable occurs anywhere except as the
/// whole index of an input read.  The audit translation represents such a
/// variable as the shifted address j = src+i.  That representation is exact
/// for input(i), but composite uses need the unshifted logical i; writing
/// input(i+1) as though j were i would displace the read by src.  Nested
/// same-named folds shadow the target exactly like the surface binder does.
fn mixed_memory_position_use(
    expr: &Expr,
    spec: &Spec,
    variable: &str,
    active: bool,
    depth: usize,
) -> Result<bool, String> {
    if depth > 128 {
        return Err("definition expansion exceeds the mixed-use scan depth bound".into());
    }
    let scan_index = |index: &Index, input_position: bool| {
        active
            && index_mentions_loop(index, variable)
            && !(input_position && exact_loop_index(index, variable))
    };
    Ok(match expr {
        Expr::Input(index) => scan_index(index, true),
        Expr::Previous(index) | Expr::InitialOutput(index) => scan_index(index, false),
        Expr::Ref(name) => {
            let body = spec
                .definition(name)
                .ok_or_else(|| format!("unknown definition reference {name}"))?;
            mixed_memory_position_use(body, spec, variable, active, depth + 1)?
        }
        Expr::Fold {
            variable: inner_variable,
            low,
            high,
            init,
            step,
        } => {
            // Fold bounds evaluate in the enclosing scope.  Even an exact
            // occurrence there is not the positional memory read the
            // shifted representation exists for, so keep it outside the
            // fragment rather than guessing whether bytes or logical units
            // were intended.
            (active && index_mentions_loop(low, variable))
                || (active && index_mentions_loop(high, variable))
                || mixed_memory_position_use(init, spec, variable, active, depth + 1)?
                || mixed_memory_position_use(
                    step,
                    spec,
                    variable,
                    active && inner_variable != variable,
                    depth + 1,
                )?
        }
        Expr::Zext32(inner)
        | Expr::Trunc8(inner)
        | Expr::Shr32(inner, _)
        | Expr::Shr32One(inner)
        | Expr::Shl32(inner, _)
        | Expr::And32(inner, _)
        | Expr::Signbit32(inner)
        | Expr::Nonzero32(inner) => {
            mixed_memory_position_use(inner, spec, variable, active, depth + 1)?
        }
        Expr::Add32(left, right)
        | Expr::Sub32(left, right)
        | Expr::Absdiff32(left, right)
        | Expr::Xor32(left, right)
        | Expr::Ult32(left, right)
        | Expr::Ule32(left, right) => {
            mixed_memory_position_use(left, spec, variable, active, depth + 1)?
                || mixed_memory_position_use(right, spec, variable, active, depth + 1)?
        }
        Expr::Select32(condition, then, otherwise) => {
            mixed_memory_position_use(condition, spec, variable, active, depth + 1)?
                || mixed_memory_position_use(then, spec, variable, active, depth + 1)?
                || mixed_memory_position_use(otherwise, spec, variable, active, depth + 1)?
        }
        Expr::Repeat32(_, init, body) => {
            mixed_memory_position_use(init, spec, variable, active, depth + 1)?
                || mixed_memory_position_use(body, spec, variable, active, depth + 1)?
        }
        Expr::Const32(_)
        | Expr::Const8(_)
        | Expr::Len32
        | Expr::State(_)
        | Expr::Acc
        | Expr::Iter32 => false,
    })
}

/// Does any input read use `variable` as its whole position?  The scan is
/// scoped: a same-named nested fold shadows the target just like the surface
/// binder does.  Only unshadowed whole-position uses make a fold
/// memory-indexing; composite arithmetic alone stays in the logical domain.
fn step_reads_memory_at_scoped(
    expr: &Expr,
    spec: &Spec,
    variable: &str,
    active: bool,
    depth: usize,
) -> bool {
    if depth > 128 {
        return false;
    }
    match expr {
        Expr::Input(index) => active && matches!(index, Index::Loop(name) if name == variable),
        Expr::Ref(name) => spec.definition(name).is_some_and(|body| {
            step_reads_memory_at_scoped(body, spec, variable, active, depth + 1)
        }),
        Expr::Fold {
            variable: inner_variable,
            init,
            step,
            ..
        } => {
            step_reads_memory_at_scoped(init, spec, variable, active, depth + 1)
                || step_reads_memory_at_scoped(
                    step,
                    spec,
                    variable,
                    active && inner_variable != variable,
                    depth + 1,
                )
        }
        Expr::Zext32(inner)
        | Expr::Trunc8(inner)
        | Expr::Shr32One(inner)
        | Expr::Signbit32(inner)
        | Expr::Nonzero32(inner)
        | Expr::Shr32(inner, _)
        | Expr::Shl32(inner, _)
        | Expr::And32(inner, _) => {
            step_reads_memory_at_scoped(inner, spec, variable, active, depth + 1)
        }
        Expr::Add32(left, right)
        | Expr::Sub32(left, right)
        | Expr::Xor32(left, right)
        | Expr::Absdiff32(left, right)
        | Expr::Ult32(left, right)
        | Expr::Ule32(left, right) => {
            step_reads_memory_at_scoped(left, spec, variable, active, depth + 1)
                || step_reads_memory_at_scoped(right, spec, variable, active, depth + 1)
        }
        Expr::Select32(cond, then, els) => {
            step_reads_memory_at_scoped(cond, spec, variable, active, depth + 1)
                || step_reads_memory_at_scoped(then, spec, variable, active, depth + 1)
                || step_reads_memory_at_scoped(els, spec, variable, active, depth + 1)
        }
        Expr::Repeat32(_, init, body) => {
            step_reads_memory_at_scoped(init, spec, variable, active, depth + 1)
                || step_reads_memory_at_scoped(body, spec, variable, active, depth + 1)
        }
        Expr::Const32(_)
        | Expr::Const8(_)
        | Expr::Len32
        | Expr::Acc
        | Expr::Iter32
        | Expr::Previous(_)
        | Expr::InitialOutput(_)
        | Expr::State(_) => false,
    }
}

fn step_reads_memory_at(expr: &Expr, spec: &Spec, variable: &str, depth: usize) -> bool {
    step_reads_memory_at_scoped(expr, spec, variable, true, depth)
}

/// Does this expression introduce a nested fold binder with `name`?  The
/// scan follows definition references because they are transparent macros in
/// the surface language.  It is deliberately syntactic and conservative:
/// even an unused nested binder named `j` would capture every memory-address
/// occurrence underneath it if the memory binder were also spelled `j`.
fn nested_fold_binder_named(
    expr: &Expr,
    spec: &Spec,
    name: &str,
    depth: usize,
) -> Result<bool, String> {
    if depth > 128 {
        return Err("definition expansion exceeds the binder scan depth bound".into());
    }
    Ok(match expr {
        Expr::Fold {
            variable,
            init,
            step,
            ..
        } => {
            variable == name
                || nested_fold_binder_named(init, spec, name, depth + 1)?
                || nested_fold_binder_named(step, spec, name, depth + 1)?
        }
        Expr::Ref(definition) => {
            let body = spec
                .definition(definition)
                .ok_or_else(|| format!("unknown definition reference {definition}"))?;
            nested_fold_binder_named(body, spec, name, depth + 1)?
        }
        Expr::Zext32(inner)
        | Expr::Trunc8(inner)
        | Expr::Shr32(inner, _)
        | Expr::Shr32One(inner)
        | Expr::Shl32(inner, _)
        | Expr::And32(inner, _)
        | Expr::Signbit32(inner)
        | Expr::Nonzero32(inner) => nested_fold_binder_named(inner, spec, name, depth + 1)?,
        Expr::Add32(left, right)
        | Expr::Sub32(left, right)
        | Expr::Absdiff32(left, right)
        | Expr::Xor32(left, right)
        | Expr::Ult32(left, right)
        | Expr::Ule32(left, right) => {
            nested_fold_binder_named(left, spec, name, depth + 1)?
                || nested_fold_binder_named(right, spec, name, depth + 1)?
        }
        Expr::Select32(condition, then, otherwise) => {
            nested_fold_binder_named(condition, spec, name, depth + 1)?
                || nested_fold_binder_named(then, spec, name, depth + 1)?
                || nested_fold_binder_named(otherwise, spec, name, depth + 1)?
        }
        Expr::Repeat32(_, init, body) => {
            nested_fold_binder_named(init, spec, name, depth + 1)?
                || nested_fold_binder_named(body, spec, name, depth + 1)?
        }
        Expr::Const32(_)
        | Expr::Const8(_)
        | Expr::Len32
        | Expr::Input(_)
        | Expr::Previous(_)
        | Expr::InitialOutput(_)
        | Expr::State(_)
        | Expr::Acc
        | Expr::Iter32 => false,
    })
}

/// Pick the arena symbol for a shifted memory-position variable.  `j` is the
/// historical, readable name and is exact whenever no logical fold binder in
/// scope uses it.  When one does, use a symbol the surface lexer cannot
/// produce; the representation stays deterministic while capture becomes
/// impossible.  If the memory variable itself is surface-named `j`, the
/// historical spelling already tracks the surface shadowing exactly.
fn memory_step_symbol(
    step: &Expr,
    spec: &Spec,
    variable: &str,
    scope: &[ScopeBinding],
) -> Result<&'static str, String> {
    if variable == "j" {
        return Ok("j");
    }
    if scope
        .iter()
        .any(|binding| matches!(binding, ScopeBinding::Logical(surface) if surface == "j"))
        || nested_fold_binder_named(step, spec, "j", 0)?
    {
        Ok("$j")
    } else {
        Ok("j")
    }
}

/// Translate a fold body.  `name` is the defining `def` the recurrence key
/// is derived from; `iter32` uses of the fold variable itself are rejected
/// by `expr_term`, while an exact positional `input(i)` reads at the shifted
/// memory-address binder under the domain shift.
///
/// Variable scoping is lexical: each fold pushes its own binder only while
/// its step is translated, and innermost bindings win.  That is what makes
/// same-named nested surface folds meaningful rather than capture-prone.
fn fold_term(
    arena: &crate::arena::Arena,
    fold: &Expr,
    spec: &Spec,
    name: Option<&str>,
    scope: &[ScopeBinding],
    depth: usize,
    memo: &mut HashMap<String, TermId>,
) -> Result<TermId, String> {
    let Expr::Fold {
        variable,
        low,
        high,
        init,
        step,
    } = fold
    else {
        unreachable!("fold_term requires a fold expression");
    };
    let recurrence = match name {
        Some(definition) => {
            let width = init_width(init)?;
            format!("{definition}{width}")
        }
        None => {
            return Err(
                "folds must be named through a `def` reference to carry their recurrence key"
                    .into(),
            );
        }
    };
    let memory_indexing = step_reads_memory_at(step, spec, variable, 0);
    if memory_indexing && mixed_memory_position_use(step, spec, variable, true, 0)? {
        return Err(
            "a memory-position fold variable occurs in composite or non-positional arithmetic - the shifted audit representation would change its address".into(),
        );
    }
    // Ranges never belong to this fold's own variable scope, but enclosing
    // variables are legitimate - a rowsum inner range is `k*4 .. k*4+4`
    // with k the outer row variable.  The src shift applies exactly when
    // the fold indexes memory: its range counts byte positions in the
    // input.  A non-memory fold iterates logical units (rows), and its
    // range is already in those units - rowsum's outer fold runs 0..len
    // rows with no shift, matching the proven audit machinery.
    let shift = |term: TermId| {
        if memory_indexing {
            nat_add(arena, src(arena), term)
        } else {
            term
        }
    };
    let low_term = shift(index_term(arena, low, scope)?);
    let high_term = shift(index_term(arena, high, scope)?);
    let init_term = require_bv32(
        arena,
        expr_term(arena, init, spec, scope, depth, memo)?,
        "fold initial accumulator",
    )?;
    let mut step_scope = scope.to_vec();
    let step_var: &str = if memory_indexing {
        // Nested memory-indexing folds are outside the fragment since one
        // memory variable cannot name two distinct shifted addresses.  The
        // arena symbol itself is chosen capture-aware: a logical surface
        // binder named j must not capture the shifted address of an i-fold
        // merely because both representations use the same namespace.
        if scope
            .iter()
            .any(|binding| matches!(binding, ScopeBinding::Memory { .. }))
        {
            return Err(
                "nested memory-indexing folds are outside the audit translation fragment".into(),
            );
        }
        let symbol = memory_step_symbol(step, spec, variable, scope)?;
        step_scope.push(ScopeBinding::Memory {
            surface: variable.clone(),
            step: symbol,
        });
        symbol
    } else {
        step_scope.push(ScopeBinding::Logical(variable.clone()));
        variable.as_str()
    };
    let step_term = require_bv32(
        arena,
        expr_term(arena, step, spec, &step_scope, depth, memo)?,
        "fold step accumulator",
    )?;
    Ok(arena.fold(
        &recurrence,
        "mem0",
        low_term,
        high_term,
        init_term,
        step_var,
        "acc",
        step_term,
    ))
}

/// Detect the explicit copy shape: an `output[0..len] = input` rule and
/// nothing it cannot combine with.  Per-byte enumerations are deliberately
/// NOT promoted to copies — see the function tail for the discipline.
/// else.  Copy-shaped contracts carry memory-prefix facts instead of
/// The canonical ranged-map shape: exactly one map rule output[0..len] =
/// map(k, expr) - the up-filter form.  Constant-bounded zero fills may
/// coexist (they sit outside the length-dependent map range); everything
/// else is a precise rejection in this slice.
fn map_shape(spec: &Spec) -> Result<Option<(String, Expr)>, String> {
    // The mixing discipline applies only when a map rule is present at
    // all - copy and per-byte shapes are the other rule kinds' own
    // validation business.
    let mut found: Option<(String, Expr)> = None;
    for rule in spec.output_rules() {
        if let OutputRule::Map(low, high, variable, expr) = rule {
            let canonical = matches!(low, Index::Const(0)) && matches!(high, Index::Len);
            if !canonical {
                return Err(
                    "only output[0..len] = map(k, ...) shapes translate to the audit                      contract in this slice".into(),
                );
            }
            if found.is_some() {
                return Err("at most one ranged-map rule translates in this slice".into());
            }
            found = Some((variable.clone(), expr.clone()));
        }
    }
    if found.is_some() {
        for rule in spec.output_rules() {
            match rule {
                OutputRule::Copy(..) => {
                    return Err("copy and map rules do not mix in this slice".into())
                }
                OutputRule::Expr(..) => {
                    return Err("per-byte equations and map rules do not mix in this slice".into())
                }
                OutputRule::Map(..) => {}
                // Ranged maps size the output region to the symbolic
                // length and carry their obligations as map facts — a
                // zero fill or preservation range has no faithful
                // representation in that vocabulary.  Reject the mixture
                // rather than silently certifying only part of the spec.
                OutputRule::Zero(..) | OutputRule::Preserve(..) => {
                    return Err(
                        "zero fill and preservation do not mix with ranged maps in this                          translation slice: the map-fact contract cannot represent them".into(),
                    )
                }
            }
        }
    }
    Ok(found)
}

/// Explicit-copy detection only: the translation never promotes per-byte
/// enumerations into symbolic-length copies, so no write-prefix argument
/// is needed here.
fn copy_shape(spec: &Spec) -> Result<Option<u64>, String> {
    let mut copy_rules = 0usize;
    let mut expr_rules = 0usize;
    let mut zero_preserve = 0usize;
    let mut factor = 1u64;
    for rule in spec.output_rules() {
        match rule {
            OutputRule::Copy(low, high) => {
                copy_rules += 1;
                let canonical = matches!(low, Index::Const(0));
                let Some(k) = crate::spec::copy_high_factor(high) else {
                    return Err(
                        "only output[0..len*k] = input copy shapes with a positive constant                         row width translate to the audit contract in this slice"
                            .into(),
                    );
                };
                if !canonical {
                    return Err(
                        "only output[0..len] = input copy shapes translate to the audit                          contract in this slice"
                            .into(),
                    );
                }
                factor = k;
            }
            OutputRule::Expr(..) => expr_rules += 1,
            // Zero fill and preservation are neutral for copy-shape
            // detection: byte-level and ranged-map translations carry
            // them faithfully.  Only a spec that genuinely IS copy-shaped
            // rejects the mixture, below, once the shape is known.
            OutputRule::Zero(..) | OutputRule::Preserve(..) => zero_preserve += 1,
            OutputRule::Map(..) => {
                // Map rules are the map_shape detection's business and are
                // mutually exclusive with copy shapes; their presence here
                // means the contract is not copy-shaped.
                return Ok(None);
            }
        }
    }
    if copy_rules > 0 {
        if copy_rules > 1 {
            return Err("multiple copy ranges are outside the first audit slice".into());
        }
        if expr_rules > 0 {
            return Err(
                "copy ranges mixed with output equations are outside the first audit slice".into(),
            );
        }
        if zero_preserve > 0 {
            return Err(
                "zero fill and preservation do not mix with copy ranges in this                      translation slice: the copy-prefix contract cannot represent them".into(),
            );
        }
        return Ok(Some(factor));
    }
    // No implicit copy detection: a contiguous enumeration of per-byte
    // equations `output[k] = input(k)` is NOT silently rewritten
    // into a length-dependent copy prefix.  The enumeration assigns fixed
    // constant positions; the copy prefix is a claim about every position
    // below the symbolic length, and the two are equivalent only under a
    // length coincidence the translation would have to invent.  Specs
    // that mean a copy say so explicitly with `output[0..len] = input`;
    // per-byte equations translate as per-byte obligations.
    Ok(None)
}

/// The length-independent write prefix: one past the highest byte any
/// output equation or zero fill writes.  Length-dependent indices are a
/// precise error in this slice, matching the design's failure discipline.
fn write_prefix(spec: &Spec) -> Result<u64, String> {
    let mut prefix = 0u64;
    for rule in spec.output_rules() {
        match rule {
            OutputRule::Expr(index, _) => {
                fn mentions_len(index: &Index) -> bool {
                    match index {
                        Index::Len => true,
                        Index::Loop(_) => true,
                        Index::Add(l, r) | Index::Sub(l, r) => mentions_len(l) || mentions_len(r),
                        Index::Mul(base, _) | Index::Div(base, _) => mentions_len(base),
                        Index::Const(_) => false,
                    }
                }
                if mentions_len(index) {
                    return Err(
                        "length-dependent output positions are outside the first audit \
                         translation slice: the write prefix must be length-independent"
                            .into(),
                    );
                }
                let empty = std::collections::BTreeMap::new();
                let at = index
                    .eval(spec.min_len, &empty)
                    .map_err(|e| format!("output position: {e}"))?;
                prefix = prefix.max(at as u64 + 1);
            }
            OutputRule::Zero(_, high) => prefix = prefix.max(*high as u64),
            OutputRule::Copy(..) | OutputRule::Map(..) => {}
            OutputRule::Preserve(..) => {}
        }
    }
    Ok(prefix)
}

/// Derive the audit-contract pieces from a spec.  This is the mechanical
/// translation the design documents: one contract drives both the bounded
/// evidence pipeline and the inductive audit.
/// Translate one top-level spec definition in the empty binder context.
/// This is evidence-construction infrastructure: the audit still treats the
/// resulting term as untrusted evidence and independently checks every use.
/// Sharing the existing translator is what keeps machine evidence and the
/// derived contract structurally comparable instead of paraphrased.
pub fn definition_term(
    arena: &crate::arena::Arena,
    spec: &Spec,
    name: &str,
) -> Result<TermId, String> {
    let body = spec
        .definition(name)
        .ok_or_else(|| format!("unknown definition reference {name}"))?;
    let mut memo = HashMap::new();
    if let Expr::Fold { .. } = body {
        fold_term(arena, body, spec, Some(name), &[], 0, &mut memo)
    } else {
        expr_term(arena, body, spec, &[], 0, &mut memo)
    }
}

/// Translate a named spec definition that must be a fold into its audit
/// term at the full declared range - the exact same translation the
/// contract derivation performs, exposed so the compiler-generated loop
/// evidence can instantiate the SAME recurrence at the partial range.
/// Generation-side only: the audit never sees this, and a wrong
/// correspondence simply refutes the certificate.
pub fn definition_fold_term(
    arena: &crate::arena::Arena,
    spec: &Spec,
    name: &str,
) -> Result<TermId, String> {
    let body = spec
        .definition(name)
        .ok_or_else(|| format!("unknown definition reference {name}"))?;
    if !matches!(body, Expr::Fold { .. }) {
        return Err(format!("definition {name} is not a fold"));
    }
    let mut memo = HashMap::new();
    fold_term(arena, body, spec, Some(name), &[], 0, &mut memo)
}

fn allowed_contract_variables(abi: Abi) -> &'static [&'static str] {
    match abi {
        Abi::InputLen => &["n", "src"],
        Abi::OutputInputLen => &["n", "src", "dst"],
        Abi::OutputInputPreviousLen => &["n", "src", "dst", "prev"],
    }
}

/// Validate that a derived term mentions only the ABI's contract variables
/// plus binders that are structurally closed inside the term.  This is not a
/// convenience check: `acc`, loop indices, or a memory base absent from the
/// ABI are not ambient contract inputs.  Emitting them as free variables
/// would give the contract a different meaning from the surface spec.
fn validate_term_variables(
    arena: &crate::arena::Arena,
    term: TermId,
    abi: Abi,
    extra: &[&str],
    what: &str,
) -> Result<(), String> {
    let allowed = allowed_contract_variables(abi);
    for (symbol, _) in arena.free_vars(term) {
        let name = arena.symbol_text(symbol);
        if !allowed.contains(&name.as_str()) && !extra.contains(&name.as_str()) {
            return Err(format!(
                "{what} mentions {name}, which is not a contract variable for this ABI or a bound position"
            ));
        }
    }
    Ok(())
}

/// The spec's exact declared length domain as an audit assumption.
/// Ordinary derivation intentionally strengthens zero-minimum unit-step
/// machines to the universal-natural contract when that proof is within
/// reach; generation-side proof search can use this exact form as its
/// fallback without duplicating the encoding of min/max/step.
pub fn exact_length_domain(
    arena: &crate::arena::Arena,
    spec: &Spec,
) -> crate::stage3::LengthDomain {
    crate::stage3::LengthDomain {
        min_len: spec.min_len as u64,
        max_len: spec.max_len as u64,
        len_step: spec.len_step as u64,
        length: n(arena),
    }
}

fn validate_derived_contract(
    arena: &crate::arena::Arena,
    spec: &Spec,
    derived: &DerivedContract,
) -> Result<(), String> {
    for (_, value) in &derived.bindings {
        validate_term_variables(arena, *value, spec.abi, &[], "ABI binding")?;
    }
    if let Some(domain) = &derived.length_domain {
        validate_term_variables(arena, domain.length, spec.abi, &[], "length domain")?;
    }
    for region in &derived.regions {
        validate_term_variables(arena, region.base, spec.abi, &[], "region base")?;
        validate_term_variables(arena, region.length, spec.abi, &[], "region length")?;
    }
    validate_term_variables(arena, derived.output_base, spec.abi, &[], "output base")?;
    if let Some(bytes) = &derived.postcondition {
        for (_, value) in bytes {
            validate_term_variables(arena, *value, spec.abi, &[], "output byte")?;
        }
    }
    for fact in &derived.memory_postcondition {
        validate_term_variables(arena, fact.dst, spec.abi, &[], "copy destination")?;
        validate_term_variables(arena, fact.src, spec.abi, &[], "copy source")?;
        validate_term_variables(arena, fact.len, spec.abi, &[], "copy length")?;
    }
    for fact in &derived.map_postcondition {
        validate_term_variables(arena, fact.dst, spec.abi, &[], "map destination")?;
        validate_term_variables(arena, fact.len, spec.abi, &[], "map length")?;
        validate_term_variables(arena, fact.expr, spec.abi, &[fact.var], "map content")?;
    }
    for (_, value) in &derived.register_postcondition {
        validate_term_variables(arena, *value, spec.abi, &[], "register result")?;
    }
    Ok(())
}

pub fn derive(arena: &crate::arena::Arena, spec: &Spec) -> Result<DerivedContract, String> {
    let integer_result = spec.abi == Abi::InputLen;
    let bindings = match spec.abi {
        Abi::OutputInputLen => vec![(2u8, n(arena)), (6u8, src(arena)), (7u8, dst(arena))],
        // input-len: rdi carries the input base, rsi the length.
        Abi::InputLen => vec![(6u8, n(arena)), (7u8, src(arena))],
        // output-input-previous-len: rdi output, rsi input, rdx previous,
        // rcx len - the register order machine.rs argument passing uses.
        Abi::OutputInputPreviousLen => {
            vec![
                (1u8, n(arena)),
                (2u8, prev(arena)),
                (6u8, src(arena)),
                (7u8, dst(arena)),
            ]
        }
    };
    let prefix = write_prefix(spec)?;
    let map = map_shape(spec)?;
    let copy = copy_shape(spec)?;
    // The input region must cover what the copy READS, not merely len:
    // output[0..len*k] = input consumes len*k input bytes, so input
    // sizing follows the copy extent exactly, plus whatever slack the
    // spec declares.  For the canonical shape k is 1 and this is the
    // len-plus-slack the slice always derived - no existing spec moves.
    let copy_extent = copy.map(|k| scaled_len(arena, k));
    let base_input = copy_extent.clone().unwrap_or_else(|| n(arena));
    let input_length = if spec.input_slack == 0 {
        base_input
    } else {
        nat_add(arena, base_input, arena.nat_lit(spec.input_slack as u64))
    };
    let output_length = if let Some(extent) = copy_extent.clone() {
        extent
    } else if map.is_some() {
        n(arena)
    } else {
        arena.nat_lit(prefix)
    };
    let mut regions = vec![
        gregion(
            arena,
            "mem0",
            src(arena),
            input_length,
            Permissions::READ,
            true,
        )
        .map_err(|e| format!("input region: {e}"))?,
    ];
    if spec.abi == Abi::OutputInputPreviousLen {
        regions.push(
            gregion(
                arena,
                "mem0",
                prev(arena),
                n(arena),
                Permissions::READ,
                true,
            )
            .map_err(|e| format!("previous region: {e}"))?,
        );
    }
    if !integer_result {
        regions.push(
            gregion(
                arena,
                "mem0",
                dst(arena),
                output_length,
                Permissions::WRITE,
                false,
            )
            .map_err(|e| format!("output region: {e}"))?,
        );
    }
    // Scratch arena: a read-write region of the declared size immediately
    // after the input region.  Chain compositions stage intermediate
    // results there; the strict-provenance composition checks are
    // linear-decidable exactly because the layout is structural.
    if let Some(scratch_index) = spec.scratch() {
        let scratch_len = index_term(arena, scratch_index, &[])?;
        let scratch_base = nat_add(arena, src(arena), n(arena));
        regions.push(
            gregion(
                arena,
                "mem0",
                scratch_base,
                scratch_len,
                Permissions::READ_WRITE,
                false,
            )
            .map_err(|e| format!("scratch region: {e}"))?,
        );
    }
    // Top-level definitions form a finite acyclic specification graph in
    // every accepted spec.  Sharing their translated terms is essential for
    // rows2: the validity chain is a deep DAG reused by every output byte,
    // and tree expansion duplicates it exponentially.  The cache is local
    // to one derivation and only consulted outside binder-dependent scopes.
    let mut definition_memo = HashMap::new();
    let register_postcondition = if integer_result {
        let expr = spec
            .result_expr()
            .expect("input-len specs carry a result declaration");
        vec![(
            0u8,
            expr_term(arena, expr, spec, &[], 0, &mut definition_memo)?,
        )]
    } else {
        Vec::new()
    };
    // Length assumptions are optional by design: when the machine proves
    // the stronger universal-natural statement the contract stays version 1
    // and says so.  A nonzero minimum or stepped domain is different - the
    // proof may depend on those positions existing or aligning, so the
    // contract must carry the exact domain rather than silently strengthen
    // the spec into an unverifiable universal claim.  A finite maximum can
    // be load-bearing too (the narrow forward counter is the canonical
    // case), but whether it is needed is a proof-search fact rather than a
    // syntactic one; certgen retries with `exact_length_domain` only after
    // the stronger universal attempt fails.
    let length_domain = if spec.min_len > 0 || spec.len_step > 1 {
        Some(exact_length_domain(arena, spec))
    } else {
        None
    };
    let (postcondition, memory_postcondition) = if integer_result {
        // Integer-returning entries carry their whole contract in the
        // register postcondition; there is no output memory at all.
        (None, Vec::new())
    } else if let Some((variable, map_expr)) = &map {
        // The ranged-map contract: positional content over the whole
        // length-dependent output prefix.  The position variable is a
        // plain byte position - input(k) translates to src+k, previous(k)
        // to prev+k - never the shifted memory-indexing j.
        let leaked: &'static str = Box::leak(variable.clone().into_boxed_str());
        let map_scope = [ScopeBinding::Logical(variable.clone())];
        let term = expr_term(arena, map_expr, spec, &map_scope, 0, &mut definition_memo)?;
        let fact = crate::proof::MapFact {
            dst: dst(arena),
            len: n(arena),
            var: leaked,
            expr: term,
        };
        let derived = DerivedContract {
            length_domain,
            bindings,
            regions,
            postcondition: None,
            output_base: dst(arena),
            memory_postcondition: Vec::new(),
            map_postcondition: vec![fact],
            register_postcondition,
        };
        validate_derived_contract(arena, spec, &derived)?;
        return Ok(derived);
    } else if let Some(k) = copy {
        (
            None,
            vec![MemoryFact {
                dst: dst(arena),
                src: src(arena),
                len: scaled_len(arena, k),
            }],
        )
    } else {
        // The physical write prefix is exactly the output region this
        // slice derives.  Every byte inside it must have one meaning -
        // expression, zero fill, or preservation - because the bounded
        // spec semantics rejects gaps and overlaps rather than leaving
        // them unspecified.  Check that contract before enumerating the
        // byte postconditions: without it the inductive audit would prove
        // a strictly weaker specification whenever a gap was never turned
        // into an obligation.
        let mut covered = vec![false; prefix as usize];
        let mut cover = |at: u64, what: &str| -> Result<(), String> {
            if at >= prefix {
                return Ok(());
            }
            let slot = &mut covered[at as usize];
            if *slot {
                return Err(format!(
                    "output byte {at} has overlapping meanings ({what} reaches an already-covered byte)"
                ));
            }
            *slot = true;
            Ok(())
        };
        for rule in spec.output_rules() {
            match rule {
                OutputRule::Expr(Index::Const(at), _) if *at >= 0 => {
                    cover(*at as u64, "expression")?;
                }
                OutputRule::Zero(low, high) | OutputRule::Preserve(low, high) => {
                    if *low < 0 || high < low {
                        return Err("malformed output fill range".into());
                    }
                    for at in *low..*high {
                        cover(at as u64, "range fill")?;
                    }
                }
                _ => {}
            }
        }
        if let Some(at) = covered.iter().position(|covered| !covered) {
            return Err(format!(
                "output byte {at} has no coverage in the write prefix - the spec semantics is undefined there"
            ));
        }
        let mut bytes = Vec::new();
        for rule in spec.output_rules() {
            match rule {
                OutputRule::Expr(Index::Const(at), expr) if *at >= 0 => {
                    bytes.push((
                        *at as u64,
                        expr_term(arena, expr, spec, &[], 0, &mut definition_memo)?,
                    ));
                }
                OutputRule::Expr(..) => {
                    return Err(
                        "output equations must assign constant positions in the first \
                         audit translation slice"
                            .into(),
                    );
                }
                OutputRule::Copy(..) => {
                    return Err(
                        "copy ranges did not form the canonical output[0..len] = input shape"
                            .into(),
                    );
                }
                OutputRule::Map(..) => {
                    return Err(
                        "ranged-map output rules await the map-fact memory generalization".into(),
                    );
                }
                // Zero and Preserve are real value obligations, not
                // commentary: dropping them would certify any bytes the
                // machine happened to leave in the range.  Both have
                // concrete bounds, so they enumerate as per-byte equations
                // exactly like the Expr rules — zero as the constant byte,
                // preservation as equality with the initial memory content
                // at the output position.  Bytes a correct machine never
                // writes still satisfy preservation because the audit
                // evaluates unwritten positions as their initial contents;
                // zero requires an actual write of zero, since the initial
                // contents of the write-only region are arbitrary.
                OutputRule::Zero(low, high) => {
                    if *low < 0 || high < low {
                        return Err("malformed zero fill range".into());
                    }
                    for at in *low..*high {
                        bytes.push((at as u64, arena.bv_lit(Sort::Bv8, 0)));
                    }
                }
                OutputRule::Preserve(low, high) => {
                    if *low < 0 || high < low {
                        return Err("malformed preserve range".into());
                    }
                    // Only the overlap with the write prefix is a real
                    // obligation: positions at or past the prefix lie
                    // outside the writable region entirely, so the
                    // memory-safety discipline already forbids every
                    // write to them - preservation there holds by
                    // construction and enumerating bytes would only bloat
                    // the contract.  Inside the prefix the machine may
                    // write, so each byte must provably keep its initial
                    // contents.
                    for at in *low..*high {
                        if (at as u64) < prefix {
                            bytes.push((
                                at as u64,
                                arena.load8(
                                    "mem0",
                                    nat_add(arena, dst(arena), arena.nat_lit(at as u64)),
                                ),
                            ));
                        }
                    }
                }
            }
        }
        bytes.sort_by_key(|(at, _)| *at);
        (Some(bytes), Vec::new())
    };
    let derived = DerivedContract {
        length_domain,
        bindings,
        regions,
        map_postcondition: Vec::new(),
        postcondition,
        output_base: if integer_result {
            arena.nat_lit(0)
        } else {
            dst(arena)
        },
        memory_postcondition,
        register_postcondition,
    };
    validate_derived_contract(arena, spec, &derived)?;
    Ok(derived)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn spec_of(text: &str) -> Spec {
        crate::spec::parse_spec(text).expect("spec parses")
    }

    #[test]
    fn memory_indexing_fold_rejects_mixed_position_and_arithmetic_use() {
        // `input(i)` makes i a memory-position iterator, so the audit
        // domain shift represents it as j = src+i.  The SAME i occurring
        // inside composite arithmetic cannot be replaced by j: input(i+1)
        // would otherwise land at src+j+1 rather than src+i+1.  The slice
        // must reject the mixed shape instead of translating the two
        // occurrences at different byte positions.
        let spec = spec_of(
            "length 4..=8
             abi input-len
             def mixed = fold(i, 0, len - 1, const32(0), add32(acc, add32(zext32(input(i)), zext32(input((len - i) - 1)))))
             result u32 = mixed
",
        );
        let error = match derive(&crate::arena::garena(), &spec) {
            Err(error) => error,
            Ok(_) => panic!("mixed positional/arithmetic fold-index use must not derive"),
        };
        assert!(
            error.contains("memory-position") || error.contains("composite"),
            "unexpected diagnostic: {error}"
        );
    }

    #[test]
    fn memory_fold_step_variable_does_not_capture_a_nested_logical_j() {
        // The audit historically spells the shifted memory-position binder
        // as j.  Surface scopes are different: here i is the outer memory
        // position while j is a nested logical repetition count.  If both
        // lower to the same arena variable, input(i) inside the inner fold
        // is captured by the inner binder and counts input positions 0,1
        // instead of repeating the outer byte input(i).
        let spec = spec_of(
            "length 1..=4
             abi input-len
             def twice = fold(j, 0, 2, const32(0), add32(acc, zext32(input(i))))
             def outer = fold(i, 0, len, const32(0), add32(acc, twice))
             result u32 = outer
",
        );
        let derived = match derive(&crate::arena::garena(), &spec) {
            Err(error) => panic!(
                "the capture shape should remain translatable with a fresh memory binder: {error}"
            ),
            Ok(derived) => derived,
        };
        // The pin is structural: the inner logical fold must not bind the
        // same symbol that the outer memory scan uses for input(i).
        fn collect_folds(
            arena: &crate::arena::Arena,
            at: crate::arena::TermId,
            out: &mut Vec<(String, String)>,
            seen: &mut std::collections::HashSet<crate::arena::TermId>,
        ) {
            if !seen.insert(at) {
                return;
            }
            if let crate::arena::Node::Fold {
                step_var,
                acc_var,
                step,
                low,
                high,
                init,
                ..
            } = arena.node(at).clone()
            {
                out.push((arena.symbol_text(step_var), arena.symbol_text(acc_var)));
                for child in [low, high, init, step] {
                    collect_folds(arena, child, out, seen);
                }
            } else {
                for child in crate::arena::node_children(&arena.node(at).clone()) {
                    collect_folds(arena, child, out, seen);
                }
            }
        }
        let mut folds = Vec::new();
        collect_folds(
            &crate::arena::garena(),
            derived.register_postcondition[0].1,
            &mut folds,
            &mut std::collections::HashSet::new(),
        );
        let step_vars: Vec<&str> = folds.iter().map(|(step, _)| step.as_str()).collect();
        assert_eq!(
            step_vars.len(),
            step_vars
                .iter()
                .collect::<std::collections::BTreeSet<_>>()
                .len(),
            "nested translation must not reuse one step binder for two meanings: {folds:?}"
        );
    }

    #[test]
    fn nested_same_named_logical_fold_shadows_the_memory_position() {
        // Surface shadowing is lexical: the inner fold's i is a logical
        // repetition count and hides the outer memory-position i.  Its
        // input(i+1) must therefore be src+i+1, never src+j+1 where j is
        // the outer shifted memory address.
        let spec = spec_of(
            "length 2..=4
             abi input-len
             def inner = fold(i, 0, 2, const32(0), add32(acc, zext32(input(i + 1))))
             def outer = fold(i, 0, len, const32(0), add32(acc, add32(zext32(input(i)), inner)))
             result u32 = outer
",
        );
        let derived = derive(&crate::arena::garena(), &spec)
            .expect("shadowed logical/memory fold shape derives");
        let root = derived.register_postcondition[0].1;
        let arena = crate::arena::garena();
        let mut inner_step = None;
        let mut stack = vec![root];
        let mut seen = std::collections::HashSet::new();
        while let Some(at) = stack.pop() {
            if !seen.insert(at) {
                continue;
            }
            if let crate::arena::Node::Fold { step_var, step, .. } = arena.node(at).clone() {
                if arena.symbol_text(step_var) == "i" {
                    inner_step = Some(step);
                }
            }
            stack.extend(crate::arena::node_children(&arena.node(at).clone()));
        }
        let inner_step = inner_step.expect("the nested logical i-fold is present");
        let mut symbols = std::collections::BTreeSet::new();
        let mut stack = vec![inner_step];
        let mut seen = std::collections::HashSet::new();
        while let Some(at) = stack.pop() {
            if !seen.insert(at) {
                continue;
            }
            if let crate::arena::Node::Var(symbol, _) = arena.node(at).clone() {
                symbols.insert(arena.symbol_text(symbol));
            }
            stack.extend(crate::arena::node_children(&arena.node(at).clone()));
        }
        assert!(
            symbols.contains("i"),
            "inner logical position missing: {symbols:?}"
        );
        assert!(
            symbols.contains("src"),
            "input read missing its source base: {symbols:?}"
        );
        assert!(
            !symbols.contains("j") && !symbols.contains("$j"),
            "outer memory binder leaked into the shadowed inner scope: {symbols:?}"
        );
    }

    #[test]
    fn accumulator_outside_a_binder_is_rejected() {
        // The bounded evaluator rejects acc outside a fold/repeat frame.
        // The audit translation must not silence that error by emitting an
        // unbound accumulator variable into the contract: contract variables
        // are n/src/dst/prev, while acc exists only as a fold binder.
        let spec = spec_of(
            "length 0..=4
             abi input-len
             result u32 = acc
",
        );
        let error = match derive(&crate::arena::garena(), &spec) {
            Err(error) => error,
            Ok(_) => panic!("an unbound accumulator must not derive"),
        };
        assert!(
            error.contains("accumulator") || error.contains("acc"),
            "unexpected diagnostic: {error}"
        );
    }

    #[test]
    fn abi_foreign_memory_base_is_rejected() {
        // output-input-len has no previous region and no prev ABI binding.
        // A previous(k) read must not become an unbound contract variable:
        // the resulting contract would mean something different from the
        // two-argument machine ABI the spec declares.
        let spec = spec_of(
            "length 1..=4
             abi output-input-len
             output[0] = trunc8(zext32(previous(0)))
",
        );
        let error = match derive(&crate::arena::garena(), &spec) {
            Err(error) => error,
            Ok(_) => panic!("an ABI-foreign memory base must not derive"),
        };
        assert!(
            error.contains("contract variable") || error.contains("ABI") || error.contains("prev"),
            "unexpected diagnostic: {error}"
        );
    }

    #[test]
    fn expression_width_discipline_is_checked_before_translation() {
        // The bounded bitvector constructors are narrow: zext32 consumes
        // exactly width 8, trunc8 consumes exactly width 32, and every
        // arithmetic/comparison/select32 operand is width 32.  The arena's
        // type checker deliberately allows non-widening coercions as rewrite
        // intermediates, so the spec translator must enforce the surface
        // discipline itself rather than accepting identity coercions the
        // bounded semantics rejects.
        for (expr, why) in [
            ("trunc8(zext32(len32))", "zext32 of width 32"),
            ("trunc8(trunc8(len32))", "trunc8 of width 8"),
            (
                "trunc8(add32(zext32(input(0)), input(0)))",
                "width-8 add32 operand",
            ),
        ] {
            let text = format!(
                "length 1..=4
abi output-input-len
output[0] = {expr}
"
            );
            let spec = spec_of(&text);
            let error = match derive(&crate::arena::garena(), &spec) {
                Err(error) => error,
                Ok(_) => panic!("{why} must not derive"),
            };
            assert!(
                error.contains("width") || error.contains("sort"),
                "{why}: unexpected diagnostic: {error}"
            );
        }
    }

    #[test]
    fn scratch_region_is_uninitialized_in_the_derived_contract() {
        // Scratch is an existential arena: bytes may be written and then
        // read, but reading before initialization faults in the bounded
        // machine.  Marking the audit region initialized would erase that
        // obligation and permit fabricated initial scratch contents.
        let spec = spec_of(
            "length 0..=64
             abi input-len
             scratch len
             result u32 = const32(0)
",
        );
        let derived = derive(&crate::arena::garena(), &spec).expect("scratch spec derives");
        let scratch = derived
            .regions
            .iter()
            .find(|region| region.permissions.writable && region.permissions.readable)
            .expect("scratch region");
        assert!(
            !scratch.initialized,
            "derived scratch memory must start uninitialized"
        );
    }

    #[test]
    fn memory_indexing_fold_rejects_nested_range_use() {
        // A nested fold's range is outside its own binder but inside the
        // enclosing step.  If the enclosing memory-position variable i
        // bounds that range, the occurrence is arithmetic in the logical
        // byte-index domain, not a shifted memory address.  Treating it as
        // j=src+i would add the input base to the trip count.
        let spec = spec_of(
            "length 1..=4
             abi input-len
             def inner = fold(k, 0, i, const32(0), add32(acc, const32(1)))
             def outer = fold(i, 0, len, const32(0), add32(add32(acc, zext32(input(i))), inner))
             result u32 = outer
",
        );
        let error = match derive(&crate::arena::garena(), &spec) {
            Err(error) => error,
            Ok(_) => panic!("a memory variable in a nested fold range must not derive"),
        };
        assert!(
            error.contains("composite") || error.contains("non-positional"),
            "unexpected diagnostic: {error}"
        );
    }

    /// The byte-sum spec derives exactly the hand-written contract pieces
    /// stage3 carries: same ABI bindings, same regions, same per-byte
    /// postcondition terms with the fold domain shift applied, same output
    /// base.  This is the one-contract acceptance pin: a user changing the
    /// spec changes both verification paths without touching contract JSON.
    /// rows2 is the scalability pin for definition sharing: its validity
    /// chain is deep and reused by every output byte.  Derivation must
    /// complete as a small shared DAG, not as a tree-expanded copy per use.
    #[test]
    fn rows2_derivation_is_deep_but_shared() {
        fn dag_nodes(roots: &[crate::arena::TermId]) -> usize {
            // Exact in a hash-consed arena: reachable-id counting is the
            // true shared-DAG size the pointer walk approximated.
            let mut seen = std::collections::HashSet::new();
            let mut stack: Vec<crate::arena::TermId> = roots.to_vec();
            while let Some(id) = stack.pop() {
                if !seen.insert(id) {
                    continue;
                }
                stack.extend(crate::arena::node_children(&crate::arena::gnode(id)));
            }
            seen.len()
        }

        let path = concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/examples/filter2-rows2-stream.amber"
        );
        let source = std::fs::read_to_string(path).expect("rows2 source reads");
        crate::source::parse(&source).expect("rows2 source parses");
        let registered = crate::registry::entry("filter2_rows2_stream").expect("rows2 entry");
        let derived =
            derive(&crate::arena::garena(), &registered.spec).expect("rows2 spec derives");
        let bytes = derived
            .postcondition
            .as_ref()
            .expect("byte-shaped rows2 outputs");
        assert_eq!(bytes.len(), 17);
        let ids: Vec<crate::arena::TermId> = bytes.iter().map(|(_, id)| *id).collect();
        let nodes = dag_nodes(&ids);
        assert!(
            nodes < 10_000,
            "rows2 output terms must stay a shared DAG, got {nodes} nodes"
        );
        let largest_pos = ids
            .iter()
            .map(|id| dag_nodes(&[*id]))
            .enumerate()
            .max_by_key(|(_, nodes)| *nodes)
            .map(|(pos, _)| pos)
            .expect("a rows2 output term");
        // The hash-consed CBOR arena is the compactness guarantee the
        // wire shape selection used to provide: interning the largest
        // term must deduplicate it structurally, and the encoded table
        // stays small even though the tree expansion is exponential.
        let mut assembly = crate::certcbor::Assembler::new();
        let root = assembly.intern_global(bytes[largest_pos].1);
        assert!(
            assembly.nodes.len() < 20_000,
            "rows2 arena must deduplicate the shared DAG, got {} nodes",
            assembly.nodes.len()
        );
        let tables = crate::certcbor::Tables::validate(
            assembly.symbols.clone(),
            assembly.nodes.clone(),
            &[root],
            &[],
        )
        .expect("self-produced tables validate");
        let tr = tables
            .reconstruct_all(&crate::arena::garena())
            .expect("arena reconstructs");
        let reconstructed = tr.at(root).expect("root present");
        assert_eq!(
            reconstructed, bytes[largest_pos].1,
            "the table roundtrip must recover the identical hash-consed id"
        );
        let encoded = crate::cbor::encode(&assembly.terms_value()).expect("table encodes");
        assert!(
            encoded.len() < 2_000_000,
            "rows2 arena encoding must stay compact, got {} bytes",
            encoded.len()
        );
    }

    #[test]
    fn byte_sum_derivation_matches_the_committed_contract() {
        let spec = spec_of(
            "length 0..=64\n\
             abi output-input-len\n\
             def sum = fold(i, 0, len, const32(0), add32(acc, zext32(input(i))))\n\
             output[0] = trunc8(sum)\n\
             output[1] = trunc8(shr32(sum, 8))\n\
             output[2] = trunc8(shr32(sum, 16))\n\
             output[3] = trunc8(shr32(sum, 24))\n\
             output[4..64] = preserve\n",
        );
        let derived = derive(&crate::arena::garena(), &spec).expect("byte-sum spec derives");
        let (_, bindings, regions, postcondition, output_base) =
            crate::stage3::byte_sum_evidence(&crate::arena::garena());
        assert_eq!(derived.bindings, bindings);
        assert_eq!(derived.regions, regions);
        assert_eq!(derived.postcondition, Some(postcondition));
        assert_eq!(derived.output_base, output_base);
        assert!(derived.memory_postcondition.is_empty());
    }

    /// The up-filter ranged-map spec derives the pointwise map fact the
    /// hand-written stage3 test carries: dst base, length n, position
    /// variable k, and the exact additive content expression - input(k)
    /// translating to src+k and previous(k) to prev+k, never the shifted
    /// memory-indexing j.
    #[test]
    fn up_filter_derivation_produces_the_map_fact() {
        let spec = spec_of(
            "length 0..=64
             abi output-input-previous-len
             output[0..len] = map(k, trunc8(add32(zext32(input(k)), zext32(previous(k)))))",
        );
        let derived = derive(&crate::arena::garena(), &spec).expect("up-filter spec derives");
        assert_eq!(derived.map_postcondition.len(), 1);
        let fact = &derived.map_postcondition[0];
        assert_eq!(fact.dst, crate::arena::gvar("dst", Sort::Nat));
        assert_eq!(fact.len, crate::arena::gvar("n", Sort::Nat));
        assert_eq!(fact.var, "k");
        // The exact content expression: trunc8(zext32(mem0[src+k]) + zext32(mem0[prev+k])).
        let k = crate::arena::gvar("k", Sort::Nat);
        let read = |base: crate::arena::TermId| {
            crate::arena::gzext(
                Sort::Bv32,
                crate::arena::gload8("mem0", crate::arena::gnat_add(base, k.clone())),
            )
        };
        let expected = crate::arena::gtrunc(
            Sort::Bv8,
            crate::arena::gbv_add(
                read(crate::arena::gvar("src", Sort::Nat)),
                read(crate::arena::gvar("prev", Sort::Nat)),
            ),
        );
        assert_eq!(fact.expr, expected, "positional content expression");
        assert!(derived.memory_postcondition.is_empty());
        assert!(derived.postcondition.is_none());
        // The output region is length-dependent exactly like the copy shape.
        let output = derived
            .regions
            .iter()
            .find(|region| region.permissions.writable)
            .expect("output region");
        assert_eq!(output.length, crate::arena::gvar("n", Sort::Nat));
        // The previous region is derived read-only initialized.
        assert!(derived.regions.iter().any(|region| {
            region.base == crate::arena::gvar("prev", Sort::Nat)
                && region.permissions.readable
                && !region.permissions.writable
        }));
    }

    /// repeat32 unrolls at translation time: the CRC bit-step shape with
    /// count 2 must produce exactly the twice-nested bitwise chain, with
    /// the outer fold accumulator surviving only in the innermost init
    /// position - shadowing means every acc inside the repeat body is the
    /// round accumulator.
    #[test]
    fn repeat32_unrolls_into_nested_bitwise_steps() {
        let spec = spec_of(
            "length 0..=64
             abi output-input-len
             def crc = fold(j, 0, k + 1, const32(0), repeat32(2, xor32(acc, zext32(input(j))), xor32(shr32one(acc), and32(sub32(const32(0), and32(acc, 1)), 3988292384))))
             output[0..len] = map(k, trunc8(crc))",
        );
        let derived = derive(&crate::arena::garena(), &spec).expect("crc-shaped spec derives");
        assert_eq!(derived.map_postcondition.len(), 1);
        let fact = &derived.map_postcondition[0];
        // The exact twice-unrolled step: bitstep(bitstep(xor(outer-acc,
        // zext-load))).
        let acc = || crate::arena::gvar("acc", Sort::Bv32);
        let poly = || crate::arena::gbv_lit(Sort::Bv32, 3988292384);
        let load = || {
            crate::arena::gzext(
                Sort::Bv32,
                crate::arena::gload8("mem0", crate::arena::gvar("j", Sort::Nat)),
            )
        };
        let bitstep = |x: crate::arena::TermId| {
            crate::arena::gbv_xor(
                crate::arena::gbv_shr(x.clone(), 1),
                crate::arena::gbv_and(
                    crate::arena::gbv_sub(
                        crate::arena::gbv_lit(Sort::Bv32, 0),
                        crate::arena::gbv_and(x, crate::arena::gbv_lit(Sort::Bv32, 1)),
                    ),
                    poly(),
                ),
            )
        };
        let round0 = crate::arena::gbv_xor(acc(), load());
        let round1 = bitstep(round0);
        let round2 = bitstep(round1);
        let Expr::Fold { step, .. } = spec.definition("crc").expect("crc def") else {
            panic!("crc is a fold");
        };
        let _ = (step, fact);
        // Compare against the derived positional content fold step.
        // Id equality is exact structural equality under hash-consing:
        // the derived positional content must be the trunc8 of the crc32
        // fold with the bitwise-unrolled step.
        let expected = crate::arena::gtrunc(
            Sort::Bv8,
            crate::arena::garena().fold(
                "crc32".into(),
                "mem0",
                crate::arena::gvar("src", Sort::Nat),
                crate::arena::gnat_add(
                    crate::arena::gnat_add(
                        crate::arena::gvar("src", Sort::Nat),
                        crate::arena::gvar("k", Sort::Nat),
                    ),
                    crate::arena::gnat_lit(1),
                ),
                crate::arena::gbv_lit(Sort::Bv32, 0),
                "j",
                "acc",
                round2,
            ),
        );
        assert_eq!(fact.expr, expected, "repeat32 must unroll at translation");
    }

    /// Fixed-position outputs are inside the derivation slice: the CRC
    /// shape - a length fold finalized by xor and truncated per byte -
    /// derives its positional postcondition with the crc32 recurrence key
    /// and the bitwise unrolled step intact.
    #[test]
    fn crc_fixed_position_outputs_derive() {
        let spec = spec_of(
            "length 0..=64
             abi output-input-len
             def crc = fold(j, 0, len, const32(4294967295), repeat32(8, xor32(acc, zext32(input(j))), xor32(shr32one(acc), and32(sub32(const32(0), and32(acc, 1)), 3988292384))))
             output[0] = trunc8(xor32(crc, const32(4294967295)))
             output[1..64] = zero",
        );
        let derived = derive(&crate::arena::garena(), &spec).expect("crc spec derives");
        let positions = derived
            .postcondition
            .as_ref()
            .expect("positional postcondition");
        let (at, term) = positions
            .iter()
            .find(|(at, _)| *at == 0)
            .expect("position 0");
        assert_eq!(*at, 0);
        let crate::arena::Node::Trunc(Sort::Bv8, inner) = crate::arena::gnode(*term) else {
            panic!("position 0 is a truncated width-32 value");
        };
        let crate::arena::Node::BvXor(_, _) = crate::arena::gnode(inner) else {
            panic!("the final xor with all-ones is outermost");
        };
        // Content assertions render through the export boundary - test-only
        // rendering for substring pinning.
        let text = crate::arena_logic::gdebug_render(inner);
        assert!(text.contains("crc32"), "the recurrence key is stable");
        assert!(
            text.contains("3988292384"),
            "the unrolled bit-step polynomial survives translation"
        );
    }

    #[test]
    fn avg_filter_derivation_produces_the_shifted_lane_fold() {
        // Single-row grayscale avg: output[k] = input[k] + floor(output[k-1]/2)
        // mod 256.  The lane byte is extracted with and32 before halving -
        // the machine-matching form: the machine's `and eax, 255` isolates
        // exactly the same byte, so machine and evidence share structure
        // rather than needing a mask/zext-trunc conversion.
        let spec = spec_of(
            "length 0..=64
             abi output-input-len
             def lane = fold(j, 0, k + 1, const32(0), add32(zext32(input(j)), shr32one(and32(acc, 255))))
             output[0..len] = map(k, trunc8(lane))",
        );
        let derived = derive(&crate::arena::garena(), &spec).expect("avg-filter spec derives");
        assert_eq!(derived.map_postcondition.len(), 1);
        let fact = &derived.map_postcondition[0];
        assert_eq!(fact.var, "k");
        // The step carries the shifted lane byte exactly: input byte plus
        // the halved and-masked accumulator.
        let expected_step = crate::arena::gbv_add(
            crate::arena::gzext(
                Sort::Bv32,
                crate::arena::gload8("mem0", crate::arena::gvar("j", Sort::Nat)),
            ),
            crate::arena::gbv_shr(
                crate::arena::gbv_and(
                    crate::arena::gvar("acc", Sort::Bv32),
                    crate::arena::gbv_lit(Sort::Bv32, 255),
                ),
                1,
            ),
        );
        let crate::arena::Node::Trunc(_, inner) = crate::arena::gnode(fact.expr) else {
            panic!("positional content must be trunc8 of the lane fold")
        };
        let crate::arena::Node::Fold {
            step, recurrence, ..
        } = crate::arena::gnode(inner)
        else {
            panic!("content must be a fold")
        };
        assert_eq!(crate::arena::gsymbol_text(recurrence), "lane32");
        assert_eq!(step, expected_step, "halved-lane step shape");
    }

    /// A contiguous enumeration of copy-shaped byte equations is NOT
    /// promoted to a memory-prefix fact: the equations assign fixed
    /// constant positions, and the translation must not invent the
    /// symbolic-length coincidence that would make the shapes agree.
    /// Each equation becomes its own byte obligation; a spec that means
    /// a copy says `output[0..len] = input` explicitly.
    #[test]
    fn copy_enumeration_stays_per_byte_obligations() {
        let mut text = String::from(
            "length 64..=64
abi output-input-len
",
        );
        for k in 0..64 {
            text.push_str(&format!(
                "output[{k}] = input({k})
"
            ));
        }
        let spec = spec_of(&text);
        let derived = derive(&crate::arena::garena(), &spec).expect("enumeration spec derives");
        assert!(
            derived.memory_postcondition.is_empty(),
            "no copy-prefix fact may be invented for an enumeration"
        );
        let bytes = derived
            .postcondition
            .as_ref()
            .expect("per-byte obligations");
        assert_eq!(bytes.len(), 64);
        for (at, term) in bytes {
            use crate::arena::Node;
            let Node::Load8(memory, index) = crate::arena::gnode(*term) else {
                panic!("byte {at} must stay a direct input-byte equation");
            };
            assert_eq!(crate::arena::gsymbol_text(memory), "mem0");
            let expected_index = nat_add(
                &crate::arena::garena(),
                src(&crate::arena::garena()),
                crate::arena::gnat_lit(*at),
            );
            assert_eq!(
                index, expected_index,
                "byte {at} reads the matching input position"
            );
        }
    }

    /// Failure discipline: length-dependent output positions are a precise
    /// error in the first slice, never an approximation.
    #[test]
    fn length_dependent_positions_error_precisely() {
        let spec = spec_of(
            "length 0..=64\n\
             abi output-input-len\n\
             output[0] = input(0)\n\
             output[len] = trunc8(const32(0))\n",
        );
        let error = derive(&crate::arena::garena(), &spec)
            .err()
            .expect("length-dependent prefix rejected");
        assert!(error.contains("write prefix"), "{error}");
    }

    #[test]
    fn write_prefix_gaps_and_overlaps_are_precise_errors() {
        // The bounded spec semantics requires every byte of the physical
        // write prefix to have exactly one meaning.  Byte 1 below is
        // assigned, so the prefix is two bytes wide; byte 0 has no rule at
        // all.  Dropping that fact would certify a strictly weaker contract
        // than the spec the user wrote.
        let gap = spec_of(
            "length 0..=64
             abi output-input-len
             output[1] = input(1)
",
        );
        let error = derive(&crate::arena::garena(), &gap)
            .err()
            .expect("a write-prefix gap must reject derivation");
        assert!(error.contains("coverage"), "{error}");
        // An overlapping zero fill gives byte 0 two meanings; even when the
        // meanings happen to agree, the spec itself is ambiguous and invalid.
        let overlap = spec_of(
            "length 0..=64
             abi output-input-len
             output[0] = trunc8(const32(0))
             output[0..1] = zero
",
        );
        let error = derive(&crate::arena::garena(), &overlap)
            .err()
            .expect("an overlapping write-prefix rule must reject derivation");
        assert!(error.contains("overlap"), "{error}");
    }

    /// Integer-returning entries derive the input-len bindings, a single
    /// read-only input region, and the register postcondition - with no
    /// memory obligations at all.
    #[test]
    fn input_len_derivation_produces_register_postcondition() {
        let spec = spec_of(
            "length 0..=64
             abi input-len
             def sum = fold(i, 0, len, const32(0), add32(acc, zext32(input(i))))
             result u32 = sum
",
        );
        let derived = derive(&crate::arena::garena(), &spec).expect("input-len spec derives");
        assert_eq!(
            derived.bindings,
            vec![
                (6u8, crate::arena::gvar("n", Sort::Nat)),
                (7u8, crate::arena::gvar("src", Sort::Nat)),
            ]
        );
        assert_eq!(derived.regions.len(), 1);
        assert!(
            derived.regions[0]
                .permissions
                .permits(crate::region::Permissions::READ)
        );
        assert!(
            !derived.regions[0]
                .permissions
                .permits(crate::region::Permissions::WRITE)
        );
        assert!(derived.postcondition.is_none());
        assert!(derived.memory_postcondition.is_empty());
        // rax (0) carries the fold over the whole input range.
        assert_eq!(derived.register_postcondition.len(), 1);
        let (reg, term) = &derived.register_postcondition[0];
        assert_eq!(*reg, 0);
        let crate::arena::Node::Fold { recurrence, .. } = crate::arena::gnode(*term) else {
            panic!("register result must be the fold");
        };
        assert_eq!(crate::arena::gsymbol_text(recurrence), "sum32");
    }

    /// The range declaration output[0..len] = input is the canonical
    /// symbolic-length copy: it derives the same memory-prefix facts and
    /// regions as the enumeration shape, with no per-byte equations.
    #[test]
    fn copy_range_derives_memory_prefix_facts() {
        let spec = spec_of("length 0..=64\nabi output-input-len\noutput[0..len] = input\n");
        let derived = derive(&crate::arena::garena(), &spec).expect("copy-range spec derives");
        assert_eq!(derived.postcondition, None);
        assert_eq!(
            derived.memory_postcondition,
            crate::stage3::copy_memory_postcondition(&crate::arena::garena(),)
        );
        let (_, bindings, regions) = crate::stage3::copy_evidence(&crate::arena::garena());
        assert_eq!(derived.bindings, bindings);
        assert_eq!(derived.regions, regions);
    }

    /// Non-canonical copy ranges are precise errors, never approximations.
    #[test]
    fn offset_copy_range_is_a_precise_error() {
        let spec = spec_of("length 0..=64\nabi output-input-len\noutput[4..len] = input\n");
        let error = derive(&crate::arena::garena(), &spec)
            .err()
            .expect("offset copy rejected");
        assert!(error.contains("output[0..len]"), "{error}");
    }

    /// Bare iteration-variable uses do not translate under the domain
    /// shift, as the design documents.
    /// The nested-fold translation: a rowsum spec (sum of n rows of 4
    /// bytes) derives the two-level audit fold structure - the outer fold
    /// iterates rows with its spec variable name unshifted, the inner fold
    /// indexes memory through the shifted address `j`, and the inner range
    /// `4*k .. 4*k+4` references the outer row variable.  This is the
    /// user-level contract shape rowsum's proven audit machinery awaited.
    #[test]
    fn nested_rowsum_fold_derives_two_level_structure() {
        let spec = spec_of(
            "length 0..=16
abi input-len
def sum = fold(j, k*4, k*4+4, const32(0), add32(acc, zext32(input(j))))
def rowsum = fold(k, 0, len/4, const32(0), add32(acc, sum))
result u32 = rowsum
",
        );
        let derived = derive(&crate::arena::garena(), &spec).expect("rowsum spec derives");
        assert_eq!(derived.register_postcondition.len(), 1);
        let (_, term) = &derived.register_postcondition[0];
        // Structural shape assertions navigate the nodes directly - id
        // equality is exact under hash-consing.
        let crate::arena::Node::Fold {
            recurrence,
            step_var,
            step,
            low: outer_low,
            high: outer_high,
            ..
        } = crate::arena::gnode(*term)
        else {
            panic!("outer result is a fold");
        };
        assert_eq!(crate::arena::gsymbol_text(recurrence), "rowsum32");
        assert_eq!(crate::arena::gsymbol_text(step_var), "k");
        // The outer fold iterates rows: its range is the unshifted 0..n,
        // matching rowsum's proven audit machinery - the src shift belongs
        // only to memory-indexing folds.
        assert_eq!(
            outer_low,
            crate::arena::gnat_lit(0),
            "outer low is unshifted"
        );
        assert_eq!(
            outer_high,
            crate::arena::gnat_div(4, crate::arena::gvar("n", Sort::Nat)),
            "outer high is len/4 rows"
        );
        // The outer step is acc + inner-fold; the inner fold is the memory
        // indexing one with step variable j and recurrence sum32.
        let crate::arena::Node::BvAdd(_, inner) = crate::arena::gnode(step) else {
            panic!("outer step is an addition");
        };
        let crate::arena::Node::Fold {
            recurrence: inner_recurrence,
            step_var: inner_step_var,
            low,
            high,
            ..
        } = crate::arena::gnode(inner)
        else {
            panic!("inner operand is a fold");
        };
        assert_eq!(crate::arena::gsymbol_text(inner_recurrence), "sum32");
        assert_eq!(crate::arena::gsymbol_text(inner_step_var), "j");
        // Inner range: src + 4*k .. src + (4*k + 4), with k the outer
        // variable as an unshifted natural.
        let expected_low = crate::arena::gnat_add(
            crate::arena::gvar("src", Sort::Nat),
            crate::arena::gnat_scale(4, crate::arena::gvar("k", Sort::Nat)),
        );
        assert_eq!(low, expected_low, "inner low is src + 4k");
        let _ = high;
    }

    /// The output-input-previous-len ABI derives its bindings (rcx=len,
    /// rdx=previous, rsi=input, rdi=output - the machine.rs argument
    /// order), declares the previous region read-only at length n, and
    /// translates constant-position previous reads as prev-based loads.
    /// This is the up-filter migration's mechanical prerequisite slice.
    #[test]
    fn previous_len_abi_derives_bindings_region_and_reads() {
        let spec = spec_of(
            "length 0..=64
abi output-input-previous-len
output[0] = trunc8(add32(zext32(input(0)), zext32(previous(0))))
output[1..64] = preserve
",
        );
        let derived = derive(&crate::arena::garena(), &spec).expect("previous-len spec derives");
        // bindings: rcx=n, rdx=prev, rsi=src, rdi=dst
        assert_eq!(derived.bindings.len(), 4);
        assert!(
            derived
                .bindings
                .contains(&(1u8, crate::arena::gvar("n", Sort::Nat)))
        );
        assert!(
            derived
                .bindings
                .contains(&(2u8, crate::arena::gvar("prev", Sort::Nat)))
        );
        assert!(
            derived
                .bindings
                .contains(&(6u8, crate::arena::gvar("src", Sort::Nat)))
        );
        assert!(
            derived
                .bindings
                .contains(&(7u8, crate::arena::gvar("dst", Sort::Nat)))
        );
        // regions: input, previous (read-only, length n), output
        assert_eq!(derived.regions.len(), 3, "input+previous+output regions");
        let previous_region = &derived.regions[1];
        assert_eq!(previous_region.base, crate::arena::gvar("prev", Sort::Nat));
        assert_eq!(previous_region.length, crate::arena::gvar("n", Sort::Nat));
        // postcondition byte 0: trunc8(add32(zext32(input(0)), zext32(previous(0))))
        let bytes = derived.postcondition.expect("byte postconditions");
        assert_eq!(bytes.len(), 1);
        let (at, term) = &bytes[0];
        assert_eq!(*at, 0);
        let expected = crate::arena::gtrunc(
            Sort::Bv8,
            crate::arena::gbv_add(
                crate::arena::gzext(
                    Sort::Bv32,
                    crate::arena::gload8("mem0", crate::arena::gvar("src", Sort::Nat)),
                ),
                crate::arena::gzext(
                    Sort::Bv32,
                    crate::arena::gload8("mem0", crate::arena::gvar("prev", Sort::Nat)),
                ),
            ),
        );
        assert_eq!(*term, expected, "byte 0 is input(0)+previous(0) truncated");
    }

    #[test]
    fn bare_iter32_is_a_precise_error() {
        let spec = spec_of(
            "length 0..=64\n\
             abi output-input-len\n\
             def bad = fold(i, 0, len, const32(0), add32(acc, iter32))\n\
             output[0] = trunc8(bad)\n",
        );
        let error = derive(&crate::arena::garena(), &spec)
            .err()
            .expect("iter32 rejected");
        assert!(error.contains("iteration-variable"), "{error}");
    }

    #[test]
    fn strided_lane_fold_translation_is_faithful() {
        // bpp>1 lane spec shape: output[k] is the strided prefix sum of
        // inputs at stride bpp - positions k, k-bpp, k-2bpp... down to
        // the edge, which telescopes the output[k] = input[k] +
        // output[k-bpp] recurrence exactly, edge positions included.
        let spec_text = "length 0..=64
             abi output-input-len
             def lane = fold(m, 0, k / 4 + 1, const32(0), add32(acc, zext32(input(k - m * 4))))
             output[0..len] = map(k, trunc8(lane))";
        let spec = crate::spec::parse_spec(spec_text).expect("parse");
        let derived = crate::spec_audit::derive(&crate::arena::garena(), &spec)
            .expect("strided lane derives");
        let fact = derived.map_postcondition.first().expect("a map fact");
        let crate::arena::Node::Trunc(_, lane) = crate::arena::gnode(fact.expr) else {
            panic!("strided lane content must be the truncated lane fold");
        };
        let crate::arena::Node::Fold {
            low,
            high,
            step_var,
            step,
            ..
        } = crate::arena::gnode(lane)
        else {
            panic!("lane must be a fold");
        };
        // The stride count is a logical unit: the fold range stays in the
        // count domain [0, k/4 + 1) with NO src shift, and the iteration
        // variable keeps its spec name.  Shifting either would rewrite the
        // scaled index arithmetic to a different value - the fidelity bug
        // this test pins against.
        assert_eq!(low, crate::arena::gnat_lit(0), "count-domain lower bound");
        assert_eq!(
            crate::arena::gsymbol_text(step_var),
            "m",
            "logical count keeps its spec name"
        );
        let high_debug = crate::arena_logic::gdebug_render(high);
        assert!(
            high_debug.contains("NatDiv"),
            "high bound carries the stride count, got {high_debug}"
        );
        assert!(
            !high_debug.contains("src"),
            "high bound must NOT be src-shifted, got {high_debug}"
        );
        // The memory read sits at src + (k - 4*m) with m the unshifted
        // count - the exact strided telescoping position.
        let step_debug = crate::arena_logic::gdebug_render(step);
        assert!(
            step_debug.contains("NatScale(4, Var(\"m\""),
            "scaled count in the read index, got {step_debug}"
        );
        assert!(step_debug.contains("Load8"), "the step reads input memory");
    }

    #[test]
    fn affine_index_fold_translation_is_faithful() {
        let spec_text = "length 0..=64
             abi input-len
             def a = fold(i, 0, len, const32(0), add32(acc, zext32(input(i + 7))))
             result u32 = a";
        let spec = crate::spec::parse_spec(spec_text).expect("parse");
        let derived =
            crate::spec_audit::derive(&crate::arena::garena(), &spec).expect("affine fold derives");
        let (_, term) = derived
            .register_postcondition
            .first()
            .expect("a register fact");
        let crate::arena::Node::Fold {
            low,
            step_var,
            step,
            ..
        } = crate::arena::gnode(*term)
        else {
            panic!("result must be the fold");
        };
        // A fold whose variable reaches memory only inside composite
        // arithmetic iterates logical units: no src shift on the range,
        // the variable keeps its spec name, and the read address is
        // exactly src + i + 7 - position (i+7) at its honest byte address.
        // The memory-indexing shift would rewrite the interior arithmetic
        // to src + (j + 7) with j = src + i - off by an entire src.
        assert_eq!(low, crate::arena::gnat_lit(0), "unshifted count domain");
        assert_eq!(
            crate::arena::gsymbol_text(step_var),
            "i",
            "logical variable keeps its spec name"
        );
        let step_debug = crate::arena_logic::gdebug_render(step);
        assert!(
            step_debug.contains("NatLit(7"),
            "the +7 offset survives, got {step_debug}"
        );
        let src_count = step_debug.matches("src").count();
        assert_eq!(
            src_count, 1,
            "exactly one src in the honest address, got {step_debug}"
        );
    }

    #[test]
    fn edge_forward_strided_translation_is_faithful() {
        // Edge-forward strided lane: positions edge, edge+4, ..., k where
        // edge = k - 4*(k/4).  One-step unfold at the upper end peels
        // input(k) itself - exactly the machine recurrence direction
        // output[k] = input[k] + output[k-4].
        let spec_text = "length 0..=64
             abi output-input-len
             def lane = fold(m, 0, k / 4 + 1, const32(0), add32(acc, zext32(input(k - (k / 4) * 4 + m * 4))))
             output[0..len] = map(k, trunc8(lane))";
        let spec = crate::spec::parse_spec(spec_text).expect("edge-forward parses");
        let derived = crate::spec_audit::derive(&crate::arena::garena(), &spec)
            .expect("edge-forward derives");
        let fact = derived.map_postcondition.first().expect("a map fact");
        let crate::arena::Node::Trunc(_, lane) = crate::arena::gnode(fact.expr) else {
            panic!("lane content must be truncated");
        };
        let crate::arena::Node::Fold { high, step, .. } = crate::arena::gnode(lane) else {
            panic!("lane must be a fold");
        };
        // The stride count domain [0, k/4 + 1) is unshifted and the read
        // address is src + (k - 4*(k/4)) + 4*m: the edge position plus the
        // forward stride.  The last iteration m = k/4 reads exactly
        // position k - the one-step unfold peels input(k) itself, which is
        // the machine recurrence direction output[k] = input[k] +
        // output[k-4].  The backward-indexed shape would unfold at the
        // edge end instead, forcing re-association through the sum.
        let step_debug = crate::arena_logic::gdebug_render(step);
        assert!(
            step_debug.contains("NatDiv(4, Var(\"k\""),
            "the edge computation survives, got {step_debug}"
        );
        assert!(
            step_debug.contains("NatScale(4, Var(\"m\""),
            "the forward stride survives, got {step_debug}"
        );
        let high_debug = crate::arena_logic::gdebug_render(high);
        assert!(
            !high_debug.contains("src"),
            "count domain unshifted, got {high_debug}"
        );
    }

    #[test]
    fn unsigned_select_derivation_enters_audit_terms() {
        let spec = crate::spec::parse_spec(
            "length 1..=1
             abi output-input-len
             output[0] = trunc8(select32(ule32(zext32(input(0)), const32(7)), const32(1), const32(0)))",
        )
        .expect("spec parses");
        let derived = derive(&crate::arena::garena(), &spec).expect("unsigned select derives");
        let bytes = derived.postcondition.expect("byte postcondition");
        let debug = crate::arena_logic::gdebug_render(bytes[0].1);
        assert!(debug.contains("BvSelect"), "{debug}");
        assert!(debug.contains("BvUle"), "{debug}");
    }

    #[test]
    fn nontrivial_length_domain_enters_derived_contract() {
        let spec = crate::spec::parse_spec(
            "length 4..=64
             abi output-input-len
             def lane = fold(m, 0, k / 4 + 1, const32(0), add32(acc, zext32(input(k - (k / 4) * 4 + m * 4))))
             output[0..len] = map(k, trunc8(lane))",
        )
        .expect("spec parses");
        let derived = derive(&crate::arena::garena(), &spec).expect("strided lane derives");
        let domain = derived
            .length_domain
            .expect("peeled lane domain is contract data");
        assert_eq!(domain.min_len, 4);
        assert_eq!(domain.max_len, 64);
        assert_eq!(domain.len_step, 1);
        assert_eq!(domain.length, crate::arena::gvar("n", Sort::Nat));
    }
}
