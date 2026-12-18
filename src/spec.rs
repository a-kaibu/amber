//! User-defined contract specifications.
//!
//! A spec is the declarative meaning of a contract: for every concrete input
//! length in the declared domain and every output byte index it lowers to the
//! same canonical `Bv` expression family that the hand-written verifiers in
//! `bits.rs` construct.  The evidence checker is unchanged: it compares the
//! artifact's actual symbolic output against these expressions structurally.
//!
//! Design constraints carried over from the engine:
//!
//! 1. Finiteness: evaluation happens at concrete lengths only; folds have
//!    declaratively visible bounds and unroll into finite DAGs.
//! 2. No user-defined recursion: bounded folds are the only iteration.
//! 3. Canonical DAGs: lowering uses the exact `Bv` constructors, so constant
//!    folding, operand ordering, and node sharing match the machine model.
//! 4. Exact output discipline: every byte of the physical output region must
//!    be assigned by an expression, zero-filled, or explicitly preserved.

use crate::bits::Bv;
use crate::common::CAP;
use crate::machine::Region;
use std::collections::BTreeMap;

#[derive(Debug, Clone, Eq, PartialEq)]
pub enum Index {
    Const(i64),
    Len,
    Loop(String),
    Add(Box<Index>, Box<Index>),
    Sub(Box<Index>, Box<Index>),
    Mul(Box<Index>, i64),
    Div(Box<Index>, i64),
}

/// The len multiplier of a canonical copy range's high index: Len is 1,
/// Mul(Len, k) with positive k is k, everything else is outside the copy
/// translation slice.  Shared by the audit contract derivation (which
/// sizes the memory fact and both regions by it) and the compile-time
/// contract check (which sizes the required region footprint by it) -
/// the two consumers must agree byte for byte, so the extraction lives
/// here beside the grammar rather than in either consumer.
pub fn copy_high_factor(high: &Index) -> Option<u64> {
    match high {
        Index::Len => Some(1),
        Index::Mul(base, k) if matches!(base.as_ref(), Index::Len) && *k > 0 => Some(*k as u64),
        _ => None,
    }
}

impl Index {
    /// Arithmetic evaluation without the byte-addressability range check.
    /// Fold bounds use this: a length-dependent upper bound may legitimately
    /// evaluate negative at lengths where the guarded branch is dead, which
    /// simply means an empty fold.  Byte positions themselves still go
    /// through the strict `eval`.
    fn eval_raw(&self, len: usize, loops: &BTreeMap<String, i64>) -> Result<i64, String> {
        let value: i64 = match self {
            Self::Const(value) => *value,
            Self::Len => len as i64,
            Self::Loop(name) => loops
                .get(name)
                .copied()
                .ok_or_else(|| format!("unbound loop variable {name}"))?,
            Self::Add(left, right) => left
                .eval_raw(len, loops)?
                .checked_add(right.eval_raw(len, loops)?)
                .ok_or_else(|| "index addition overflows the checked i64 fragment".to_string())?,
            Self::Sub(left, right) => left
                .eval_raw(len, loops)?
                .checked_sub(right.eval_raw(len, loops)?)
                .ok_or_else(|| {
                    "index subtraction overflows the checked i64 fragment".to_string()
                })?,
            Self::Mul(base, scale) => base
                .eval_raw(len, loops)?
                .checked_mul(*scale)
                .ok_or_else(|| "index scaling overflows the checked i64 fragment".to_string())?,
            Self::Div(base, scale) => base
                .eval_raw(len, loops)?
                .checked_div_euclid(*scale)
                .ok_or_else(|| "index division is outside the checked i64 fragment".to_string())?,
        };
        Ok(value)
    }

    pub fn eval(&self, len: usize, loops: &BTreeMap<String, i64>) -> Result<usize, String> {
        let value: i64 = self.eval_raw(len, loops)?;
        if value < 0 || value > CAP as i64 {
            return Err(format!("index {value} outside the byte-addressable model"));
        }
        Ok(value as usize)
    }

    /// Resolve every occurrence of the named loop variable to a constant.
    fn bind(&self, variable: &str, value: i64) -> Index {
        match self {
            Index::Loop(name) if name == variable => Index::Const(value),
            Index::Add(left, right) => Index::Add(
                Box::new(left.bind(variable, value)),
                Box::new(right.bind(variable, value)),
            ),
            Index::Sub(left, right) => Index::Sub(
                Box::new(left.bind(variable, value)),
                Box::new(right.bind(variable, value)),
            ),
            Index::Mul(base, scale) => Index::Mul(Box::new(base.bind(variable, value)), *scale),
            Index::Div(base, scale) => Index::Div(Box::new(base.bind(variable, value)), *scale),
            other => other.clone(),
        }
    }
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub enum Expr {
    Const32(u32),
    Const8(u8),
    Len32,
    Input(Index),
    Previous(Index),
    InitialOutput(Index),
    State(String),
    Zext32(Box<Expr>),
    Trunc8(Box<Expr>),
    Shr32(Box<Expr>, u32),
    Shr32One(Box<Expr>),
    Shl32(Box<Expr>, u32),
    Add32(Box<Expr>, Box<Expr>),
    Sub32(Box<Expr>, Box<Expr>),
    Absdiff32(Box<Expr>, Box<Expr>),
    Xor32(Box<Expr>, Box<Expr>),
    And32(Box<Expr>, u32),
    Ult32(Box<Expr>, Box<Expr>),
    Ule32(Box<Expr>, Box<Expr>),
    Select32(Box<Expr>, Box<Expr>, Box<Expr>),
    Signbit32(Box<Expr>),
    Nonzero32(Box<Expr>),
    Fold {
        variable: String,
        low: Index,
        high: Index,
        init: Box<Expr>,
        step: Box<Expr>,
    },
    Acc,
    /// Value of the innermost fold iteration variable.  Only meaningful
    /// inside a fold step: binding replaces it with the concrete constant
    /// for the iteration, so lowering never observes it.
    Iter32,
    Ref(String),
    /// Fixed-count iteration with `acc` rebound each round: lowers to
    /// `body` applied `count` times starting from `init`, sharing the DAG
    /// across rounds instead of multiplying the source text.
    Repeat32(u32, Box<Expr>, Box<Expr>),
}

impl Expr {
    /// Expand definition references ahead of loop-variable binding: a fold
    /// step may reference shared definitions, and the iteration variable is
    /// only meaningful once those bodies are part of the step expression
    /// itself.  Expansion is depth-bounded as a guard against cycles.
    fn inline_refs(
        &self,
        definitions: &BTreeMap<String, Expr>,
        depth: usize,
    ) -> Result<Expr, String> {
        if depth > 32 {
            return Err("definition expansion exceeds the depth bound".into());
        }
        let recur = |inner: &Expr| inner.inline_refs(definitions, depth);
        Ok(match self {
            Self::Ref(name) => definitions
                .get(name)
                .ok_or_else(|| format!("unknown definition reference {name}"))?
                .inline_refs(definitions, depth + 1)?,
            Self::Const32(value) => Self::Const32(*value),
            Self::Const8(value) => Self::Const8(*value),
            Self::Len32 => Self::Len32,
            Self::Input(index) => Self::Input(index.clone()),
            Self::Previous(index) => Self::Previous(index.clone()),
            Self::InitialOutput(index) => Self::InitialOutput(index.clone()),
            Self::State(field) => Self::State(field.clone()),
            Self::Acc => Self::Acc,
            Self::Iter32 => Self::Iter32,
            Self::Repeat32(count, init, body) => {
                Self::Repeat32(*count, Box::new(recur(init)?), Box::new(recur(body)?))
            }
            Self::Zext32(inner) => Self::Zext32(Box::new(recur(inner)?)),
            Self::Trunc8(inner) => Self::Trunc8(Box::new(recur(inner)?)),
            Self::Shr32(inner, count) => Self::Shr32(Box::new(recur(inner)?), *count),
            Self::Shr32One(inner) => Self::Shr32One(Box::new(recur(inner)?)),
            Self::Shl32(inner, count) => Self::Shl32(Box::new(recur(inner)?), *count),
            Self::Add32(l, r) => Self::Add32(Box::new(recur(l)?), Box::new(recur(r)?)),
            Self::Sub32(l, r) => Self::Sub32(Box::new(recur(l)?), Box::new(recur(r)?)),
            Self::Absdiff32(l, r) => Self::Absdiff32(Box::new(recur(l)?), Box::new(recur(r)?)),
            Self::Xor32(l, r) => Self::Xor32(Box::new(recur(l)?), Box::new(recur(r)?)),
            Self::And32(inner, mask) => Self::And32(Box::new(recur(inner)?), *mask),
            Self::Ult32(l, r) => Self::Ult32(Box::new(recur(l)?), Box::new(recur(r)?)),
            Self::Ule32(l, r) => Self::Ule32(Box::new(recur(l)?), Box::new(recur(r)?)),
            Self::Select32(c, t, o) => Self::Select32(
                Box::new(recur(c)?),
                Box::new(recur(t)?),
                Box::new(recur(o)?),
            ),
            Self::Signbit32(inner) => Self::Signbit32(Box::new(recur(inner)?)),
            Self::Nonzero32(inner) => Self::Nonzero32(Box::new(recur(inner)?)),
            Self::Fold {
                variable,
                low,
                high,
                init,
                step,
            } => Self::Fold {
                variable: variable.clone(),
                low: low.clone(),
                high: high.clone(),
                init: Box::new(init.inline_refs(definitions, depth)?),
                step: Box::new(step.inline_refs(definitions, depth)?),
            },
        })
    }

    /// Resolve every occurrence of the named loop variable inside indices.
    fn bind(&self, variable: &str, value: i64) -> Expr {
        self.bind_scoped(variable, value, true)
    }

    /// Bind the named loop variable to a concrete iteration value.  Named
    /// index variables reach into differently-named nested folds, because an
    /// inner fold body may legitimately reference the outer variable by
    /// name.  `iter32` is different: it always denotes the iteration of the
    /// innermost enclosing fold, so once the substitution crosses into a
    /// nested fold's step the innermost binding no longer belongs to this
    /// fold and `substitute_iter` stays false for everything underneath.
    /// Nested fold bounds and initial values evaluate in the enclosing
    /// scope, so the substitution crosses those with its meaning unchanged.
    fn bind_scoped(&self, variable: &str, value: i64, substitute_iter: bool) -> Expr {
        let recur = |inner: &Expr| inner.bind_scoped(variable, value, substitute_iter);
        match self {
            Self::Len32 => Self::Len32,
            Self::Input(index) => Self::Input(index.bind(variable, value)),
            Self::Previous(index) => Self::Previous(index.bind(variable, value)),
            Self::InitialOutput(index) => Self::InitialOutput(index.bind(variable, value)),
            Self::State(field) => Self::State(field.clone()),
            Self::Zext32(inner) => Self::Zext32(Box::new(recur(inner))),
            Self::Trunc8(inner) => Self::Trunc8(Box::new(recur(inner))),
            Self::Shr32(inner, count) => Self::Shr32(Box::new(recur(inner)), *count),
            Self::Shr32One(inner) => Self::Shr32One(Box::new(recur(inner))),
            Self::Shl32(inner, count) => Self::Shl32(Box::new(recur(inner)), *count),
            Self::Add32(l, r) => Self::Add32(Box::new(recur(l)), Box::new(recur(r))),
            Self::Sub32(l, r) => Self::Sub32(Box::new(recur(l)), Box::new(recur(r))),
            Self::Absdiff32(l, r) => Self::Absdiff32(Box::new(recur(l)), Box::new(recur(r))),
            Self::Xor32(l, r) => Self::Xor32(Box::new(recur(l)), Box::new(recur(r))),
            Self::And32(inner, mask) => Self::And32(Box::new(recur(inner)), *mask),
            Self::Ult32(l, r) => Self::Ult32(Box::new(recur(l)), Box::new(recur(r))),
            Self::Ule32(l, r) => Self::Ule32(Box::new(recur(l)), Box::new(recur(r))),
            Self::Select32(c, t, o) => {
                Self::Select32(Box::new(recur(c)), Box::new(recur(t)), Box::new(recur(o)))
            }
            Self::Signbit32(inner) => Self::Signbit32(Box::new(recur(inner))),
            Self::Nonzero32(inner) => Self::Nonzero32(Box::new(recur(inner))),
            Self::Fold {
                variable: inner_variable,
                low,
                high,
                init,
                step,
            } => Self::Fold {
                variable: inner_variable.clone(),
                low: low.bind(variable, value),
                high: high.bind(variable, value),
                init: Box::new(recur(init)),
                step: Box::new(if inner_variable == variable {
                    // The inner fold shadows the outer variable.
                    (**step).clone()
                } else {
                    // Inside the inner step `iter32` belongs to the inner
                    // fold, while the named outer variable may still occur
                    // in index positions.
                    step.bind_scoped(variable, value, false)
                }),
            },
            Self::Iter32 => {
                if substitute_iter {
                    Self::Const32(value as u32)
                } else {
                    Self::Iter32
                }
            }
            Self::Repeat32(count, init, body) => Self::Repeat32(
                *count,
                Box::new(init.bind(variable, value)),
                Box::new(body.bind(variable, value)),
            ),
            other => other.clone(),
        }
    }
}

#[derive(Debug, Clone, Eq, PartialEq)]
pub(crate) enum OutputRule {
    /// An expression assigned to the byte selected by the index. The index
    /// may mention `len` but no loop variables.
    Expr(Index, Expr),
    /// Bytes `low..high` copy the input byte at the same position:
    /// `output[k] = input(k)` for every k in the half-open range.
    /// The bounds may mention `len` — the symbolic-length copy shape that
    /// per-byte enumeration cannot express.
    Copy(Index, Index),
    /// Bytes `low..high` map positionally: `output[k] = expr` for every k
    /// in the half-open range, where expr may read `input(k)` and
    /// `previous(k)` at the position variable.  This is the ranged-map
    /// shape the PNG up-filter reconstruction takes — the per-position
    /// guarded equations compile into it, never the other way round.
    /// The bounds may mention len exactly like Copy.
    Map(Index, Index, String, Expr),
    /// Bytes `low..high` are the constant zero.
    Zero(i64, i64),
    /// Bytes `low..high` must retain their initial physical contents.
    Preserve(i64, i64),
}

#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum Abi {
    /// (output, input, len) in the SysV or core Wasm argument order.
    OutputInputLen,
    /// (output, input, previous, len).
    OutputInputPreviousLen,
    /// (input, len) with the result returned in eax: the integer-returning
    /// shape, declared with a `result u32` spec statement.
    InputLen,
}

#[derive(Debug, Clone)]
pub struct Spec {
    pub min_len: usize,
    pub max_len: usize,
    pub len_step: usize,
    pub abi: Abi,
    pub layout: BTreeMap<String, usize>,
    /// Input bytes beyond the length parameter: the readable input region is
    /// `len + input_slack` bytes, so streams whose envelope or trailer sits
    /// outside the counted payload can declare their true shape.
    pub input_slack: usize,
    definitions: BTreeMap<String, Expr>,
    outputs: Vec<OutputRule>,
    /// Integer result expression for `abi input-len` entries: at exit eax
    /// holds this value.  None for memory-output shapes.
    result: Option<Expr>,
    /// Scratch arena declaration: a read-write region of `scratch` bytes
    /// immediately following the input region `[input, input+len)`.  Chain
    /// compositions stage intermediate results there; the region is part
    /// of the contract footprint, so callers provide the whole arena.
    scratch: Option<Index>,
}

impl Spec {
    /// The approved output write prefix at a concrete length: one past the
    /// highest index any output equation writes.  Positions at or beyond it
    /// must be preserved, so artifact writes there are architectural
    /// violations.  Length-dependent indices evaluate at the given length.
    pub fn write_prefix(&self, len: usize) -> usize {
        let mut prefix = 0;
        for rule in &self.outputs {
            match rule {
                OutputRule::Expr(index, _) => {
                    if let Ok(at) = index.eval(len, &BTreeMap::new()) {
                        prefix = prefix.max(at + 1);
                    }
                }
                OutputRule::Copy(_, high) | OutputRule::Map(_, high, _, _) => {
                    if let Ok(hi) = high.eval(len, &BTreeMap::new()) {
                        prefix = prefix.max(hi);
                    }
                }
                OutputRule::Zero(_, high) | OutputRule::Preserve(_, high) => {
                    // Zero writes are approved writes; preservation is not.
                    if matches!(rule, OutputRule::Zero(..)) {
                        prefix = prefix.max(*high as usize);
                    }
                }
            }
        }
        prefix
    }

    pub(crate) fn output_rules(&self) -> &[OutputRule] {
        &self.outputs
    }

    /// The declared integer result expression, if any.
    /// The declared scratch arena size expression, when present.
    pub fn scratch(&self) -> Option<&Index> {
        self.scratch.as_ref()
    }

    pub fn result_expr(&self) -> Option<&Expr> {
        self.result.as_ref()
    }

    /// The result value lowered at one concrete length: the bounded
    /// comparison expects this bitvector in eax at exit.
    pub fn result_at(&self, len: usize) -> Result<Option<Bv>, String> {
        match &self.result {
            Some(expr) => Ok(Some(self.lower(expr, len, None)?)),
            None => Ok(None),
        }
    }

    pub(crate) fn definition(&self, name: &str) -> Option<&Expr> {
        self.definitions.get(name)
    }

    pub fn lengths(&self) -> impl Iterator<Item = usize> + '_ {
        let (min, max, step) = (self.min_len, self.max_len, self.len_step.max(1));
        (min..=max).filter(move |n| (n - min) % step == 0)
    }

    /// The canonical expected expression for output byte `at` at input length
    /// `len`. Every byte of the physical output region is covered: either an
    /// assigned expression, a zero fill, or the preservation atom.
    pub fn output(&self, len: usize, at: usize) -> Result<Bv, String> {
        if at >= CAP {
            return Err(format!("output byte {at} outside the model capacity"));
        }
        let mut matched = None;
        for rule in &self.outputs {
            let applies = match rule {
                OutputRule::Expr(index, _) => index.eval(len, &BTreeMap::new())? == at,
                OutputRule::Copy(low, high) | OutputRule::Map(low, high, _, _) => {
                    let empty = BTreeMap::new();
                    (low.eval(len, &empty)?..high.eval(len, &empty)?).contains(&at)
                }
                OutputRule::Zero(low, high) | OutputRule::Preserve(low, high) => {
                    (*low..*high).contains(&(at as i64))
                }
            };
            if applies {
                if matched.is_some() {
                    return Err(format!("output byte {at} assigned by two rules"));
                }
                matched = Some(rule);
            }
        }
        match matched {
            Some(OutputRule::Expr(_, expr)) => {
                let lowered = self.lower(expr, len, None)?;
                if lowered.width() != 8 {
                    return Err(format!(
                        "output byte {at} expression has width {}, expected 8",
                        lowered.width()
                    ));
                }
                Ok(lowered)
            }
            Some(OutputRule::Copy(_, _)) => Ok(Bv::atom8(Region::Input, at)),
            Some(OutputRule::Map(_, _, variable, expr)) => {
                // Positionally bind the map variable exactly like a fold
                // binds its iteration variable: textual substitution of
                // the concrete position before lowering.  Definition
                // references expand ahead of the binding exactly as in
                // fold-step lowering - a positional content expression may
                // name a shared def whose body mentions the position
                // variable (the lane fold of the sub filter is the shape),
                // and the substitution is meaningful only once that body
                // is part of the expression itself.
                let expanded = expr.inline_refs(&self.definitions, 0)?;
                let bound = expanded.bind(variable, at as i64);
                let lowered = self.lower(&bound, len, None)?;
                if lowered.width() != 8 {
                    return Err(format!(
                        "output byte {at} map expression has width {}, expected 8",
                        lowered.width()
                    ));
                }
                Ok(lowered)
            }
            Some(OutputRule::Zero(_, _)) => Ok(Bv::const8(0)),
            Some(OutputRule::Preserve(_, _)) => Ok(Bv::atom8(Region::Output, at)),
            None => Err(format!(
                "output byte {at} has no assignment, zero fill, or preservation rule"
            )),
        }
    }

    /// Lower an expression to the canonical DAG at one concrete length,
    /// inlining definition references and unrolling bounded folds.  `acc` is
    /// the already-lowered accumulator while a fold step is being lowered.
    fn lower(&self, expr: &Expr, len: usize, acc: Option<&Bv>) -> Result<Bv, String> {
        match expr {
            Expr::Const32(value) => Ok(Bv::const32(*value)),
            Expr::Const8(value) => Ok(Bv::const8(*value)),
            Expr::Len32 => Ok(Bv::const32(len as u32)),
            Expr::Input(index) => {
                let at = index.eval(len, &BTreeMap::new())?;
                Ok(Bv::atom8(Region::Input, at))
            }
            Expr::Previous(index) => {
                let at = index.eval(len, &BTreeMap::new())?;
                Ok(Bv::atom8(Region::Previous, at))
            }
            Expr::InitialOutput(index) => {
                let at = index.eval(len, &BTreeMap::new())?;
                Ok(Bv::atom8(Region::Output, at))
            }
            Expr::State(field) => {
                let at = self
                    .layout
                    .get(field)
                    .copied()
                    .ok_or_else(|| format!("unknown state field {field}"))?;
                Ok(Bv::atom8(Region::Output, at))
            }
            Expr::Iter32 => Err("iter32 outside a fold step".into()),
            Expr::Repeat32(count, init, body) => {
                let mut value = self.lower(init, len, acc)?;
                for _ in 0..*count {
                    value = self.lower(body, len, Some(&value))?;
                }
                Ok(value)
            }
            Expr::Acc => acc
                .cloned()
                .ok_or_else(|| "accumulator reference outside its fold".to_string()),
            Expr::Ref(name) => {
                let definition = self
                    .definitions
                    .get(name)
                    .ok_or_else(|| format!("unknown definition reference {name}"))?;
                self.lower(&definition.clone(), len, acc)
            }
            Expr::Fold {
                variable,
                low,
                high,
                init,
                step,
            } => {
                let lo = low.eval_raw(len, &BTreeMap::new())?.max(0);
                let hi = high.eval_raw(len, &BTreeMap::new())?;
                if hi < lo {
                    if hi < 0 || high.eval_raw(len, &BTreeMap::new())? < 0 {
                        // a length-dependent bound may dip below zero at
                        // lengths where the surrounding branch is dead; the
                        // fold is empty there
                        let _ = hi;
                    } else {
                        return Err("fold upper bound below its lower bound".into());
                    }
                }
                let lo = lo as i64;
                let hi = hi.max(lo);
                let mut accumulator = self.lower(init, len, acc)?;
                if accumulator.width() != 32 {
                    return Err("fold accumulator must have width 32".into());
                }
                let expanded = step.inline_refs(&self.definitions, 0)?;
                for i in lo..hi {
                    let bound = expanded.bind(variable, i as i64);
                    let value = self.lower(&bound, len, Some(&accumulator))?;
                    if value.width() != 32 {
                        return Err("fold step must produce width 32".into());
                    }
                    accumulator = value;
                }
                Ok(accumulator)
            }
            Expr::Zext32(inner) => self
                .lower(inner, len, acc)?
                .zext32()
                .map_err(|e| e.to_string()),
            Expr::Trunc8(inner) => self
                .lower(inner, len, acc)?
                .trunc8()
                .map_err(|e| e.to_string()),
            Expr::Shr32(inner, count) => self
                .lower(inner, len, acc)?
                .shr32(*count)
                .map_err(|e| e.to_string()),
            Expr::Shl32(inner, count) => {
                let mut value = self.lower(inner, len, acc)?;
                for _ in 0..*count {
                    value = Bv::add32(&value, &value).map_err(|e| e.to_string())?;
                }
                Ok(value)
            }
            Expr::Shr32One(inner) => self
                .lower(inner, len, acc)?
                .shr32_one()
                .map_err(|e| e.to_string()),
            Expr::Add32(l, r) => Bv::add32(&self.lower(l, len, acc)?, &self.lower(r, len, acc)?)
                .map_err(|e| e.to_string()),
            Expr::Sub32(l, r) => Bv::sub32(&self.lower(l, len, acc)?, &self.lower(r, len, acc)?)
                .map_err(|e| e.to_string()),
            Expr::Absdiff32(l, r) => {
                Bv::absdiff32(&self.lower(l, len, acc)?, &self.lower(r, len, acc)?)
                    .map_err(|e| e.to_string())
            }
            Expr::Xor32(l, r) => Bv::xor32(&self.lower(l, len, acc)?, &self.lower(r, len, acc)?)
                .map_err(|e| e.to_string()),
            Expr::And32(inner, mask) => self
                .lower(inner, len, acc)?
                .and32_const(*mask)
                .map_err(|e| e.to_string()),
            Expr::Ult32(l, r) => Bv::ult32(&self.lower(l, len, acc)?, &self.lower(r, len, acc)?)
                .map_err(|e| e.to_string()),
            Expr::Ule32(l, r) => Bv::ule32(&self.lower(l, len, acc)?, &self.lower(r, len, acc)?)
                .map_err(|e| e.to_string()),
            Expr::Select32(c, t, o) => Bv::select32(
                &self.lower(c, len, acc)?,
                &self.lower(t, len, acc)?,
                &self.lower(o, len, acc)?,
            )
            .map_err(|e| e.to_string()),
            Expr::Signbit32(inner) => self
                .lower(inner, len, acc)?
                .signbit32()
                .map_err(|e| e.to_string()),
            Expr::Nonzero32(inner) => self
                .lower(inner, len, acc)?
                .nonzero32()
                .map_err(|e| e.to_string()),
        }
    }

    /// Direct mathematical evaluation of a spec expression, independent of
    /// the DAG lowering: fold iteration variables and accumulators live in
    /// an explicit environment stack rather than the substitution machinery
    /// used by `lower`, so comparing the two evaluations audits the binding
    /// logic itself.  `iter32` resolves to the innermost enclosing *fold*
    /// frame (a repeat32 round rebinds the accumulator but introduces no
    /// iteration variable), while `acc` resolves to the innermost frame of
    /// either kind.  Input bytes come from the supplied closure; previous
    /// bytes, initial output, and state fields have no concrete meaning in
    /// this fragment and are rejected.
    #[cfg(test)]
    pub(crate) fn eval_direct(
        &self,
        expr: &Expr,
        len: usize,
        input: &dyn Fn(usize) -> u32,
    ) -> Result<u32, String> {
        #[derive(Clone)]
        enum Frame {
            Fold(i64, u32),
            Repeat(u32),
        }
        fn eval(
            expr: &Expr,
            definitions: &BTreeMap<String, Expr>,
            len: usize,
            input: &dyn Fn(usize) -> u32,
            loops: &BTreeMap<String, i64>,
            frames: &[Frame],
        ) -> Result<u32, String> {
            let binary = |l: &Expr, r: &Expr, f: fn(u32, u32) -> u32| {
                Ok(f(
                    eval(l, definitions, len, input, loops, frames)?,
                    eval(r, definitions, len, input, loops, frames)?,
                ))
            };
            match expr {
                Expr::Const32(value) => Ok(*value),
                Expr::Const8(value) => Ok(*value as u32),
                Expr::Len32 => Ok(len as u32),
                Expr::Input(index) => Ok(input(index.eval(len, loops)?)),
                Expr::Previous(_) | Expr::InitialOutput(_) | Expr::State(_) => {
                    Err("direct evaluation covers input-based expressions only".into())
                }
                Expr::Zext32(inner) => eval(inner, definitions, len, input, loops, frames),
                Expr::Trunc8(inner) => {
                    Ok(eval(inner, definitions, len, input, loops, frames)? & 0xff)
                }
                Expr::Shr32(inner, count) => {
                    Ok(eval(inner, definitions, len, input, loops, frames)? >> count)
                }
                Expr::Shr32One(inner) => {
                    Ok(eval(inner, definitions, len, input, loops, frames)? >> 1)
                }
                Expr::Shl32(inner, count) => {
                    Ok(eval(inner, definitions, len, input, loops, frames)?.wrapping_shl(*count))
                }
                Expr::Add32(l, r) => binary(l, r, |a, b| a.wrapping_add(b)),
                Expr::Sub32(l, r) => binary(l, r, |a, b| a.wrapping_sub(b)),
                Expr::Absdiff32(l, r) => binary(l, r, |a, b| a.abs_diff(b)),
                Expr::Xor32(l, r) => binary(l, r, |a, b| a ^ b),
                Expr::And32(inner, mask) => {
                    Ok(eval(inner, definitions, len, input, loops, frames)? & mask)
                }
                Expr::Ult32(l, r) => binary(l, r, |a, b| (a < b) as u32),
                Expr::Ule32(l, r) => binary(l, r, |a, b| (a <= b) as u32),
                Expr::Select32(c, t, o) => {
                    if eval(c, definitions, len, input, loops, frames)? != 0 {
                        eval(t, definitions, len, input, loops, frames)
                    } else {
                        eval(o, definitions, len, input, loops, frames)
                    }
                }
                Expr::Signbit32(inner) => {
                    Ok((eval(inner, definitions, len, input, loops, frames)? >> 31) & 1)
                }
                Expr::Nonzero32(inner) => {
                    Ok((eval(inner, definitions, len, input, loops, frames)? != 0) as u32)
                }
                Expr::Iter32 => frames
                    .iter()
                    .rev()
                    .find_map(|frame| match frame {
                        Frame::Fold(i, _) => Some(*i as u32),
                        Frame::Repeat(_) => None,
                    })
                    .ok_or_else(|| "iter32 outside its fold".to_string()),
                Expr::Acc => frames
                    .iter()
                    .rev()
                    .find_map(|frame| match frame {
                        Frame::Fold(_, acc) | Frame::Repeat(acc) => Some(*acc),
                    })
                    .ok_or_else(|| "accumulator reference outside its fold".to_string()),
                Expr::Ref(name) => {
                    let definition = definitions
                        .get(name)
                        .ok_or_else(|| format!("unknown definition reference {name}"))?;
                    eval(&definition.clone(), definitions, len, input, loops, frames)
                }
                Expr::Fold {
                    variable,
                    low,
                    high,
                    init,
                    step,
                } => {
                    let lo = low.eval(len, loops)?.max(0) as i64;
                    let hi = high.eval_raw(len, loops)?.max(lo);
                    let mut accumulator = eval(init, definitions, len, input, loops, frames)?;
                    let mut frames = frames.to_vec();
                    for i in lo..hi {
                        let mut loops = loops.clone();
                        loops.insert(variable.clone(), i);
                        frames.push(Frame::Fold(i, accumulator));
                        accumulator = eval(step, definitions, len, input, &loops, &frames)?;
                        frames.pop();
                    }
                    Ok(accumulator)
                }
                Expr::Repeat32(count, init, body) => {
                    let mut accumulator = eval(init, definitions, len, input, loops, frames)?;
                    let mut frames = frames.to_vec();
                    for _ in 0..*count {
                        frames.push(Frame::Repeat(accumulator));
                        accumulator = eval(body, definitions, len, input, loops, &frames)?;
                        frames.pop();
                    }
                    Ok(accumulator)
                }
            }
        }
        eval(expr, &self.definitions, len, input, &BTreeMap::new(), &[])
    }
}

// ---------------------------------------------------------------------------
// Text syntax
// ---------------------------------------------------------------------------
//
// Inside a `contract <id> = spec { ... }` block the grammar is
//
//   statement := "length" INT ".." "=" INT ["step" INT]
//              | "abi" ("output-input-len" | "output-input-previous-len")
//              | "def" IDENT "=" expr
//              | "output" "[" index "]" "=" expr
//              | "output" "[" INT ".." INT "]" "=" ("preserve" | "zero")
//
//   expr     := INT | "const32" "(" INT ")" | "const8" "(" INT ")"
//              | "input" "(" index ")" | "previous" "(" index ")"
//              | "output0" "(" index ")"
//              | "zext32" "(" expr ")" | "trunc8" "(" expr ")"
//              | "shr32" "(" expr "," INT ")" | "shr32one" "(" expr ")"
//              | "add32" "(" expr "," expr ")" | "sub32" "(" expr "," expr ")" | "absdiff32" "(" expr "," expr ")"
//              | "xor32" "(" expr "," expr ")" | "and32" "(" expr "," INT ")"
//              | "ult32" "(" expr "," expr ")" | "ule32" "(" expr "," expr ")"
//              | "select32" "(" expr "," expr "," expr ")"
//              | "signbit32" "(" expr ")" | "nonzero32" "(" expr ")"
//              | "fold" "(" IDENT "," index "," index "," expr "," expr ")"
//              | "acc" | IDENT
//
//   index    := INT | "len" | IDENT | index "+" index | index "-" index
//              | index "*" INT | "(" index ")"
//
// A bare integer expression is a width-32 constant.  Expressions are total:
// every construct evaluates at every concrete length in the declared domain.
// Length ranges are inclusive (`..=`); output byte ranges are half-open
// (`..`), matching the physical buffer descriptions elsewhere in the system.

#[derive(Debug, Clone, PartialEq)]
enum Token {
    Ident(String),
    Number(i64),
    Open,
    Close,
    OpenBracket,
    CloseBracket,
    Comma,
    Assign,
    DotDot,
    DotDotEq,
    Plus,
    Minus,
    Star,
    Slash,
}

fn lex(text: &str) -> Result<Vec<Token>, String> {
    let mut tokens = Vec::new();
    let mut chars = text.chars().peekable();
    while let Some(&c) = chars.peek() {
        match c {
            c if c.is_whitespace() => {
                chars.next();
            }
            '#' => {
                for c in chars.by_ref() {
                    if c == '\n' {
                        break;
                    }
                }
            }
            '(' => {
                chars.next();
                tokens.push(Token::Open);
            }
            ')' => {
                chars.next();
                tokens.push(Token::Close);
            }
            '[' => {
                chars.next();
                tokens.push(Token::OpenBracket);
            }
            ']' => {
                chars.next();
                tokens.push(Token::CloseBracket);
            }
            ',' => {
                chars.next();
                tokens.push(Token::Comma);
            }
            '+' => {
                chars.next();
                tokens.push(Token::Plus);
            }
            '-' => {
                chars.next();
                tokens.push(Token::Minus);
            }
            '*' => {
                chars.next();
                tokens.push(Token::Star);
            }
            '/' => {
                chars.next();
                tokens.push(Token::Slash);
            }
            '=' => {
                chars.next();
                tokens.push(Token::Assign);
            }
            '.' => {
                chars.next();
                if chars.next() != Some('.') {
                    return Err("range operator is .. or ..=".into());
                }
                if chars.peek() == Some(&'=') {
                    chars.next();
                    tokens.push(Token::DotDotEq);
                } else {
                    tokens.push(Token::DotDot);
                }
            }
            c if c.is_ascii_digit() => {
                let mut text = String::new();
                text.push(chars.next().expect("digit"));
                if text == "0" && chars.peek() == Some(&'x') {
                    chars.next();
                    let mut hex = String::new();
                    while let Some(&h) = chars.peek() {
                        if h.is_ascii_hexdigit() {
                            hex.push(h);
                            chars.next();
                        } else {
                            break;
                        }
                    }
                    if hex.is_empty() {
                        return Err("0x must be followed by hex digits".into());
                    }
                    let value = i64::from_str_radix(&hex, 16)
                        .map_err(|_| "hex literal out of range".to_string())?;
                    tokens.push(Token::Number(value));
                    continue;
                }
                while let Some(&d) = chars.peek() {
                    if d.is_ascii_digit() {
                        text.push(d);
                        chars.next();
                    } else {
                        break;
                    }
                }
                let value: i64 = text
                    .parse()
                    .map_err(|_| "integer literal out of range".to_string())?;
                tokens.push(Token::Number(value));
            }
            c if c.is_ascii_alphabetic() || c == '_' => {
                let mut name = String::new();
                while let Some(&d) = chars.peek() {
                    if d.is_ascii_alphanumeric() || d == '_' || d == '-' {
                        name.push(d);
                        chars.next();
                    } else {
                        break;
                    }
                }
                tokens.push(Token::Ident(name));
            }
            other => return Err(format!("unexpected character {other:?}")),
        }
    }
    Ok(tokens)
}

struct Parser {
    tokens: Vec<Token>,
    at: usize,
}

impl Parser {
    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.at)
    }

    fn next(&mut self) -> Result<Token, String> {
        let token = self
            .tokens
            .get(self.at)
            .cloned()
            .ok_or_else(|| "unexpected end of specification".to_string())?;
        self.at += 1;
        Ok(token)
    }

    fn expect(&mut self, wanted: Token) -> Result<(), String> {
        let got = self.next()?;
        if got == wanted {
            Ok(())
        } else {
            Err(format!("expected {wanted:?}, found {got:?}"))
        }
    }

    fn ident(&mut self) -> Result<String, String> {
        match self.next()? {
            Token::Ident(name) => Ok(name),
            other => Err(format!("expected identifier, found {other:?}")),
        }
    }

    fn number(&mut self) -> Result<i64, String> {
        match self.next()? {
            Token::Number(value) => Ok(value),
            other => Err(format!("expected number, found {other:?}")),
        }
    }

    /// Parse an additive index expression.  Multiplication binds tighter and
    /// requires a constant scale so trip counts stay declaratively visible.
    fn index(&mut self) -> Result<Index, String> {
        let mut base = self.index_term()?;
        loop {
            match self.peek() {
                Some(Token::Plus) => {
                    self.next()?;
                    base = Index::Add(Box::new(base), Box::new(self.index_term()?));
                }
                Some(Token::Minus) => {
                    self.next()?;
                    base = Index::Sub(Box::new(base), Box::new(self.index_term()?));
                }
                _ => return Ok(base),
            }
        }
    }

    fn index_term(&mut self) -> Result<Index, String> {
        let base = match self.next()? {
            Token::Number(value) => Index::Const(value),
            Token::Ident(name) if name == "len" => Index::Len,
            Token::Ident(name) => Index::Loop(name),
            Token::Open => {
                let inner = self.index()?;
                self.expect(Token::Close)?;
                inner
            }
            other => return Err(format!("expected index expression, found {other:?}")),
        };
        if self.peek() == Some(&Token::Star) {
            self.next()?;
            let scale = self.number()?;
            if scale < 1 {
                return Err("index scaling must be a positive constant".into());
            }
            return Ok(Index::Mul(Box::new(base), scale));
        }
        if self.peek() == Some(&Token::Slash) {
            self.next()?;
            let scale = self.number()?;
            if scale < 1 {
                return Err("index division must be a positive constant".into());
            }
            return Ok(Index::Div(Box::new(base), scale));
        }
        Ok(base)
    }

    fn expr(&mut self) -> Result<Expr, String> {
        match self.next()? {
            Token::Number(value) => {
                if value < 0 || value > u32::MAX as i64 {
                    return Err("bare integer expressions must fit width 32".into());
                }
                Ok(Expr::Const32(value as u32))
            }
            Token::Ident(name) => {
                let unary =
                    |parser: &mut Self, make: fn(Box<Expr>) -> Expr| -> Result<Expr, String> {
                        parser.expect(Token::Open)?;
                        let inner = parser.expr()?;
                        parser.expect(Token::Close)?;
                        Ok(make(Box::new(inner)))
                    };
                let binary = |parser: &mut Self,
                              make: fn(Box<Expr>, Box<Expr>) -> Expr|
                 -> Result<Expr, String> {
                    parser.expect(Token::Open)?;
                    let left = parser.expr()?;
                    parser.expect(Token::Comma)?;
                    let right = parser.expr()?;
                    parser.expect(Token::Close)?;
                    Ok(make(Box::new(left), Box::new(right)))
                };
                match name.as_str() {
                    "len32" => Ok(Expr::Len32),
                    "const32" => {
                        self.expect(Token::Open)?;
                        let value = self.number()?;
                        self.expect(Token::Close)?;
                        if value < 0 || value > u32::MAX as i64 {
                            return Err("const32 literal outside width 32".into());
                        }
                        Ok(Expr::Const32(value as u32))
                    }
                    "const8" => {
                        self.expect(Token::Open)?;
                        let value = self.number()?;
                        self.expect(Token::Close)?;
                        if value < 0 || value > u8::MAX as i64 {
                            return Err("const8 literal outside width 8".into());
                        }
                        Ok(Expr::Const8(value as u8))
                    }
                    "input" => {
                        self.expect(Token::Open)?;
                        let index = self.index()?;
                        self.expect(Token::Close)?;
                        Ok(Expr::Input(index))
                    }
                    "previous" => {
                        self.expect(Token::Open)?;
                        let index = self.index()?;
                        self.expect(Token::Close)?;
                        Ok(Expr::Previous(index))
                    }
                    "output0" => {
                        self.expect(Token::Open)?;
                        let index = self.index()?;
                        self.expect(Token::Close)?;
                        Ok(Expr::InitialOutput(index))
                    }
                    "state" => {
                        self.expect(Token::Open)?;
                        let field = self.ident()?;
                        self.expect(Token::Close)?;
                        Ok(Expr::State(field))
                    }
                    "zext32" => unary(self, Expr::Zext32),
                    "trunc8" => unary(self, Expr::Trunc8),
                    "shr32one" => unary(self, Expr::Shr32One),
                    "signbit32" => unary(self, Expr::Signbit32),
                    "nonzero32" => unary(self, Expr::Nonzero32),
                    "shr32" => {
                        self.expect(Token::Open)?;
                        let inner = self.expr()?;
                        self.expect(Token::Comma)?;
                        let count = self.number()?;
                        self.expect(Token::Close)?;
                        if !(1..=31).contains(&count) {
                            return Err("shr32 count must be in 1..=31".into());
                        }
                        Ok(Expr::Shr32(Box::new(inner), count as u32))
                    }
                    "shl32" => {
                        self.expect(Token::Open)?;
                        let inner = self.expr()?;
                        self.expect(Token::Comma)?;
                        let count = self.number()?;
                        self.expect(Token::Close)?;
                        if !(1..=31).contains(&count) {
                            return Err("shl32 count must be in 1..=31".into());
                        }
                        Ok(Expr::Shl32(Box::new(inner), count as u32))
                    }
                    "and32" => {
                        self.expect(Token::Open)?;
                        let inner = self.expr()?;
                        self.expect(Token::Comma)?;
                        let mask = self.number()?;
                        self.expect(Token::Close)?;
                        if mask < 0 || mask > u32::MAX as i64 {
                            return Err("and32 mask outside width 32".into());
                        }
                        Ok(Expr::And32(Box::new(inner), mask as u32))
                    }
                    "repeat32" => {
                        self.expect(Token::Open)?;
                        let count = self.number()?;
                        if !(1..=64).contains(&count) {
                            return Err("repeat32 count must be in 1..=64".into());
                        }
                        self.expect(Token::Comma)?;
                        let init = self.expr()?;
                        self.expect(Token::Comma)?;
                        let body = self.expr()?;
                        self.expect(Token::Close)?;
                        Ok(Expr::Repeat32(count as u32, Box::new(init), Box::new(body)))
                    }
                    "add32" => binary(self, Expr::Add32),
                    "sub32" => binary(self, Expr::Sub32),
                    "absdiff32" => binary(self, Expr::Absdiff32),
                    "xor32" => binary(self, Expr::Xor32),
                    "ult32" => binary(self, Expr::Ult32),
                    "ule32" => binary(self, Expr::Ule32),
                    "select32" => {
                        self.expect(Token::Open)?;
                        let condition = self.expr()?;
                        self.expect(Token::Comma)?;
                        let then = self.expr()?;
                        self.expect(Token::Comma)?;
                        let otherwise = self.expr()?;
                        self.expect(Token::Close)?;
                        Ok(Expr::Select32(
                            Box::new(condition),
                            Box::new(then),
                            Box::new(otherwise),
                        ))
                    }
                    "fold" => {
                        self.expect(Token::Open)?;
                        let variable = self.ident()?;
                        self.expect(Token::Comma)?;
                        let low = self.index()?;
                        self.expect(Token::Comma)?;
                        let high = self.index()?;
                        self.expect(Token::Comma)?;
                        let init = self.expr()?;
                        self.expect(Token::Comma)?;
                        let step = self.expr()?;
                        self.expect(Token::Close)?;
                        Ok(Expr::Fold {
                            variable,
                            low,
                            high,
                            init: Box::new(init),
                            step: Box::new(step),
                        })
                    }
                    "acc" => Ok(Expr::Acc),
                    "iter32" => Ok(Expr::Iter32),
                    _ => Ok(Expr::Ref(name)),
                }
            }
            other => Err(format!("expected expression, found {other:?}")),
        }
    }
}

/// Parse the body of a `spec { ... }` contract block.
pub fn parse_spec(text: &str) -> Result<Spec, String> {
    let tokens = lex(text)?;
    let mut parser = Parser { tokens, at: 0 };
    let mut length = None;
    let mut abi = None;
    let mut scratch = None;
    let mut input_slack = None;
    let mut layout = BTreeMap::new();
    let mut definitions = BTreeMap::new();
    let mut outputs = Vec::new();
    let mut result = None;
    while parser.peek().is_some() {
        match parser.ident()?.as_str() {
            "length" => {
                if length.is_some() {
                    return Err("duplicate length declaration".into());
                }
                let min = parser.number()?;
                parser.expect(Token::DotDotEq)?;
                let max = parser.number()?;
                let mut step = 1i64;
                if let Some(Token::Ident(word)) = parser.peek() {
                    if word == "step" {
                        parser.next()?;
                        step = parser.number()?;
                    }
                }
                if min < 0 || max < min || max > CAP as i64 || step < 1 {
                    return Err(format!(
                        "length domain must satisfy 0 <= min <= max <= {CAP} with step >= 1"
                    ));
                }
                length = Some((min as usize, max as usize, step as usize));
            }
            "input" => {
                let word = parser.ident()?;
                if word != "slack" {
                    return Err(format!("unknown input declaration {word}"));
                }
                let slack = parser.number()?;
                if slack < 0 || slack > CAP as i64 {
                    return Err("input slack outside the byte-addressable model".into());
                }
                input_slack = Some(slack as usize);
            }
            "abi" => {
                if abi.is_some() {
                    return Err("duplicate abi declaration".into());
                }
                abi = Some(match parser.ident()?.as_str() {
                    "output-input-len" => Abi::OutputInputLen,
                    "output-input-previous-len" => Abi::OutputInputPreviousLen,
                    "input-len" => Abi::InputLen,
                    other => return Err(format!("unsupported abi shape {other}")),
                });
            }
            "state" => {
                // A layout field: state bytes live at user-chosen offsets in
                // the entry's state region.  v1 fields are byte sized; the
                // declaration fixes the representation the implementation
                // and the specification share, so neither side may tacitly
                // reinterpret the state bytes.
                let name = parser.ident()?;
                parser.expect(Token::Assign)?;
                let type_name = parser.ident()?;
                if type_name != "u8" {
                    return Err(format!(
                        "unsupported state field type {type_name}: only u8 fields are currently supported"
                    ));
                }
                if parser.ident()? != "at" {
                    return Err("state field declarations require `at`".into());
                }
                let offset = parser.number()?;
                if offset < 0 || offset >= CAP as i64 {
                    return Err(format!(
                        "state field {name} offset outside the model capacity"
                    ));
                }
                if layout.values().any(|seen| *seen == offset as usize) {
                    return Err(format!("state field {name} overlaps an earlier field"));
                }
                if layout.insert(name.clone(), offset as usize).is_some() {
                    return Err(format!("duplicate state field {name}"));
                }
            }
            "def" => {
                let name = parser.ident()?;
                parser.expect(Token::Assign)?;
                let expr = parser.expr()?;
                if definitions.insert(name.clone(), expr).is_some() {
                    return Err(format!("duplicate definition {name}"));
                }
            }
            "result" => {
                // `result u32 = expr`: the integer-returning declaration.
                // Only the 32-bit shape exists in this slice.
                if result.is_some() {
                    return Err("duplicate result declaration".into());
                }
                let width = parser.ident()?;
                if width != "u32" {
                    return Err(format!("unsupported result width {width}"));
                }
                parser.expect(Token::Assign)?;
                result = Some(parser.expr()?);
            }
            "scratch" => {
                if scratch.is_some() {
                    return Err("duplicate scratch declaration".into());
                }
                scratch = Some(parser.index()?);
            }
            "output" => {
                parser.expect(Token::OpenBracket)?;
                let first = parser.index()?;
                if parser.peek() == Some(&Token::DotDot) {
                    // Half-open byte range: fill, preservation, or the
                    // symbolic-length copy shape.  Copy bounds may mention
                    // len; fill and preservation stay constant-bounded.
                    parser.next()?;
                    let high_index = parser.index()?;
                    parser.expect(Token::CloseBracket)?;
                    parser.expect(Token::Assign)?;
                    match parser.ident()?.as_str() {
                        "input" => {
                            outputs.push(OutputRule::Copy(first, high_index));
                        }
                        "map" => {
                            // Ranged map: map(k, expr) binds the position
                            // variable k inside expr — the up-filter shape
                            // output[0..len] = map(k, trunc8(add32(...))).
                            parser.expect(Token::Open)?;
                            let variable = parser.ident()?;
                            if variable == "len" || variable == "acc" {
                                return Err(format!(
                                    "map variable {variable} collides with a reserved name"
                                ));
                            }
                            parser.expect(Token::Comma)?;
                            let expr = parser.expr()?;
                            parser.expect(Token::Close)?;
                            outputs.push(OutputRule::Map(first, high_index, variable, expr));
                        }
                        fill => {
                            let low = match first {
                                Index::Const(value) => value,
                                _ => return Err("range fills require constant bounds".into()),
                            };
                            let high = match high_index {
                                Index::Const(value) => value,
                                _ => return Err("range fills require constant bounds".into()),
                            };
                            if low < 0 || high <= low || high > CAP as i64 {
                                return Err(format!(
                                    "output range must satisfy 0 <= low < high <= {CAP}"
                                ));
                            }
                            outputs.push(match fill {
                                "preserve" => OutputRule::Preserve(low, high),
                                "zero" => OutputRule::Zero(low, high),
                                other => return Err(format!("unsupported range fill {other}")),
                            });
                        }
                    }
                } else {
                    parser.expect(Token::CloseBracket)?;
                    parser.expect(Token::Assign)?;
                    let expr = parser.expr()?;
                    outputs.push(OutputRule::Expr(first, expr));
                }
            }
            other => return Err(format!("unsupported spec statement {other}")),
        }
    }
    let (min_len, max_len, len_step) = length.ok_or("missing length declaration")?;
    let abi = abi.ok_or("missing abi declaration")?;
    if outputs.is_empty() && result.is_none() {
        return Err("spec assigns no output bytes and declares no result".into());
    }
    match (&result, abi) {
        (Some(_), Abi::InputLen) => {}
        (Some(_), _) => {
            return Err("result declarations require abi input-len".into());
        }
        (None, Abi::InputLen) => {
            return Err("abi input-len requires a result declaration".into());
        }
        (None, _) => {}
    }
    if result.is_some() && !outputs.is_empty() {
        return Err(
            "result-returning entries do not take output memory rules in this slice".into(),
        );
    }
    if scratch.is_some() && !matches!(abi, Abi::InputLen | Abi::OutputInputLen) {
        return Err(
            "scratch arena declarations are currently supported for input-carrying abi entries"
                .into(),
        );
    }
    if scratch.is_some() && input_slack.unwrap_or(0) > 0 {
        // The input region reads [src, src+len+slack) while the arena sits
        // at [src+len, src+len+scratch): positive slack overlaps the two,
        // and one byte cannot be both initialized read-only input and
        // uninitialized read-write scratch.  The audit's region-set
        // construction rejects the overlap downstream; refuse it here so
        // the declaration itself is meaningless nowhere.
        return Err(
            "input slack and the scratch arena overlap: both claim the bytes past len".into(),
        );
    }
    if scratch.is_some()
        && outputs.iter().any(|rule| {
            matches!(rule, OutputRule::Copy(_, high) if copy_high_factor(high).is_some_and(|k| k > 1))
        })
    {
        // A scaled copy consumes len*k input bytes, but the physical
        // scratch arena still begins at input+len.  For k > 1 that base is
        // inside the input extent, so the two contract regions overlap and
        // the audit's distinct-region separation premise disappears.  The
        // layout machinery has no shifted scratch-base representation yet;
        // reject the declaration rather than derive an inconsistent footprint.
        return Err(
            "scaled copy input and the scratch arena overlap: the arena begins at input+len".into(),
        );
    }
    Ok(Spec {
        min_len,
        max_len,
        len_step,
        abi,
        layout,
        input_slack: input_slack.unwrap_or(0),
        definitions,
        outputs,
        result,
        scratch,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn byte_sum_spec() -> Spec {
        // output[0..4] = little-endian wrapping-u32 sum of input[0..len);
        // output[4..64] preserved.
        let mut definitions = BTreeMap::new();
        definitions.insert(
            "sum".into(),
            Expr::Fold {
                variable: "i".into(),
                low: Index::Const(0),
                high: Index::Len,
                init: Box::new(Expr::Const32(0)),
                step: Box::new(Expr::Add32(
                    Box::new(Expr::Acc),
                    Box::new(Expr::Zext32(Box::new(Expr::Input(Index::Loop("i".into()))))),
                )),
            },
        );
        let shift = |amount: u32| {
            Expr::Trunc8(Box::new(if amount == 0 {
                Expr::Ref("sum".into())
            } else {
                Expr::Shr32(Box::new(Expr::Ref("sum".into())), amount)
            }))
        };
        Spec {
            min_len: 0,
            max_len: 64,
            len_step: 1,
            abi: Abi::OutputInputLen,
            layout: BTreeMap::new(),
            input_slack: 0,
            result: None,
            scratch: None,
            definitions,
            outputs: vec![
                OutputRule::Expr(Index::Const(0), shift(0)),
                OutputRule::Expr(Index::Const(1), shift(8)),
                OutputRule::Expr(Index::Const(2), shift(16)),
                OutputRule::Expr(Index::Const(3), shift(24)),
                OutputRule::Preserve(4, 64),
            ],
        }
    }

    #[test]
    fn byte_sum_lowers_and_evaluates() {
        let spec = byte_sum_spec();
        let input: Vec<u8> = (0..64).map(|i| (i * 3 + 1) as u8).collect();
        let output: Vec<u8> = (0..64).map(|i| 200u8.wrapping_add(i as u8)).collect();
        for len in [0usize, 1, 7, 64] {
            let sum: u32 = input[..len].iter().map(|&b| u32::from(b)).sum();
            for byte in 0..4 {
                let expr = spec.output(len, byte).expect("lowering succeeds");
                let value = expr.eval(&input, &[], &output).expect("all atoms in range");
                assert_eq!(
                    value as u8,
                    (sum >> (8 * byte)) as u8,
                    "len {len} byte {byte}"
                );
            }
            for byte in 4..64 {
                let expr = spec.output(len, byte).expect("preservation byte lowers");
                let value = expr.eval(&input, &[], &output).expect("atom in range");
                assert_eq!(value as u8, output[byte], "preserved byte {byte}");
            }
        }
    }

    #[test]
    fn empty_fold_is_the_constant_zero() {
        let spec = byte_sum_spec();
        let expr = spec.output(0, 0).expect("len zero lowers");
        assert_eq!(expr.constant_value(), Some(0));
    }

    #[test]
    fn byte_sum_write_prefix_is_four() {
        let text = "length 0..=64
abi output-input-len
def sum = fold(i, 0, len, const32(0), add32(acc, zext32(input(i))))
output[0] = trunc8(sum)
output[1] = trunc8(shr32(sum, 8))
output[2] = trunc8(shr32(sum, 16))
output[3] = trunc8(shr32(sum, 24))
output[4..64] = preserve
";
        let spec = parse_spec(text).expect("parse");
        assert_eq!(spec.write_prefix(8), 4);
        assert_eq!(spec.write_prefix(0), 4);
    }

    #[test]
    fn length_domain_iterates() {
        let spec = byte_sum_spec();
        assert_eq!(spec.lengths().count(), 65);
    }

    #[test]
    fn uncovered_bytes_are_rejected() {
        let mut spec = byte_sum_spec();
        spec.outputs.truncate(4);
        assert!(spec.output(3, 10).is_err());
    }

    #[test]
    fn overlapping_rules_are_rejected() {
        let mut spec = byte_sum_spec();
        spec.outputs.push(OutputRule::Zero(3, 6));
        assert!(spec.output(3, 3).is_err());
        assert!(spec.output(3, 5).is_err());
    }

    #[test]
    fn parses_state_layout_and_lowers_fields() {
        let text = "length 0..=64
abi output-input-len
state position = u8 at 3
state sum = u8 at 7
output[0] = trunc8(zext32(state(position)))
output[1] = trunc8(zext32(state(sum)))
output[2..64] = preserve
";
        let spec = parse_spec(text).expect("layout spec parses");
        assert_eq!(spec.layout["position"], 3);
        assert_eq!(spec.layout["sum"], 7);
        // A state field reads the initial output byte at its declared offset:
        // the lowered DAG is exactly that byte atom.
        let position = spec.output(5, 0).expect("position output lowers");
        let expected = crate::bits::Bv::atom8(crate::machine::Region::Output, 3);
        assert_eq!(
            position, expected,
            "state field must lower to its output byte"
        );
        let sum = spec.output(5, 1).expect("sum output lowers");
        assert_eq!(
            sum,
            crate::bits::Bv::atom8(crate::machine::Region::Output, 7)
        );
    }

    #[test]
    fn rejects_overlapping_and_duplicate_state_fields() {
        let overlap = "length 0..=64
abi output-input-len
state a = u8 at 3
state b = u8 at 3
output[0..64] = preserve
";
        assert!(parse_spec(overlap).is_err(), "overlapping fields must fail");
        let duplicate = "length 0..=64
abi output-input-len
state a = u8 at 3
state a = u8 at 4
output[0..64] = preserve
";
        assert!(parse_spec(duplicate).is_err(), "duplicate names must fail");
        let wide = "length 0..=64
abi output-input-len
state a = u32le at 3
output[0..64] = preserve
";
        assert!(
            parse_spec(wide).is_err(),
            "multi-byte fields are not yet supported"
        );
    }

    #[test]
    fn header_parse_spec_lowers() {
        let text = r#####"length 0..=8
abi output-input-len

state position = u8 at 0
state sum = u8 at 1
state status = u8 at 2
state type_tag = u8 at 3
state consumed = u8 at 4

def pos0 = zext32(state(position))
def ok_in = ult32(zext32(state(status)), const32(1))
def byte = zext32(input(i))
def pi = add32(pos0, iter32)
def active = select32(ult32(pos0, sub32(const32(8), iter32)), ok_in, const32(0))

def pos_step = select32(active, add32(acc, const32(1)), acc)
def pos_fin = fold(i, 0, len, pos0, pos_step)
output[0] = trunc8(pos_fin)

def sumcond = select32(ult32(pos0, sub32(const32(7), iter32)), ok_in, const32(0))
def sum_step = select32(sumcond, and32(add32(acc, byte), 255), acc)
def sum_fin = fold(i, 0, len, zext32(state(sum)), sum_step)
output[1] = trunc8(sum_fin)

def teq = sub32(const32(1), nonzero32(xor32(pos0, sub32(const32(4), iter32))))
def tcond = select32(teq, ok_in, const32(0))
def type_step = select32(tcond, byte, acc)
def type_fin = fold(i, 0, len, zext32(state(type_tag)), type_step)
output[3] = trunc8(type_fin)

def cons_step = select32(active, add32(acc, const32(1)), acc)
def cons_fin = fold(i, 0, len, const32(0), cons_step)
output[4] = trunc8(cons_fin)

def eq0p = sub32(const32(1), nonzero32(xor32(pi, const32(0))))
def eq1p = sub32(const32(1), nonzero32(xor32(pi, const32(1))))
def eq2p = sub32(const32(1), nonzero32(xor32(pi, const32(2))))
def magic_exp = select32(eq0p, const32(65), select32(eq1p, const32(77), select32(eq2p, const32(66), const32(82))))
def inmagic = ult32(pos0, sub32(const32(4), iter32))
def mism = nonzero32(xor32(byte, magic_exp))
def mbad_i = select32(active, select32(inmagic, mism, const32(0)), const32(0))
def mbad_step = select32(mbad_i, const32(1), acc)
def mbad_fin = fold(i, 0, len, const32(0), mbad_step)

def is7 = sub32(const32(1), nonzero32(xor32(pi, const32(7))))
def hit7 = select32(active, is7, const32(0))
def done7_step = select32(hit7, const32(1), acc)
def done7_fin = fold(i, 0, len, const32(0), done7_step)

def addpart = select32(sumcond, byte, const32(0))
def subpart = select32(hit7, byte, const32(0))
def chk_step = add32(acc, sub32(addpart, subpart))
def chk_fin = fold(i, 0, len, zext32(state(sum)), chk_step)

def cbad = select32(done7_fin, nonzero32(and32(chk_fin, 255)), const32(0))
def anybad = nonzero32(add32(mbad_fin, cbad))
def computed = select32(anybad, const32(2), select32(done7_fin, const32(1), const32(0)))
output[2] = trunc8(select32(nonzero32(zext32(state(status))), zext32(state(status)), computed))
output[5..64] = preserve
"#####;
        let spec = parse_spec(text).expect("header parse spec parses");
        let begin = std::time::Instant::now();
        for len in spec.lengths() {
            for at in 0..5 {
                spec.output(len, at)
                    .unwrap_or_else(|error| panic!("len {len} output {at} must lower: {error}"));
            }
        }
        eprintln!("lowered in {:?}", begin.elapsed());
    }

    #[test]
    fn header_parse_len0_cancels_packing() {
        let text = r#####"length 0..=8
abi output-input-len

state position = u8 at 0
state sum = u8 at 1
state status = u8 at 2
state type_tag = u8 at 3
state consumed = u8 at 4

def pos0 = zext32(state(position))
def ok_in = ult32(zext32(state(status)), const32(1))
def byte = zext32(input(i))
def pi = add32(pos0, iter32)
def le7 = ule32(pi, const32(7))
def active = select32(le7, ok_in, const32(0))

def pos_step = select32(active, add32(acc, const32(1)), acc)
def pos_fin = fold(i, 0, len, pos0, pos_step)
output[0] = trunc8(pos_fin)

def le6 = ule32(pi, const32(6))
def sumcond = select32(le6, ok_in, const32(0))
def sum_step = select32(sumcond, and32(add32(acc, byte), 255), acc)
def sum_fin = fold(i, 0, len, zext32(state(sum)), sum_step)
output[1] = trunc8(sum_fin)

def tneq = nonzero32(xor32(pi, const32(4)))
def tcond = select32(tneq, const32(0), ok_in)
def type_step = select32(tcond, byte, acc)
def type_fin = fold(i, 0, len, zext32(state(type_tag)), type_step)
output[3] = trunc8(type_fin)

def cons_step = select32(active, add32(acc, const32(1)), acc)
def cons_fin = fold(i, 0, len, const32(0), cons_step)
output[4] = trunc8(cons_fin)

def neq0p = nonzero32(xor32(pi, const32(0)))
def neq1p = nonzero32(xor32(pi, const32(1)))
def neq2p = nonzero32(xor32(pi, const32(2)))
def magic_exp = select32(neq0p, select32(neq1p, select32(neq2p, const32(82), const32(66)), const32(77)), const32(65))
def inmagic = ule32(pi, const32(3))
def mism = nonzero32(xor32(byte, magic_exp))
def mbad_i = select32(active, select32(inmagic, mism, const32(0)), const32(0))
def mbad_step = select32(mbad_i, const32(1), acc)
def mbad_fin = fold(i, 0, len, const32(0), mbad_step)

def is7neq = nonzero32(xor32(pi, const32(7)))
def hit7 = select32(is7neq, const32(0), active)
def done7_step = select32(hit7, const32(1), acc)
def done7_fin = fold(i, 0, len, const32(0), done7_step)

def addpart = select32(sumcond, byte, const32(0))
def subpart = select32(hit7, byte, const32(0))
def chk_step = add32(acc, sub32(addpart, subpart))
def chk_fin = fold(i, 0, len, zext32(state(sum)), chk_step)

def cbad = select32(done7_fin, nonzero32(and32(chk_fin, 255)), const32(0))
def anybad = nonzero32(add32(mbad_fin, cbad))
def computed = select32(anybad, const32(2), select32(done7_fin, const32(1), const32(0)))
output[2] = trunc8(select32(nonzero32(zext32(state(status))), zext32(state(status)), computed))
output[5..64] = preserve
"#####;
        let spec = parse_spec(text).expect("parses");
        for at in 0..5 {
            let dag = spec.output(0, at).expect("lowers");
            eprintln!("len0 output{at}: {dag:?}");
        }
    }

    /// Independent imperative oracle for the header parser contract: the
    /// test driver streams a header in arbitrary chunkings, threading the
    /// layout state across steps exactly the way callers are required to.
    fn oracle_step(input: &[u8], state: [u8; 5]) -> [u8; 5] {
        let pos0 = state[0] as u32;
        let mut pos = pos0;
        let mut sum = state[1];
        let status_in = state[2];
        let mut type_tag = state[3];
        let mut consumed = 0u8;
        let mut mbad = false;
        let mut done7 = false;
        let mut chk = state[1] as u32;
        const MAGIC: [u8; 4] = [65, 77, 66, 82];
        for (i, &b) in input.iter().enumerate() {
            let pi = pos0 + i as u32;
            let active = status_in == 0 && pi < 8;
            if !active {
                continue;
            }
            consumed += 1;
            pos += 1;
            if pi < 7 {
                sum = sum.wrapping_add(b);
                chk = chk.wrapping_add(b as u32);
            }
            if pi == 4 {
                type_tag = b;
            }
            if pi < 4 && b != MAGIC[pi as usize] {
                mbad = true;
            }
            if pi == 7 {
                done7 = true;
                chk = chk.wrapping_sub(b as u32);
            }
        }
        let status = if status_in != 0 {
            status_in
        } else if mbad || (done7 && chk % 256 != 0) {
            2
        } else if done7 {
            1
        } else {
            0
        };
        [pos as u8, sum, status, type_tag, consumed]
    }

    #[test]
    fn header_parse_v3_matches_oracle() {
        let spec = parse_spec(r#####"length 0..=8
abi output-input-len

state position = u8 at 0
state sum = u8 at 1
state status = u8 at 2
state type_tag = u8 at 3
state consumed = u8 at 4

def pos0 = zext32(state(position))
def ok_in = ult32(zext32(state(status)), const32(1))
def byte = zext32(input(i))
def pi = add32(pos0, iter32)
def le7 = ule32(pi, const32(7))
def active = select32(le7, ok_in, const32(0))

def pos_step = select32(active, add32(acc, const32(1)), acc)
def pos_fin = fold(i, 0, len, pos0, pos_step)
output[0] = trunc8(pos_fin)

def le6 = ule32(pi, const32(6))
def sumcond = select32(le6, ok_in, const32(0))
def sum_step = select32(sumcond, and32(add32(acc, byte), 255), acc)
def sum_fin = fold(i, 0, len, zext32(state(sum)), sum_step)
output[1] = trunc8(sum_fin)

def tneq = nonzero32(xor32(pi, const32(4)))
def tcond = select32(tneq, const32(0), ok_in)
def type_step = select32(tcond, byte, acc)
def type_fin = fold(i, 0, len, zext32(state(type_tag)), type_step)
output[3] = trunc8(type_fin)

def cons_step = select32(active, add32(acc, const32(1)), acc)
def cons_fin = fold(i, 0, len, const32(0), cons_step)
output[4] = trunc8(cons_fin)

def neq0p = nonzero32(xor32(pi, const32(0)))
def neq1p = nonzero32(xor32(pi, const32(1)))
def neq2p = nonzero32(xor32(pi, const32(2)))
def magic_exp = select32(neq0p, select32(neq1p, select32(neq2p, const32(82), const32(66)), const32(77)), const32(65))
def inmagic = ule32(pi, const32(3))
def mism = nonzero32(xor32(byte, magic_exp))
def mbad_i = select32(active, select32(inmagic, mism, const32(0)), const32(0))
def mbad_step = select32(mbad_i, const32(1), acc)
def mbad_fin = fold(i, 0, len, const32(0), mbad_step)

def is7neq = nonzero32(xor32(pi, const32(7)))
def hit7 = select32(is7neq, const32(0), active)
def done7_step = select32(hit7, const32(1), acc)
def done7_fin = fold(i, 0, len, const32(0), done7_step)

def addpart = select32(sumcond, byte, const32(0))
def subpart = select32(hit7, byte, const32(0))
def chk_step = add32(acc, sub32(addpart, subpart))
def chk_fin = fold(i, 0, len, zext32(state(sum)), chk_step)

def cbad = select32(done7_fin, nonzero32(and32(chk_fin, 255)), const32(0))
def anybad = nonzero32(add32(mbad_fin, cbad))
def computed = select32(anybad, const32(2), select32(done7_fin, const32(1), const32(0)))
output[2] = trunc8(select32(nonzero32(zext32(state(status))), zext32(state(status)), computed))
output[5..64] = preserve
"#####).expect("v3 parses");
        // Streaming driver: a scenario is a sequence of chunks fed one per
        // step; state threads across steps and consumed bytes advance.
        let mut scenarios: Vec<Vec<Vec<u8>>> = Vec::new();
        // Correct header in one shot: magic, type 0x09, rsv 0x00 0x00,
        // checksum = 65+77+66+82+9 = 43 mod 256.
        scenarios.push(vec![vec![65, 77, 66, 82, 9, 0, 0, 43]]);
        // Split into every prefix chunking of one-plus-one.
        for cut in 1..8 {
            scenarios.push(vec![
                vec![65, 77, 66, 82, 9, 0, 0, 43][..cut].to_vec(),
                vec![65, 77, 66, 82, 9, 0, 0, 43][cut..].to_vec(),
            ]);
        }
        // Byte-at-a-time streaming.
        scenarios.push(vec![
            vec![65],
            vec![77],
            vec![66],
            vec![82],
            vec![9],
            vec![0],
            vec![0],
            vec![43],
        ]);
        // Corrupted magic at each position, wrong checksum, junk type.
        scenarios.push(vec![vec![66, 77, 66, 82, 9, 0, 0, 43]]);
        scenarios.push(vec![vec![65, 77, 66, 81, 9, 0, 0, 42]]);
        scenarios.push(vec![vec![65, 77, 66, 82, 9, 0, 0, 44]]);
        // Oversized chunk: extra bytes beyond the header are not consumed.
        scenarios.push(vec![vec![65, 77, 66, 82, 9, 0, 0, 43, 99]]);
        // Empty chunk mid-stream.
        scenarios.push(vec![vec![65, 77], vec![], vec![66, 82, 9, 0, 0, 43]]);
        // Deterministic pseudo-random scenarios.
        let mut state = 0x12345678u32;
        for _ in 0..24 {
            let mut chunk = Vec::new();
            let len = (state % 9) as usize;
            for _ in 0..len {
                state = state.wrapping_mul(1103515245).wrapping_add(12345);
                chunk.push((state >> 16) as u8);
            }
            state = state.wrapping_mul(1103515245).wrapping_add(12345);
            scenarios.push(vec![chunk]);
        }

        for (scenario_index, chunks) in scenarios.iter().enumerate() {
            let mut layout = [0u8; 5];
            for chunk in chunks {
                let len = chunk.len();
                let mut initial = [0u8; 64];
                initial[..5].copy_from_slice(&layout);
                let expected = oracle_step(chunk, layout);
                for at in 0..5 {
                    let dag = spec.output(len, at).expect("lowers");
                    let got = dag.eval(chunk, &[], &initial).expect("evaluatable") as u8;
                    assert_eq!(
                        got, expected[at],
                        "scenario {scenario_index} len {len} output {at}:                          chunk {chunk:?} state {layout:?}"
                    );
                }
                layout = expected;
                // Simulate the caller consuming the reported bytes: the
                // remainder of this chunk beyond consumed is NOT part of the
                // header and would belong to the next message; scenarios are
                // built so chunks never overflow the header except in the
                // oversized case, where the step must report exactly 8.
                let _ = layout;
            }
        }
    }

    #[test]
    fn header_parse_final_spec_matches_oracle() {
        // The machine-shaped production spec - hoisted status guard,
        // inverted-arm capture selects, derived completion and checksum -
        // must evaluate to the same streaming semantics as the imperative
        // oracle, even though its canonical shapes differ from v3.
        let body = r#####"length 0..=8
abi output-input-len
state position = u8 at 0
state sum = u8 at 1
state status = u8 at 2
state type_tag = u8 at 3
def pos0 = zext32(state(position))
def sum0 = zext32(state(sum))
def status0 = zext32(state(status))
def type0 = zext32(state(type_tag))
def ok_in = ule32(status0, const32(0))
def pi = add32(pos0, iter32)
def le7 = ule32(pi, const32(7))
def le6 = ule32(pi, const32(6))
def le3 = ule32(pi, const32(3))
def step = select32(le7, add32(acc, const32(1)), acc)
def inner = fold(i, 0, len, pos0, step)
def pos_fin = select32(ok_in, inner, pos0)
def sum_in = select32(le6, zext32(input(j)), const32(0))
def sum_pre = fold(j, 0, len, sum0, add32(acc, sum_in))
def sum_fin = select32(ok_in, sum_pre, sum0)
def type_in = select32(nonzero32(xor32(pi, const32(4))), acc, zext32(input(k)))
def type_pre = fold(k, 0, len, type0, type_in)
def type_fin = select32(ok_in, type_pre, type0)
def neq0 = nonzero32(xor32(pi, const32(0)))
def neq1 = nonzero32(xor32(pi, const32(1)))
def neq2 = nonzero32(xor32(pi, const32(2)))
def magic_exp = select32(neq0, select32(neq1, select32(neq2, const32(82), const32(66)), const32(77)), const32(65))
def mism = nonzero32(xor32(zext32(input(m)), magic_exp))
def mbit = select32(le3, mism, const32(0))
def mbad_step = select32(mbit, const32(1), acc)
def mbad_pre = fold(m, 0, len, const32(0), mbad_step)
def mbad_fin = select32(ok_in, mbad_pre, const32(0))
def b7_in = select32(nonzero32(xor32(pi, const32(7))), acc, zext32(input(n)))
def b7_pre = fold(n, 0, len, const32(0), b7_in)
def b7_fin = select32(ok_in, b7_pre, const32(0))
def pos_neq8 = nonzero32(xor32(pos_fin, const32(8)))
def pos0_neq8 = nonzero32(xor32(pos0, const32(8)))
def done7 = select32(pos_neq8, const32(0), pos0_neq8)
def subpart = select32(done7, b7_fin, const32(0))
def chk_fin = sub32(sum_fin, subpart)
def chkbyte = and32(chk_fin, 255)
def cbad = select32(done7, nonzero32(chkbyte), const32(0))
def anybad = nonzero32(add32(mbad_fin, cbad))
def computed = select32(anybad, const32(2), select32(done7, const32(1), const32(0)))
output[0] = trunc8(pos_fin)
output[1] = trunc8(sum_fin)
output[2] = trunc8(select32(nonzero32(status0), status0, computed))
output[3] = trunc8(type_fin)
output[4] = trunc8(sub32(pos_fin, pos0))
output[5..64] = preserve"#####;
        let spec = parse_spec(body).expect("final spec parses");
        let mut scenarios: Vec<Vec<Vec<u8>>> = Vec::new();
        scenarios.push(vec![vec![65, 77, 66, 82, 9, 0, 0, 43]]);
        for cut in 1..8 {
            scenarios.push(vec![
                vec![65, 77, 66, 82, 9, 0, 0, 43][..cut].to_vec(),
                vec![65, 77, 66, 82, 9, 0, 0, 43][cut..].to_vec(),
            ]);
        }
        scenarios.push(vec![
            vec![65],
            vec![77],
            vec![66],
            vec![82],
            vec![9],
            vec![0],
            vec![0],
            vec![43],
        ]);
        scenarios.push(vec![vec![66, 77, 66, 82, 9, 0, 0, 43]]);
        scenarios.push(vec![vec![65, 77, 66, 81, 9, 0, 0, 42]]);
        scenarios.push(vec![vec![65, 77, 66, 82, 9, 0, 0, 44]]);
        scenarios.push(vec![vec![65, 77, 66, 82, 9, 0, 0, 43, 99]]);
        scenarios.push(vec![vec![65, 77], vec![], vec![66, 82, 9, 0, 0, 43]]);
        let mut state = 0x12345678u32;
        for _ in 0..24 {
            let mut chunk = Vec::new();
            let len = (state % 9) as usize;
            for _ in 0..len {
                state = state.wrapping_mul(1103515245).wrapping_add(12345);
                chunk.push((state >> 16) as u8);
            }
            state = state.wrapping_mul(1103515245).wrapping_add(12345);
            scenarios.push(vec![chunk]);
        }
        for (scenario_index, chunks) in scenarios.iter().enumerate() {
            let mut layout = [0u8; 5];
            for chunk in chunks {
                let len = chunk.len();
                let mut initial = [0u8; 64];
                initial[..5].copy_from_slice(&layout);
                let expected = oracle_step(chunk, layout);
                for at in 0..5 {
                    let dag = spec.output(len, at).expect("lowers");
                    let got = dag.eval(chunk, &[], &initial).expect("evaluatable") as u8;
                    assert_eq!(
                        got, expected[at],
                        "scenario {scenario_index} len {len} output {at}: chunk {chunk:?} state {layout:?}"
                    );
                }
                layout = expected;
            }
        }
    }

    #[test]
    fn zlib_stored_migrated_spec_matches_oracle() {
        let body = include_str!("../examples/zlib-stored-spec-draft.txt");
        let spec = parse_spec(body).expect("zlib stored spec parses");
        fn oracle(data: &[u8], payload_len: usize) -> [u8; 17] {
            let mut a: u32 = 1;
            let mut b: u32 = 0;
            for i in 0..payload_len {
                a = a.wrapping_add(u32::from(data[7 + i]));
                b = b.wrapping_add(a);
            }
            let mut valid = 1u8;
            let fixed = [
                0x78u8,
                0x01,
                0x01,
                payload_len as u8,
                0,
                0xff - payload_len as u8,
                0xff,
            ];
            for (index, expected) in fixed.iter().enumerate() {
                if data[index] != *expected {
                    valid = 0;
                }
            }
            let checksum = [
                ((b >> 8) & 0xff) as u8,
                (b & 0xff) as u8,
                ((a >> 8) & 0xff) as u8,
                (a & 0xff) as u8,
            ];
            for offset in 0..4 {
                if data[7 + payload_len + offset] != checksum[offset] {
                    valid = 0;
                }
            }
            let mut out = [0u8; 17];
            for p in 0..16 {
                out[p] = if p < payload_len && valid == 1 {
                    data[7 + p]
                } else {
                    0
                };
            }
            out[16] = valid;
            out
        }
        let mut state = 0x2c3f4e5au32;
        let mut next = move || {
            state = state.wrapping_mul(1103515245).wrapping_add(12345);
            (state >> 16) as u8
        };
        for payload_len in [0usize, 1, 3, 8, 16] {
            for corruption in 0..3 {
                let mut data = vec![0u8; 7 + payload_len + 4];
                for byte in data.iter_mut() {
                    *byte = next();
                }
                data[0] = 0x78;
                data[1] = 0x01;
                data[2] = 0x01;
                data[3] = payload_len as u8;
                data[4] = 0;
                data[5] = 0xff - payload_len as u8;
                data[6] = 0xff;
                let mut a: u32 = 1;
                let mut b: u32 = 0;
                for i in 0..payload_len {
                    a = a.wrapping_add(u32::from(data[7 + i]));
                    b = b.wrapping_add(a);
                }
                data[7 + payload_len] = ((b >> 8) & 0xff) as u8;
                data[8 + payload_len] = (b & 0xff) as u8;
                data[9 + payload_len] = ((a >> 8) & 0xff) as u8;
                data[10 + payload_len] = (a & 0xff) as u8;
                if corruption == 1 {
                    data[2] = 0x02;
                }
                if corruption == 2 {
                    data[8 + payload_len] ^= 0xff;
                }
                let expected = oracle(&data, payload_len);
                for at in 0..17 {
                    let dag = spec.output(payload_len + 11, at).expect("lowers");
                    let got = dag.eval(&data, &[], &[0u8; 64]).expect("evaluatable") as u8;
                    assert_eq!(
                        got, expected[at],
                        "len {payload_len} corruption {corruption} output {at}"
                    );
                }
            }
        }
    }

    #[test]
    fn png_average_gated_spec_matches_builtin_dags_len64() {
        let body = include_str!("../examples/avg-span-spec-draft.txt");
        let spec = parse_spec(body).expect("avg spec parses");
        for at in [0usize, 1, 3, 17, 63] {
            let migrated = spec.output(64, at).expect("lowers");
            let builtin = crate::bits::png_average_output(at);
            assert_eq!(migrated, builtin, "avg gated DAG mismatch at output {at}");
        }
    }

    #[test]
    fn png_average_fold_recurrence_matches_builtin_dags() {
        let body = concat!(
            "length 0..=64
abi output-input-previous-len

",
            "def stepacc = zext32(trunc8(add32(zext32(input(i)), shr32one(add32(acc, zext32(previous(i)))))))

",
            "output[0] = trunc8(add32(zext32(input(0)), shr32one(add32(const32(0), zext32(previous(0))))))
",
            "output[1] = trunc8(fold(i, 0, 2, const32(0), stepacc))
",
            "output[2] = trunc8(fold(i, 0, 3, const32(0), stepacc))
",
            "output[3] = trunc8(fold(i, 0, 4, const32(0), stepacc))
",
        );
        let spec = parse_spec(body).expect("avg spec parses");
        for at in 0..4usize {
            let migrated = spec.output(64, at).expect("lowers");
            let builtin = crate::bits::png_average_output(at);
            assert_eq!(
                migrated, builtin,
                "avg recurrence DAG mismatch at output {at}"
            );
        }
    }

    /// Cross-check the DAG lowering against the independent direct
    /// evaluator on expressions exercising nested folds, shadowing, empty
    /// folds, and iter32/acc scoping; the lowering must constant-fold to the
    /// same value the direct evaluator computes.
    fn crosscheck(body: &str, len: usize, expected: u32) {
        let text = format!(
            "length 4..=8
abi output-input-len
output[0] = trunc8({body})
"
        );
        let spec = parse_spec(&text).expect("crosscheck spec parses");
        let expr = match spec.outputs.first() {
            Some(OutputRule::Expr(_, expr)) => expr.clone(),
            other => panic!("unexpected output rule: {other:?}"),
        };
        let direct = spec
            .eval_direct(&expr, len, &|_| 0)
            .expect("direct evaluation succeeds");
        assert_eq!(direct, expected, "direct value for {body}");
        let lowered = spec.lower(&expr, len, None).expect("lowering succeeds");
        assert_eq!(
            lowered,
            crate::bits::Bv::const32(expected)
                .trunc8()
                .expect("width-32 constant truncates"),
            "lowered DAG value for {body}"
        );
    }

    /// The rowsum spec shape end-to-end in the bounded evaluator: len/4
    /// rows of 4 bytes, the inner fold range referencing the outer row
    /// variable, the division in the outer bound - the exact contract
    /// shape the audit translation now derives.
    #[test]
    fn rowsum_spec_evaluates_len_div_4_nested_rows() {
        let text = "length 0..=16
abi input-len
def sum = fold(j, k*4, k*4+4, const32(0), add32(acc, zext32(input(j))))
def rowsum = fold(k, 0, len/4, const32(0), add32(acc, sum))
result u32 = rowsum
";
        let spec = parse_spec(text).expect("rowsum spec parses");
        let result = spec.result.clone().expect("rowsum declares a result");
        // input(x) = x*x + 1 at byte positions; len=12 is 3 rows covering
        // bytes 0..12.  The naive oracle sums them directly.
        let input = |index: usize| (index * index + 1) as u32;
        let naive: u32 = (0..12usize).map(input).fold(0u32, |a, b| a.wrapping_add(b));
        let direct = spec
            .eval_direct(&result, 12, &input)
            .expect("rowsum evaluates");
        assert_eq!(direct, naive, "len/4 rowsum matches the naive total");
        // len=8: two rows, bytes 0..8 only - the division bounds the rows.
        let naive8: u32 = (0..8usize).map(input).fold(0u32, |a, b| a.wrapping_add(b));
        let direct8 = spec
            .eval_direct(&result, 8, &input)
            .expect("rowsum at len 8 evaluates");
        assert_eq!(direct8, naive8, "two-row rowsum matches");
    }

    #[test]
    fn spec_direct_evaluation_matches_lowering_on_nested_folds() {
        // The follow-up review's reproduction: the inner fold yields its last
        // iteration value 2 and the outer fold adds it twice.
        crosscheck(
            "fold(i, 0, 2, const32(0), add32(acc, fold(j, 0, 3, const32(0), iter32)))",
            4,
            4,
        );
        // The inner body references the outer variable by name in an index
        // position while iter32 keeps denoting the inner iteration.  Input
        // atoms never constant-fold, so the lowering side of this shape is
        // covered by the migration DAG tests; here the direct evaluator is
        // checked against the hand-computed value with nonzero input bytes.
        {
            let text = "length 4..=8
abi output-input-len
output[0] = trunc8(fold(i, 0, 3, const32(0), add32(acc, fold(j, 0, 2, const32(0), add32(iter32, zext32(input(i + 48)))))))
";
            let spec = parse_spec(text).expect("parses");
            let expr = match spec.outputs.first() {
                Some(OutputRule::Expr(_, expr)) => expr.clone(),
                other => panic!("unexpected output rule: {other:?}"),
            };
            // input(x) = x + 1: inner fold at outer i yields 1 + (i+49),
            // so the outer total is sum over i in 0..3 of (i + 50) = 153+3=156
            // wait: iterations accumulate - compute directly below instead.
            let direct = spec
                .eval_direct(&expr, 4, &|index| index as u32 + 1)
                .expect("direct evaluation succeeds");
            // The inner step does not reference acc, so each inner fold
            // yields its final iteration's value: iter32(1) + input(i+48)
            // = 1 + (i+49) = i+50.  The outer total is 50+51+52 = 153.
            assert_eq!(direct & 0xff, 153, "named outer index crossing");
        }
        // Shadowing: the inner fold reuses the outer variable name; its
        // iter32 is its own.
        crosscheck(
            "fold(i, 0, 2, const32(0), add32(acc, fold(i, 0, 3, const32(0), iter32)))",
            4,
            4,
        );
        // Empty fold: the inner range is empty so the initial value survives.
        crosscheck(
            "fold(i, 0, 2, const32(7), fold(j, 0, 0, const32(5), iter32))",
            4,
            5,
        );
        // iter32 directly in the outer step.
        crosscheck("fold(i, 0, 4, const32(0), add32(acc, iter32))", 4, 6);
        // Nested accumulator independence: the inner acc chain must not see
        // the outer one.
        crosscheck(
            "fold(i, 0, 2, const32(1), add32(acc, fold(j, 0, 2, const32(10), add32(acc, const32(1)))))",
            4,
            25,
        );
    }

    #[test]
    fn rows2_spec_line_diagnostic() {
        let body = include_str!("../examples/filter2-rows2-spec-draft.txt");
        let mut prefix = String::from(
            "length 60..=64
abi output-input-len

",
        );
        for (n, line) in body.lines().enumerate() {
            if line.starts_with("length") || line.starts_with("abi") || line.is_empty() {
                continue;
            }
            let trial = format!(
                "{prefix}{line}
"
            );
            if line.starts_with("output[") {
                break;
            }
            if let Err(e) = parse_spec(&trial) {
                if !e.contains("no output") {
                    panic!("line {}: {} -- {:?}", n + 1, line, e);
                }
            }
            prefix = trial;
        }
    }

    #[test]
    fn filter1_migrated_spec_matches_builtin_dags() {
        let body = include_str!("../examples/filter1-spec-draft.txt");
        let spec = parse_spec(body).expect("filter1 spec parses");
        let builtin = crate::bits::png_image_filter1_zlib_outputs();
        for scanline_len in 2..=8usize {
            let len = 56 + scanline_len;
            for at in 0..17usize {
                let migrated = spec.output(len, at).expect("lowers");
                let expected = &builtin[scanline_len - 2][at];
                assert_eq!(
                    migrated, *expected,
                    "filter1 DAG mismatch at len {len} output {at}"
                );
            }
        }
    }

    #[test]
    fn filter0_migrated_spec_matches_builtin_dags() {
        let body = include_str!("../examples/filter0-spec-draft.txt");
        let spec = parse_spec(body).expect("filter0 spec parses");
        let builtin = crate::bits::png_image_zlib_outputs();
        for payload_len in 2..=8usize {
            let len = 56 + payload_len;
            for at in 0..17usize {
                let migrated = spec.output(len, at).expect("lowers");
                let expected = &builtin[payload_len - 2][at];
                assert_eq!(
                    migrated, *expected,
                    "filter0 DAG mismatch at len {len} output {at}"
                );
            }
        }
    }

    #[test]
    fn filter2_rows2_migrated_spec_matches_builtin_dags() {
        let body = include_str!("../examples/filter2-rows2-spec-draft.txt");
        let spec = parse_spec(body).expect("rows2 spec parses");
        let builtin = crate::bits::png_image_filter2_rows2_zlib_outputs();
        for scanline_len in 4..=8usize {
            let len = 56 + scanline_len;
            for at in 0..17usize {
                let migrated = spec.output(len, at).expect("lowers");
                let expected = &builtin[scanline_len - 4][at];
                assert_eq!(
                    migrated, *expected,
                    "rows2 DAG mismatch at len {len} output {at}"
                );
            }
        }
    }

    #[test]
    fn sub_up_rows2_migrated_spec_matches_builtin_dags() {
        let body = include_str!("../examples/sub-up-rows2-spec-draft.txt");
        let spec = parse_spec(body).expect("sub up rows2 spec parses");
        let builtin = crate::bits::png_image_sub_up_rows2_zlib_outputs();
        for scanline_len in 4..=8usize {
            let len = 56 + scanline_len;
            for at in 0..17usize {
                let migrated = spec.output(len, at).expect("lowers");
                let expected = &builtin[scanline_len - 4][at];
                assert_eq!(
                    migrated, *expected,
                    "sub up rows2 DAG mismatch at len {len} output {at}"
                );
            }
        }
    }

    #[test]
    fn sub_sub_rows2_migrated_spec_matches_builtin_dags() {
        let body = include_str!("../examples/sub-sub-rows2-spec-draft.txt");
        let spec = parse_spec(body).expect("sub sub rows2 spec parses");
        let builtin = crate::bits::png_image_sub_sub_rows2_zlib_outputs();
        for scanline_len in 4..=8usize {
            let len = 56 + scanline_len;
            for at in 0..17usize {
                let migrated = spec.output(len, at).expect("lowers");
                let expected = &builtin[scanline_len - 4][at];
                assert_eq!(
                    migrated, *expected,
                    "sub sub rows2 DAG mismatch at len {len} output {at}"
                );
            }
        }
    }

    #[test]
    fn up_sub_rows2_migrated_spec_matches_builtin_dags() {
        let body = include_str!("../examples/up-sub-rows2-spec-draft.txt");
        let spec = parse_spec(body).expect("up sub rows2 spec parses");
        let builtin = crate::bits::png_image_up_sub_rows2_zlib_outputs();
        for scanline_len in 4..=8usize {
            let len = 56 + scanline_len;
            for at in 0..17usize {
                let migrated = spec.output(len, at).expect("lowers");
                let expected = &builtin[scanline_len - 4][at];
                assert_eq!(
                    migrated, *expected,
                    "up sub rows2 DAG mismatch at len {len} output {at}"
                );
            }
        }
    }

    #[test]
    fn avg_up_rows2_migrated_spec_matches_builtin_dags() {
        let body = include_str!("../examples/avg-up-rows2-spec-draft.txt");
        let spec = parse_spec(body).expect("avg up rows2 spec parses");
        let builtin = crate::bits::png_image_avg_up_rows2_zlib_outputs();
        for scanline_len in 4..=8usize {
            let len = 56 + scanline_len;
            for at in 0..17usize {
                let migrated = spec.output(len, at).expect("lowers");
                let expected = &builtin[scanline_len - 4][at];
                assert_eq!(
                    migrated, *expected,
                    "avg up rows2 DAG mismatch at len {len} output {at}"
                );
            }
        }
    }

    #[test]
    fn up_avg_rows2_migrated_spec_matches_builtin_dags() {
        let body = include_str!("../examples/up-avg-rows2-spec-draft.txt");
        let spec = parse_spec(body).expect("up avg rows2 spec parses");
        let builtin = crate::bits::png_image_up_avg_rows2_zlib_outputs();
        for scanline_len in 4..=8usize {
            let len = 56 + scanline_len;
            for at in 0..17usize {
                let migrated = spec.output(len, at).expect("lowers");
                let expected = &builtin[scanline_len - 4][at];
                assert_eq!(
                    migrated, *expected,
                    "up avg rows2 DAG mismatch at len {len} output {at}"
                );
            }
        }
    }

    #[test]
    fn avg_sub_rows2_migrated_spec_matches_builtin_dags() {
        let body = include_str!("../examples/avg-sub-rows2-spec-draft.txt");
        let spec = parse_spec(body).expect("avg sub rows2 spec parses");
        let builtin = crate::bits::png_image_avg_sub_rows2_zlib_outputs();
        for scanline_len in 4..=8usize {
            let len = 56 + scanline_len;
            for at in 0..17usize {
                let migrated = spec.output(len, at).expect("lowers");
                let expected = &builtin[scanline_len - 4][at];
                assert_eq!(
                    migrated, *expected,
                    "avg sub rows2 DAG mismatch at len {len} output {at}"
                );
            }
        }
    }

    #[test]
    fn paeth_up_rows2_migrated_spec_matches_builtin_dags() {
        let body = include_str!("../examples/paeth-up-rows2-spec-draft.txt");
        let spec = parse_spec(body).expect("paeth up rows2 spec parses");
        let builtin = crate::bits::png_image_paeth_up_rows2_zlib_outputs();
        for scanline_len in 4..=8usize {
            let len = 56 + scanline_len;
            for at in 0..17usize {
                let migrated = spec.output(len, at).expect("lowers");
                let expected = &builtin[scanline_len - 4][at];
                assert_eq!(
                    migrated, *expected,
                    "paeth up rows2 DAG mismatch at len {len} output {at}"
                );
            }
        }
    }

    #[test]
    fn paeth_sub_rows2_migrated_spec_matches_builtin_dags() {
        let body = include_str!("../examples/paeth-sub-rows2-spec-draft.txt");
        let spec = parse_spec(body).expect("paeth sub rows2 spec parses");
        let builtin = crate::bits::png_image_paeth_sub_rows2_zlib_outputs();
        for scanline_len in 4..=8usize {
            let len = 56 + scanline_len;
            for at in 0..17usize {
                let migrated = spec.output(len, at).expect("lowers");
                let expected = &builtin[scanline_len - 4][at];
                assert_eq!(
                    migrated, *expected,
                    "paeth sub rows2 DAG mismatch at len {len} output {at}"
                );
            }
        }
    }

    #[test]
    fn sub_avg_rows2_migrated_spec_matches_builtin_dags() {
        let body = include_str!("../examples/sub-avg-rows2-spec-draft.txt");
        let spec = parse_spec(body).expect("sub avg rows2 spec parses");
        let builtin = crate::bits::png_image_sub_avg_rows2_zlib_outputs();
        for scanline_len in 4..=8usize {
            let len = 56 + scanline_len;
            for at in 0..17usize {
                let migrated = spec.output(len, at).expect("lowers");
                let expected = &builtin[scanline_len - 4][at];
                assert_eq!(
                    migrated, *expected,
                    "sub avg rows2 DAG mismatch at len {len} output {at}"
                );
            }
        }
    }

    #[test]
    fn avg_avg_rows2_migrated_spec_matches_builtin_dags() {
        let body = include_str!("../examples/avg-avg-rows2-spec-draft.txt");
        let spec = parse_spec(body).expect("avg avg rows2 spec parses");
        let builtin = crate::bits::png_image_avg_avg_rows2_zlib_outputs();
        for scanline_len in 4..=8usize {
            let len = 56 + scanline_len;
            for at in 0..17usize {
                let migrated = spec.output(len, at).expect("lowers");
                let expected = &builtin[scanline_len - 4][at];
                assert_eq!(
                    migrated, *expected,
                    "avg avg rows2 DAG mismatch at len {len} output {at}"
                );
            }
        }
    }

    #[test]
    fn up_paeth_rows2_migrated_spec_matches_builtin_dags() {
        let body = include_str!("../examples/up-paeth-rows2-spec-draft.txt");
        let spec = parse_spec(body).expect("up paeth rows2 spec parses");
        let builtin = crate::bits::png_image_up_paeth_rows2_zlib_outputs();
        for scanline_len in 4..=8usize {
            let len = 56 + scanline_len;
            for at in 0..17usize {
                let migrated = spec.output(len, at).expect("lowers");
                let expected = &builtin[scanline_len - 4][at];
                assert_eq!(
                    migrated, *expected,
                    "up paeth rows2 DAG mismatch at len {len} output {at}"
                );
            }
        }
    }

    #[test]
    fn sub_paeth_rows2_migrated_spec_matches_builtin_dags() {
        let body = include_str!("../examples/sub-paeth-rows2-spec-draft.txt");
        let spec = parse_spec(body).expect("sub paeth rows2 spec parses");
        let builtin = crate::bits::png_image_sub_paeth_rows2_zlib_outputs();
        for scanline_len in 4..=8usize {
            let len = 56 + scanline_len;
            for at in 0..17usize {
                let migrated = spec.output(len, at).expect("lowers");
                let expected = &builtin[scanline_len - 4][at];
                assert_eq!(
                    migrated, *expected,
                    "sub paeth rows2 DAG mismatch at len {len} output {at}"
                );
            }
        }
    }

    #[test]
    fn paeth_paeth_rows2_migrated_spec_matches_builtin_dags() {
        let body = include_str!("../examples/paeth-paeth-rows2-spec-draft.txt");
        let spec = parse_spec(body).expect("paeth paeth rows2 spec parses");
        let builtin = crate::bits::png_image_paeth_paeth_rows2_zlib_outputs();
        for scanline_len in 4..=8usize {
            let len = 56 + scanline_len;
            for at in 0..17usize {
                let migrated = spec.output(len, at).expect("lowers");
                let expected = &builtin[scanline_len - 4][at];
                assert_eq!(
                    migrated, *expected,
                    "paeth paeth rows2 DAG mismatch at len {len} output {at}"
                );
            }
        }
    }

    #[test]
    fn avg_paeth_rows2_migrated_spec_matches_builtin_dags() {
        let body = include_str!("../examples/avg-paeth-rows2-spec-draft.txt");
        let spec = parse_spec(body).expect("avg paeth rows2 spec parses");
        let builtin = crate::bits::png_image_avg_paeth_rows2_zlib_outputs();
        for scanline_len in 4..=8usize {
            let len = 56 + scanline_len;
            for at in 0..17usize {
                let migrated = spec.output(len, at).expect("lowers");
                let expected = &builtin[scanline_len - 4][at];
                assert_eq!(
                    migrated, *expected,
                    "avg paeth rows2 DAG mismatch at len {len} output {at}"
                );
            }
        }
    }

    #[test]
    fn paeth_avg_rows2_migrated_spec_matches_builtin_dags() {
        let body = include_str!("../examples/paeth-avg-rows2-spec-draft.txt");
        let spec = parse_spec(body).expect("paeth avg rows2 spec parses");
        let builtin = crate::bits::png_image_paeth_avg_rows2_zlib_outputs();
        for scanline_len in 4..=8usize {
            let len = 56 + scanline_len;
            for at in 0..17usize {
                let migrated = spec.output(len, at).expect("lowers");
                let expected = &builtin[scanline_len - 4][at];
                assert_eq!(
                    migrated, *expected,
                    "paeth avg rows2 DAG mismatch at len {len} output {at}"
                );
            }
        }
    }

    #[test]
    fn png_zlib_migrated_spec_matches_builtin_dags() {
        let body = include_str!("../examples/png-zlib-stream-spec-draft.txt");
        let spec = parse_spec(body).expect("png zlib spec parses");
        for stream_len in 23..=39usize {
            for at in 0..17 {
                let migrated = spec.output(stream_len, at).expect("lowers");
                let builtin = crate::bits::png_zlib_output(stream_len - 23, at);
                assert_eq!(
                    migrated, builtin,
                    "canonical DAG mismatch at stream len {stream_len} output {at}"
                );
            }
        }
    }

    #[test]
    fn png_idat_migrated_spec_matches_builtin_dags() {
        let body = include_str!("../examples/png-idat-spec-draft.txt");
        let spec = parse_spec(body).expect("png idat spec parses");
        for stream_len in 12..=28usize {
            for at in 0..17 {
                let migrated = spec.output(stream_len, at).expect("lowers");
                let builtin = crate::bits::png_idat_output(stream_len - 12, at);
                assert_eq!(
                    migrated, builtin,
                    "canonical DAG mismatch at stream len {stream_len} output {at}"
                );
            }
        }
    }

    #[test]
    fn png_idat_crc32_repeat32_transcription_matches_builtin_dags() {
        let body = "
            length 12..=28
            abi output-input-len
            def crc_fin = fold(i, 0, len - 8, const32(4294967295), repeat32(8, xor32(acc, zext32(input(i + 4))), xor32(shr32one(acc), and32(sub32(const32(0), and32(acc, 1)), 3988292384))))
            def crc_out = xor32(crc_fin, const32(4294967295))
            output[0] = trunc8(shr32(crc_out, 24))
            output[1] = trunc8(shr32(crc_out, 16))
            output[2] = trunc8(shr32(crc_out, 8))
            output[3] = trunc8(crc_out)
            output[4..64] = preserve
        ";
        let spec = parse_spec(body).expect("png idat crc spec parses");
        for stream_len in 12..=28usize {
            let payload_len = stream_len - 12;
            let crc = crate::bits::png_idat_crc32(payload_len);
            for (at, shift) in [(0usize, 24u32), (1, 16), (2, 8), (3, 0)] {
                let migrated = spec.output(stream_len, at).expect("lowers");
                let shifted = if shift == 0 {
                    crc.clone()
                } else {
                    crc.shr32(shift).expect("width 32")
                };
                let builtin = shifted.trunc8().expect("byte width");
                assert_eq!(
                    migrated, builtin,
                    "crc DAG mismatch at stream len {stream_len} byte {at}"
                );
            }
        }
    }

    #[test]
    fn zlib_stored_migrated_spec_matches_builtin_dags() {
        let body = include_str!("../examples/zlib-stored-spec-draft.txt");
        let spec = parse_spec(body).expect("zlib stored spec parses");
        for stream_len in 11..=27usize {
            for at in 0..17 {
                let migrated = spec.output(stream_len, at).expect("lowers");
                let builtin = crate::bits::zlib_stored_output(stream_len - 11, at);
                assert_eq!(
                    migrated, builtin,
                    "canonical DAG mismatch at stream len {stream_len} output {at}"
                );
            }
        }
    }

    const BYTE_SUM_TEXT: &str = "
        length 0..=64
        abi output-input-len
        def sum = fold(i, 0, len, const32(0), add32(acc, zext32(input(i))))
        output[0] = trunc8(sum)
        output[1] = trunc8(shr32(sum, 8))
        output[2] = trunc8(shr32(sum, 16))
        output[3] = trunc8(shr32(sum, 24))
        output[4..64] = preserve
    ";

    #[test]
    fn parses_byte_sum_text() {
        let parsed = parse_spec(BYTE_SUM_TEXT).expect("byte sum spec parses");
        let built = byte_sum_spec();
        assert_eq!(parsed.min_len, built.min_len);
        assert_eq!(parsed.max_len, built.max_len);
        // The parsed specification lowers to the same canonical DAGs as the
        // programmatically constructed one.
        for len in [0usize, 3, 64] {
            for at in [0usize, 1, 3, 4, 63] {
                assert_eq!(
                    parsed.output(len, at).expect("parsed lowering"),
                    built.output(len, at).expect("built lowering"),
                    "len {len} byte {at}"
                );
            }
        }
    }

    #[test]
    fn parser_rejects_bad_input() {
        assert!(parse_spec("abi output-input-len").is_err());
        assert!(parse_spec("length 0..=64").is_err());
        assert!(parse_spec("length 3..=2 abi output-input-len output[0..1] = zero").is_err());
        // The symbolic-length copy range lowers to input atoms at concrete
        // lengths, positionally identical to the enumeration it replaces.
        let spec = parse_spec("length 0..=64 abi output-input-len output[0..len] = input")
            .expect("copy range parses");
        for at in 0..3 {
            assert_eq!(
                spec.output(3, at).expect("lowered"),
                Bv::atom8(Region::Input, at),
                "position {at}"
            );
        }
        // positions outside the length are unassigned at that length
        assert!(spec.output(3, 3).is_err());
        // write prefix tracks the length-dependent bound per concrete length
        assert_eq!(spec.write_prefix(3), 3);
        assert_eq!(spec.write_prefix(64), 64);
        assert!(parse_spec(&BYTE_SUM_TEXT.replace("preserve", "freeze")).is_err());
        assert!(parse_spec(&BYTE_SUM_TEXT.replace("zext32", "sext32")).is_err());
    }

    #[test]
    fn input_slack_and_scratch_overlap_is_rejected() {
        // The input region reads [src, src+len+slack) while the scratch
        // arena sits at [src+len, src+len+scratch): positive slack overlaps
        // the two, and one byte cannot be both initialized read-only input
        // and uninitialized read-write scratch.
        let overlap = "length 0..=64
abi input-len
input slack 4
scratch len
result u32 = const32(0)
";
        let error = parse_spec(overlap).expect_err("slack+scratch must fail");
        assert!(
            error.contains("overlap"),
            "the rejection must name the overlap: {error}"
        );
        // Either one alone parses fine.
        let slack_only = "length 0..=64
abi input-len
input slack 4
result u32 = const32(0)
";
        parse_spec(slack_only).expect("slack alone parses");
        let scratch_only = "length 0..=64
abi input-len
scratch len
result u32 = const32(0)
";
        parse_spec(scratch_only).expect("scratch alone parses");
    }

    #[test]
    fn scaled_copy_and_scratch_overlap_is_rejected() {
        // The physical scratch arena begins at input+len, while
        // output[0..len*k] = input makes the input region len*k bytes long.
        // For k > 1 the scratch base lies inside the input extent: one byte
        // cannot be both immutable input and mutable scratch, and the audit's
        // allocation-separation reasoning relies on distinct regions.
        let overlap = "length 0..=64
abi output-input-len
scratch len
output[0..len * 2] = input
";
        let error = parse_spec(overlap).expect_err("scaled copy+scratch must fail");
        assert!(
            error.contains("overlap"),
            "the rejection must name the overlap: {error}"
        );
        let canonical = "length 0..=64
abi output-input-len
scratch len
output[0..len] = input
";
        parse_spec(canonical).expect("the canonical len copy is adjacent, not overlapping");
    }

    #[test]
    fn ranged_map_rule_binds_the_position() {
        // The up-filter reconstruction shape: output[k] = input[k] + previous[k]
        // byte-wise (wrapping mod 256 through zext32/add32/trunc8).
        let mapped = parse_spec(
            "length 0..=64 abi output-input-previous-len              output[0..len] = map(k, trunc8(add32(zext32(input(k)), zext32(previous(k)))))",
        )
        .expect("ranged map parses");
        // Position k lowers exactly like the per-position equation with k
        // substituted - the binding is the fold bind mechanism, and the
        // positional content must match structurally.
        for at in 0..4usize {
            let reference = parse_spec(&format!(
                "length 0..=64 abi output-input-previous-len                  output[{at}] = trunc8(add32(zext32(input({at})), zext32(previous({at}))))                  output[4..64] = zero"
            ))
            .expect("reference parses");
            assert_eq!(
                mapped.output(4, at).expect("map position lowers"),
                reference.output(4, at).expect("reference position lowers"),
                "position {at}"
            );
        }
        // Outside the length the positions are unassigned; the write prefix
        // tracks the length-dependent bound per concrete length.
        assert!(mapped.output(4, 4).is_err());
        assert_eq!(mapped.write_prefix(4), 4);
        assert_eq!(mapped.write_prefix(64), 64);
        // A map variable colliding with len or acc is rejected at parse time.
        assert!(parse_spec(
            "length 0..=64 abi output-input-previous-len              output[0..len] = map(len, trunc8(zext32(input(len))))"
        )
        .is_err());
        // An unbound position reference fails evaluation, not parsing.
        let stray = parse_spec(
            "length 0..=64 abi output-input-previous-len              output[0..len] = map(k, trunc8(add32(zext32(input(k)), zext32(input(j)))))",
        )
        .expect("stray variable parses");
        assert!(stray.output(4, 0).is_err());
    }

    #[test]
    fn sub_filter_lane_map_evaluates_per_position() {
        // The PNG sub reconstruction shape for bpp=1: output[k] is the
        // prefix sum of input bytes through position k, wrapping mod 256.
        // The lane fold is named through a def whose body mentions the
        // position variable - the definition expands ahead of binding.
        let mapped = parse_spec(
            "length 0..=64 abi output-input-len              def lane = fold(j, 0, k + 1, const32(0), add32(acc, zext32(input(j))))              output[0..len] = map(k, trunc8(lane))",
        )
        .expect("sub-filter spec parses");
        for at in 0..4usize {
            let reference = parse_spec(&format!(
                "length 0..=64 abi output-input-len                  output[{at}] = trunc8(fold(j, 0, {}, const32(0), add32(acc, zext32(input(j)))))                  output[4..64] = zero",
                at + 1
            ))
            .expect("reference parses");
            assert_eq!(
                mapped.output(4, at).expect("map position lowers"),
                reference.output(4, at).expect("reference position lowers"),
                "position {at}: positional content is the prefix sum through the position"
            );
        }
        assert!(mapped.output(4, 4).is_err());
        assert_eq!(mapped.write_prefix(4), 4);
    }

    /// The avg positional content halves the previous lane byte: position
    /// k is input[k] + floor(lane(k-1)/2) mod 256, chained.  Evaluation at
    /// concrete positions must reproduce exactly that recurrence - the
    /// and-mask and the one-bit shift are what the machine computes.
    #[test]
    fn avg_filter_lane_map_evaluates_per_position() {
        let mapped = parse_spec(
            "length 0..=64 abi output-input-len              def lane = fold(j, 0, k + 1, const32(0), add32(zext32(input(j)), shr32one(and32(acc, 255))))              output[0..len] = map(k, trunc8(lane))",
        )
        .expect("avg-filter spec parses");
        for at in 0..4usize {
            let reference = parse_spec(&format!(
                "length 0..=64 abi output-input-len                  output[{at}] = trunc8(fold(j, 0, {}, const32(0), add32(zext32(input(j)), shr32one(and32(acc, 255)))))                  output[4..64] = zero",
                at + 1
            ))
            .expect("reference parses");
            assert_eq!(
                mapped.output(4, at).expect("map position lowers"),
                reference.output(4, at).expect("reference position lowers"),
                "position {at}: positional content is the halving lane through the position"
            );
        }
        assert!(mapped.output(4, 4).is_err());
        assert_eq!(mapped.write_prefix(4), 4);
    }

    #[test]
    fn index_arithmetic_overflow_is_a_checked_error() {
        let empty = BTreeMap::new();
        for index in [
            Index::Add(Box::new(Index::Const(i64::MAX)), Box::new(Index::Const(1))),
            Index::Sub(Box::new(Index::Const(i64::MIN)), Box::new(Index::Const(1))),
            Index::Mul(Box::new(Index::Const(i64::MAX)), 2),
        ] {
            assert!(
                index.eval(0, &empty).is_err(),
                "overflowing index arithmetic must be a checked specification error: {index:?}"
            );
        }
    }

    #[test]
    fn index_arithmetic_evaluates() {
        let text = "
            length 4..=64 step 4
            abi output-input-len
            output[0] = trunc8(zext32(input(len - 1)))
            output[1] = trunc8(zext32(input((len - 4) / 1)))
            output[2..64] = zero
        ";
        // division is part of the index algebra (the rows2 width derivation
        // requires it); this parses and evaluates
        let divided = parse_spec(text).expect("division index spec parses");
        assert_eq!(divided.lengths().count(), 16);
        let ok = "
            length 4..=64 step 4
            abi output-input-len
            output[0] = trunc8(zext32(input(len - 1)))
            output[1] = trunc8(zext32(input(len * 1 - 4)))
            output[2..64] = zero
        ";
        let spec = parse_spec(ok).expect("scaled index spec parses");
        assert_eq!(spec.lengths().count(), 16);
        let input = [7u8; 64];
        let output = [0u8; 64];
        let byte0 = spec.output(8, 0).expect("len 8 byte 0");
        assert_eq!(byte0.eval(&input, &[], &output), Some(7));
    }

    #[test]
    fn fold_step_shapes_are_canonical() {
        // The lowered recurrence must be the same canonical DAG a hand-written
        // construction produces, so structural evidence matching applies.
        let spec = byte_sum_spec();
        let lowered = spec.output(2, 0).expect("len two lowers");
        let mut manual = Bv::const32(0);
        for i in 0..2 {
            let byte = Bv::atom8(Region::Input, i).zext32().expect("atom width 8");
            manual = Bv::add32(&manual, &byte).expect("width 32 addition");
        }
        let manual = manual.trunc8().expect("width 32 truncation");
        assert_eq!(lowered, manual);
    }
}
