//! Typed logical expressions for inductive verification (Stage 3, item B1).
//!
//! This module is the verification-internal logic: it is NOT the bounded
//! surface specification language in `spec.rs`.  The design decisions fixed
//! in `docs/generalization-design.md` are enforced by construction:
//!
//! - `Nat` is mathematical and never wraps; `Bv` sorts wrap at their width.
//!   The two are never silently identified — conversion is explicit.
//! - Natural subtraction is the exact mathematical operation and is partial:
//!   `a - b` is meaningful only where `b <= a`.  It is never saturating
//!   (monus) subtraction.  Uses must discharge that guard; hypotheses that
//!   have been established as facts carry the definedness with them.
//! - Linear natural arithmetic is decided by normalization to a canonical
//!   linear form, so equality/inequality checking is solver-less.
//! - Substitution is capture-avoiding; fold bindings are explicit.
//!
//! The term representation itself retired with the arena migration: terms
//! are hash-consed nodes in the global construction arena (`arena.rs`), and
//! the decision machinery operates on arena ids (`arena_logic.rs`).  What
//! remains here is the shared vocabulary both worlds are typed in.

use std::fmt;

/// The sorts of the logic.  `Nat` is the mathematical natural numbers used
/// for lengths, indices and termination measures.  `Bv8/32/64` are machine
/// bitvectors with wrapping arithmetic at exactly their width.
#[derive(
    Debug, Clone, Copy, Eq, PartialEq, Ord, PartialOrd, Hash, serde::Serialize, serde::Deserialize,
)]
pub enum Sort {
    Nat,
    Bv8,
    Bv32,
    Bv64,
}

impl Sort {
    pub fn bv_width(self) -> Option<u32> {
        match self {
            Self::Bv8 => Some(8),
            Self::Bv32 => Some(32),
            Self::Bv64 => Some(64),
            Self::Nat => None,
        }
    }
}

impl fmt::Display for Sort {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::Nat => write!(f, "Nat"),
            Self::Bv8 => write!(f, "BV<8>"),
            Self::Bv32 => write!(f, "BV<32>"),
            Self::Bv64 => write!(f, "BV<64>"),
        }
    }
}

/// The three-valued outcome of a solver-less comparison decision.
#[derive(Debug, Clone, Copy, Eq, PartialEq)]
pub enum Decision {
    True,
    False,
    Unknown,
}
