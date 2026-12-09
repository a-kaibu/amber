//! Independent checker for clausal proofs of unsatisfiability.
//!
//! This is part of the audit-trusted base: small, deterministic, and free
//! of any solver machinery.  A certificate is a sequence of clauses; each
//! clause must be verifiable by reverse unit propagation (RUP) over the
//! input formula plus all previously verified clauses: assuming the
//! negation of the new clause and closing under unit propagation must
//! derive a conflict.  The final clause must be empty, which proves the
//! input formula unsatisfiable.
//!
//! The checker deliberately ignores any antecedent hints the producer may
//! attach: it validates against the full preceding clause database, so the
//! soundness argument depends only on this file's propagation loop.
//!
//! The format is the addition half of LRAT (no deletion, no RAT); since
//! the proof producer never deletes clauses, RUP verification is the
//! complete correctness condition.

fn var_of(lit: i32) -> usize {
    lit.unsigned_abs() as usize
}

/// A clausal proof certificate: the input formula plus the sequence of
/// learned clauses in derivation order, ending with the empty clause.
pub struct Certificate {
    pub vars: u32,
    pub input: Vec<Vec<i32>>,
    pub proof: Vec<Vec<i32>>,
}

/// Validate a certificate.  Returns Ok(()) exactly when the input formula
/// is proven unsatisfiable by the attached derivation.
pub fn check_unsat(cert: &Certificate) -> Result<(), String> {
    // The clause database: input clauses first, then verified proof steps.
    let mut db: Vec<Vec<i32>> = Vec::new();
    for (index, clause) in cert.input.iter().enumerate() {
        validate_clause(cert.vars, clause).map_err(|e| format!("input clause {index}: {e}"))?;
        db.push(clause.clone());
    }
    if cert.proof.is_empty() {
        return Err("proof is empty: no derivation steps".to_string());
    }
    for (step, clause) in cert.proof.iter().enumerate() {
        validate_clause(cert.vars, clause).map_err(|e| format!("proof step {step}: {e}"))?;
        verify_rup(&db, clause).map_err(|e| format!("proof step {step}: {e}"))?;
        db.push(clause.clone());
    }
    let last = cert.proof.last().expect("nonempty proof");
    if !last.is_empty() {
        return Err("proof does not end with the empty clause".to_string());
    }
    Ok(())
}

fn validate_clause(vars: u32, clause: &[i32]) -> Result<(), String> {
    for &lit in clause {
        if lit == 0 {
            return Err("literal 0 is not a variable".to_string());
        }
        if var_of(lit) > vars as usize {
            return Err(format!("literal {lit} exceeds declared variables {vars}"));
        }
    }
    Ok(())
}

/// Reverse unit propagation: assume every literal of `clause` false and
/// close under unit propagation over `db`.  Verifies when some database
/// clause becomes fully falsified (a conflict).
///
/// The propagation is a naive fixpoint scan - quadratic in the worst case
/// but small, obviously terminating (every pass either extends the
/// assignment or stops), and independent of any solver data structure.
fn verify_rup(db: &[Vec<i32>], clause: &[i32]) -> Result<(), String> {
    // assignments: 0 unassigned, 1 true, -1 false, indexed by variable.
    let size = db
        .iter()
        .chain(std::iter::once(&clause.to_vec()))
        .flat_map(|c| c.iter())
        .map(|l| var_of(*l))
        .max()
        .unwrap_or(0);
    let mut assigns = vec![0i8; size + 1];
    // Assume the negation of each literal: literal l false means variable
    // assigned opposite to the sign of l.
    for &lit in clause {
        let v = var_of(lit);
        let value: i8 = if lit > 0 { -1 } else { 1 };
        if assigns[v] != 0 && assigns[v] != value {
            // The clause contains a variable in both polarities, so its
            // negation is impossible to satisfy - the clause is a tautology
            // and RUP verification is meaningless.  Reject rather than
            // vacuously accept.
            return Err("clause is tautological".to_string());
        }
        assigns[v] = value;
    }
    // Fixpoint propagation.
    loop {
        let mut extended = false;
        for db_clause in db.iter() {
            let mut unassigned = 0usize;
            let mut unassigned_lit = 0i32;
            let mut satisfied = false;
            for &lit in db_clause {
                let a = assigns[var_of(lit)];
                if a == 0 {
                    unassigned += 1;
                    unassigned_lit = lit;
                } else if (a > 0) == (lit > 0) {
                    satisfied = true;
                    break;
                }
            }
            if satisfied {
                continue;
            }
            match unassigned {
                0 => return Ok(()), // conflict: clause fully falsified
                1 => {
                    let v = var_of(unassigned_lit);
                    if assigns[v] == 0 {
                        assigns[v] = if unassigned_lit > 0 { 1 } else { -1 };
                        extended = true;
                    }
                }
                _ => {}
            }
        }
        if !extended {
            return Err("unit propagation does not derive a conflict".to_string());
        }
    }
}

/// Validate a SAT witness: every input clause must have a true literal
/// under the model.  This is the soundness check for positive verdicts -
/// the solver's claim means nothing until the model validates here.
pub fn check_model(vars: u32, input: &[Vec<i32>], model: &[bool]) -> Result<(), String> {
    if model.len() <= vars as usize {
        return Err("model does not cover all variables".to_string());
    }
    for (index, clause) in input.iter().enumerate() {
        let mut satisfied = false;
        for &lit in clause {
            let v = var_of(lit);
            if v >= model.len() {
                return Err(format!("clause {index}: literal {lit} outside model"));
            }
            if model[v] == (lit > 0) {
                satisfied = true;
                break;
            }
        }
        if !satisfied {
            return Err(format!("input clause {index} falsified by the model"));
        }
    }
    Ok(())
}
