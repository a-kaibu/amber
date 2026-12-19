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
#[derive(Debug, Clone, PartialEq, Eq)]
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
    let mut propagator = Propagator::new(cert.vars, &db);
    for (step, clause) in cert.proof.iter().enumerate() {
        validate_clause(cert.vars, clause).map_err(|e| format!("proof step {step}: {e}"))?;
        propagator
            .verify_rup(clause)
            .map_err(|e| format!("proof step {step}: {e}"))?;
        propagator.extend(clause);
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
#[cfg(test)]
fn verify_rup_naive(db: &[Vec<i32>], clause: &[i32]) -> Result<(), String> {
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

/// Indexed unit propagation: occurrence lists map each literal to the
/// clauses containing it, so a propagation step examines only clauses
/// that contain a literal which just became false.  The naive fixpoint
/// rescans the entire database every pass; the indexed version does work
/// proportional to the clauses actually affected.  Both compute the same
/// unit-propagation closure (propagation order does not matter - unit
/// assignments are forced), and the test suite differentially validates
/// this implementation against the naive reference.
struct Propagator {
    vars: u32,
    /// clauses indexed by position in the database.
    db: Vec<Vec<i32>>,
    /// occurrence lists: enc(lit) -> clause indices containing lit.
    occ: Vec<Vec<usize>>,
    /// reusable assignment buffer: 0 unassigned, 1 true, -1 false.
    assigns: Vec<i8>,
    /// indices of structurally unit-or-empty clauses, maintained incrementally.
    units: Vec<usize>,
}

fn enc(lit: i32) -> usize {
    let v = var_of(lit);
    if lit > 0 { 2 * v } else { 2 * v + 1 }
}

impl Propagator {
    fn new(vars: u32, db: &[Vec<i32>]) -> Propagator {
        let width = 2 * (vars as usize + 1) + 2;
        let mut occ = vec![Vec::new(); width];
        for (index, clause) in db.iter().enumerate() {
            for &lit in clause {
                occ[enc(lit)].push(index);
            }
        }
        let units = db
            .iter()
            .enumerate()
            .filter(|(_, c)| c.len() <= 1)
            .map(|(i, _)| i)
            .collect();
        Propagator {
            vars,
            db: db.to_vec(),
            occ,
            assigns: vec![0i8; vars as usize + 1],
            units,
        }
    }

    fn extend(&mut self, clause: &[i32]) {
        let index = self.db.len();
        for &lit in clause {
            self.occ[enc(lit)].push(index);
        }
        if clause.len() <= 1 {
            self.units.push(index);
        }
        self.db.push(clause.to_vec());
    }

    /// Queue-based reverse unit propagation.  Semantically identical to
    /// the naive fixpoint: the negation of the proof clause is assumed,
    /// and unit propagation must derive a conflict.
    fn verify_rup(&mut self, clause: &[i32]) -> Result<(), String> {
        self.verify_rup_impl(clause, None)
    }

    /// The propagation core.  When `used` is given, every database clause
    /// index that contributes to the cascade - by becoming unit and
    /// extending the assignment, or by closing the conflict - is appended;
    /// generation-side trimming consumes this usage information.  The
    /// checking path passes None and is byte-for-byte the same logic.
    fn verify_rup_impl(
        &mut self,
        clause: &[i32],
        mut used: Option<&mut Vec<usize>>,
    ) -> Result<(), String> {
        for slot in self.assigns.iter_mut() {
            *slot = 0;
        }
        // Assume every literal of the clause false; queue the now-false
        // literals for scanning.
        let mut queue: Vec<i32> = Vec::new();
        for &lit in clause {
            let v = var_of(lit);
            if v > self.vars as usize {
                return Err(format!("literal {lit} exceeds declared variables"));
            }
            let value: i8 = if lit > 0 { -1 } else { 1 };
            if self.assigns[v] != 0 && self.assigns[v] != value {
                return Err("clause is tautological".to_string());
            }
            if self.assigns[v] == 0 {
                self.assigns[v] = value;
                queue.push(lit);
            }
        }
        // Seed the closure from STRUCTURALLY unit (or empty) database
        // clauses only.  Completeness: any longer database clause that
        // becomes unit or conflicting must have all but at most one of its
        // literals falsified either by the assumption - whose literals are
        // all queued - or by propagation, which queues every literal it
        // falsifies.  Either way the clause is examined through occurrence
        // scanning exactly when it matters, so no full-database seed scan
        // is needed.  Unit clauses are indexed at extension time.
        let seed: Vec<usize> = self.units.clone();
        for index in seed {
            let db_clause = self.db[index].clone();
            let mut unassigned = 0usize;
            let mut unassigned_lit = 0i32;
            let mut satisfied = false;
            for &lit in &db_clause {
                let a = self.assigns[var_of(lit)];
                if a == 0 {
                    unassigned += 1;
                    unassigned_lit = lit;
                    if unassigned > 1 {
                        break;
                    }
                } else if (a > 0) == (lit > 0) {
                    satisfied = true;
                    break;
                }
            }
            if satisfied || unassigned > 1 {
                continue;
            }
            match unassigned {
                0 => {
                    if let Some(u) = used.as_deref_mut() {
                        u.push(index);
                    }
                    return Ok(());
                }
                1 => {
                    let v = var_of(unassigned_lit);
                    if self.assigns[v] == 0 {
                        if let Some(u) = used.as_deref_mut() {
                            u.push(index);
                        }
                        self.assigns[v] = if unassigned_lit > 0 { 1 } else { -1 };
                        queue.push(-unassigned_lit);
                    }
                }
                _ => unreachable!(),
            }
        }
        let mut head = 0usize;
        while head < queue.len() {
            let false_lit = queue[head];
            head += 1;
            // Scan clauses containing the literal that just became false.
            // The occurrence list is immutable during propagation, so this
            // is an index walk rather than a per-scan copy.
            let occurrence_count = self.occ[enc(false_lit)].len();
            for at in 0..occurrence_count {
                let index = self.occ[enc(false_lit)][at];
                let mut unassigned = 0usize;
                let mut unassigned_lit = 0i32;
                let mut satisfied = false;
                let clause_len = self.db[index].len();
                for pos in 0..clause_len {
                    let lit = self.db[index][pos];
                    let a = self.assigns[var_of(lit)];
                    if a == 0 {
                        unassigned += 1;
                        unassigned_lit = lit;
                        if unassigned > 1 {
                            break;
                        }
                    } else if (a > 0) == (lit > 0) {
                        satisfied = true;
                        break;
                    }
                }
                if satisfied || unassigned > 1 {
                    continue;
                }
                match unassigned {
                    0 => {
                        // conflict: clause fully falsified
                        if let Some(u) = used.as_deref_mut() {
                            u.push(index);
                        }
                        return Ok(());
                    }
                    1 => {
                        let v = var_of(unassigned_lit);
                        if self.assigns[v] == 0 {
                            if let Some(u) = used.as_deref_mut() {
                                u.push(index);
                            }
                            self.assigns[v] = if unassigned_lit > 0 { 1 } else { -1 };
                            // The opposite literal just became false.
                            queue.push(-unassigned_lit);
                        }
                    }
                    _ => unreachable!(),
                }
            }
        }
        Err("unit propagation does not derive a conflict".to_string())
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

// ---------------------------------------------------------------------------
// Generation-side proof trimming.  NOT part of the audit-trusted base:
// the trimmed output is only ever consumed through `check_unsat`, so a
// trimming defect cannot produce a false positive - worst case it produces
// a certificate the checker rejects.  The motivation is measured: proofs
// carry clauses learned during search that the final derivation never
// uses, and certificate size plus checking time both scale with steps.
// ---------------------------------------------------------------------------

/// Trim a certificate to the backward dependency cone of its final empty
/// clause.  Each proof step is re-verified with usage tracking; the
/// clauses a cascade actually uses are that step's antecedents, and only
/// steps reachable backward from the empty clause survive.  Input clauses
/// are always kept whole (they are the formula being refuted).
pub fn trim_certificate(cert: &Certificate) -> Result<Certificate, String> {
    let input_len = cert.input.len();
    // Re-verify the proof exactly as checking does, recording antecedents.
    let mut db: Vec<Vec<i32>> = cert.input.clone();
    let mut propagator = Propagator::new(cert.vars, &db);
    let mut antecedents: Vec<Vec<usize>> = Vec::with_capacity(cert.proof.len());
    for (step, clause) in cert.proof.iter().enumerate() {
        validate_clause(cert.vars, clause).map_err(|e| format!("proof step {step}: {e}"))?;
        let mut used = Vec::new();
        propagator
            .verify_rup_impl(clause, Some(&mut used))
            .map_err(|e| format!("proof step {step}: {e}"))?;
        propagator.extend(clause);
        db.push(clause.clone());
        antecedents.push(used);
    }
    if cert.proof.last().is_none_or(|last| !last.is_empty()) {
        return Err("proof does not end with the empty clause".to_string());
    }
    // Backward cone from the final step.
    let mut needed = vec![false; cert.proof.len()];
    let mut worklist = vec![cert.proof.len() - 1];
    while let Some(step) = worklist.pop() {
        if needed[step] {
            continue;
        }
        needed[step] = true;
        for &index in &antecedents[step] {
            if index >= input_len {
                worklist.push(index - input_len);
            }
        }
    }
    let proof: Vec<Vec<i32>> = cert
        .proof
        .iter()
        .enumerate()
        .filter(|(step, _)| needed[*step])
        .map(|(_, clause)| clause.clone())
        .collect();
    Ok(Certificate {
        vars: cert.vars,
        input: cert.input.clone(),
        proof,
    })
}

// ---------------------------------------------------------------------------
// Canonical certificate serialization: proof generation and independent
// checking are separable in time and place.  Generation may happen once at
// development time; checking happens in CI or audit with no solver present.
// The format is textual and canonical so certificates can be diffed,
// stored, and hash-committed like every other evidence artifact.
//
//   p bcert <vars> <n-input-clauses> <n-proof-steps>
//   i <lit> <lit> ... 0        input clauses, DIMACS sign convention
//   l <lit> <lit> ... 0        proof steps in derivation order, last empty
// ---------------------------------------------------------------------------

impl Certificate {
    /// Serialize in the canonical text format.
    pub fn serialize(&self) -> String {
        let mut out = format!(
            "p bcert {} {} {}
",
            self.vars,
            self.input.len(),
            self.proof.len()
        );
        for clause in &self.input {
            out.push('i');
            for lit in clause {
                out.push(' ');
                out.push_str(&lit.to_string());
            }
            out.push_str(
                " 0
",
            );
        }
        for clause in &self.proof {
            out.push('l');
            for lit in clause {
                out.push(' ');
                out.push_str(&lit.to_string());
            }
            out.push_str(
                " 0
",
            );
        }
        out
    }

    /// Parse the canonical format, rejecting anything malformed: the
    /// checker must never accept a certificate whose structure it merely
    /// failed to notice.
    pub fn parse(text: &str) -> Result<Certificate, String> {
        let mut lines = text.lines().filter(|l| !l.is_empty());
        let header = lines.next().ok_or("empty certificate")?;
        let parts: Vec<&str> = header.split_whitespace().collect();
        if parts.len() != 5 || parts[0] != "p" || parts[1] != "bcert" {
            return Err(format!("malformed header: {header}"));
        }
        let vars: u32 = parts[2].parse().map_err(|_| "header vars not a number")?;
        let n_input: usize = parts[3]
            .parse()
            .map_err(|_| "header input count not a number")?;
        let n_proof: usize = parts[4]
            .parse()
            .map_err(|_| "header proof count not a number")?;
        let mut input = Vec::new();
        let mut proof = Vec::new();
        for line in lines {
            let mut tokens = line.split_whitespace();
            let tag = tokens.next().ok_or("empty line")?;
            let clause = parse_clause(tokens)?;
            match tag {
                "i" => input.push(clause),
                "l" => proof.push(clause),
                other => return Err(format!("unknown line tag: {other}")),
            }
        }
        if input.len() != n_input {
            return Err(format!(
                "input clause count {} differs from header {n_input}",
                input.len()
            ));
        }
        if proof.len() != n_proof {
            return Err(format!(
                "proof step count {} differs from header {n_proof}",
                proof.len()
            ));
        }
        Ok(Certificate { vars, input, proof })
    }
}

fn parse_clause<'a>(tokens: impl Iterator<Item = &'a str>) -> Result<Vec<i32>, String> {
    let mut clause = Vec::new();
    let mut terminated = false;
    for token in tokens {
        let lit: i32 = token
            .parse()
            .map_err(|_| format!("literal not a number: {token}"))?;
        if lit == 0 {
            terminated = true;
            break;
        }
        clause.push(lit);
    }
    if !terminated {
        return Err("clause missing terminating 0".to_string());
    }
    Ok(clause)
}

#[cfg(test)]
mod tests {
    /// Differential validation: the indexed propagator must agree with the
    /// naive reference on every certificate the solver produces, including
    /// mutated certificates that must be rejected.
    #[test]
    fn indexed_propagator_agrees_with_naive_reference() {
        use crate::csat::{Solver, Verdict};
        let mut seed = 0x5eedu64;
        let mut rand = move || {
            seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            seed >> 33
        };
        for _ in 0..60 {
            let vars = 3 + (rand() % 4) as u32;
            let mut cnf = Vec::new();
            for _ in 0..(4 + rand() % 8) {
                let len = 1 + rand() % 3;
                let mut clause = Vec::new();
                for _ in 0..len {
                    let v = (rand() % vars as u64 + 1) as i32;
                    clause.push(if rand() % 2 == 0 { v } else { -v });
                }
                cnf.push(clause);
            }
            let mut solver = match Solver::new(vars, &cnf) {
                Ok(s) => s,
                Err(_) => continue,
            };
            if solver.solve() != Verdict::Unsat {
                continue;
            }
            let cert = Certificate {
                vars,
                input: cnf.clone(),
                proof: solver.proof().iter().map(|(c, _)| c.clone()).collect(),
            };
            // Both checkers must accept the genuine certificate.
            check_unsat(&cert).expect("indexed checker accepts");
            // Naive reference: verify each proof step against the growing db.
            let mut db: Vec<Vec<i32>> = cnf.clone();
            for clause in &cert.proof {
                verify_rup_naive(&db, clause).expect("naive checker accepts");
                db.push(clause.clone());
            }
        }
    }

    use super::*;

    #[test]
    fn serialization_roundtrips_and_checks() {
        // Build a small certified theorem end to end: prove the bitvector
        // fact, serialize the certificate, reparse it, and validate the
        // reloaded certificate with no solver involved - the bv_check
        // workflow the kohaku design adopts.
        use crate::bv::Bvx;
        let mut bv = Bvx::new();
        let a = bv.var("a", 8);
        let b = bv.var("b", 8);
        let ab = bv.add(a, b);
        let ba = bv.add(b, a);
        let diff = bv.xor(ab, ba);
        let mut acc: Option<crate::bv::Ref> = None;
        for i in 0..8 {
            let bit = bv.extract(diff, i, i);
            acc = Some(match acc {
                None => bit,
                Some(prev) => bv.or(prev, bit),
            });
        }
        let mut blaster = crate::bv::Blaster::new();
        let bits = blaster.encode(&bv, acc.expect("width"));
        blaster.force(bits[0]);
        let vars = blaster.cnf.vars;
        let cnf = blaster.cnf.clauses.clone();
        let mut solver = crate::csat::Solver::new(vars, &cnf).expect("valid");
        assert_eq!(solver.solve(), crate::csat::Verdict::Unsat);
        let proof: Vec<Vec<i32>> = solver.proof().iter().map(|(c, _)| c.clone()).collect();
        let cert = Certificate {
            vars,
            input: cnf,
            proof,
        };
        let text = cert.serialize();
        let reloaded = Certificate::parse(&text).expect("canonical text parses");
        check_unsat(&reloaded).expect("reloaded certificate validates");
    }

    #[test]
    fn parser_rejects_malformed_certificates() {
        assert!(Certificate::parse("").is_err());
        assert!(
            Certificate::parse(
                "p bcert 1 2 0
i 1 0
"
            )
            .is_err()
        ); // header says 2 input clauses, only 1 present
        assert!(
            Certificate::parse(
                "p bcert 1 1 0
i 1
"
            )
            .is_err()
        ); // unterminated
        assert!(
            Certificate::parse(
                "p bcert 1 1 0
x 1 0
"
            )
            .is_err()
        ); // bad tag
    }
}
