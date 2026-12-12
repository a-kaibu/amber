//! A small CDCL SAT solver with proof emission.  Proof-generation tooling
//! only: never part of the audit-trusted base.  Soundness never depends on
//! this file being correct - a wrong UNSAT proof is rejected by the
//! independent checker in `lrat.rs`, and a wrong SAT verdict is caught by
//! validating the model against the input CNF at the call site.
//!
//! Textbook CDCL: two-watched literals, first-UIP learning with
//! non-chronological backtracking, phase saving, and VSIDS-style activity
//! bumping.  Every learned clause is emitted with the ids of the reason
//! clauses used in its resolution derivation.  The independent checker
//! validates each step by reverse unit propagation over the full preceding
//! clause database, so the soundness argument does not rely on the
//! antecedent order emitted here.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    Sat,
    Unsat,
}

fn var_of(lit: i32) -> usize {
    lit.unsigned_abs() as usize
}

/// Watch-list index: positive literals even, negative odd.
fn lit_index(lit: i32) -> usize {
    let v = var_of(lit);
    if lit > 0 { 2 * v } else { 2 * v + 1 }
}

pub struct Solver {
    /// Input clauses first, then learned clauses in emission order.
    /// Clause ids in the proof are 1-based positions in this vector.
    clauses: Vec<Vec<i32>>,
    input_len: usize,
    vars: usize,
    assigns: Vec<i8>,
    level: Vec<u32>,
    /// Reason clause index+1 into `clauses`, or 0 for decisions.
    reason: Vec<usize>,
    decision_level: u32,
    trail: Vec<i32>,
    trail_lim: Vec<usize>,
    /// Propagation scan position within the trail.
    propagated: usize,
    watches: Vec<Vec<usize>>,
    activity: Vec<f64>,
    phase: Vec<bool>,
    bump: f64,
    /// Proof trace: (clause literals, reason clause ids in resolution
    /// order) for every learned clause.  A proven-UNSAT run ends with the
    /// empty clause.
    proof: Vec<(Vec<i32>, Vec<u64>)>,
}

impl Solver {
    pub fn new(vars: u32, input: &[Vec<i32>]) -> Result<Solver, String> {
        let n = vars as usize;
        for clause in input {
            for &lit in clause {
                if lit == 0 || var_of(lit) > n {
                    return Err(format!("literal {lit} out of range 1..={n}"));
                }
            }
        }
        let mut s = Solver {
            clauses: input.to_vec(),
            input_len: input.len(),
            vars: n,
            assigns: vec![0; n + 1],
            level: vec![0; n + 1],
            reason: vec![0; n + 1],
            decision_level: 0,
            trail: Vec::new(),
            trail_lim: Vec::new(),
            propagated: 0,
            watches: vec![Vec::new(); 2 * n + 2],
            activity: vec![0.0; n + 1],
            phase: vec![true; n + 1],
            bump: 1.0,
            proof: Vec::new(),
        };
        // Seed activity so early branching is deterministic.
        for clause in input {
            for &lit in clause {
                s.activity[var_of(lit)] += 1.0;
            }
        }
        for index in 0..input.len() {
            let clause = s.clauses[index].clone();
            if clause.is_empty() {
                continue;
            }
            let first = clause[0];
            s.watches[lit_index(first)].push(index);
            if clause.len() > 1 {
                let second = clause[1];
                s.watches[lit_index(second)].push(index);
            }
        }
        Ok(s)
    }

    pub fn proof(&self) -> &[(Vec<i32>, Vec<u64>)] {
        &self.proof
    }

    /// Model for a SAT verdict, 1-based variable indexing.
    pub fn model(&self) -> Vec<bool> {
        (0..=self.vars).map(|v| self.assigns[v] >= 0).collect()
    }

    fn value(&self, lit: i32) -> i8 {
        let a = self.assigns[var_of(lit)];
        if a == 0 {
            return 0;
        }
        if (a > 0) == (lit > 0) { 1 } else { -1 }
    }

    fn enqueue(&mut self, lit: i32, reason: usize) {
        let v = var_of(lit);
        if self.assigns[v] != 0 {
            return;
        }
        self.assigns[v] = if lit > 0 { 1 } else { -1 };
        self.level[v] = self.decision_level;
        self.reason[v] = reason;
        self.phase[v] = lit > 0;
        self.trail.push(lit);
    }

    /// Standard two-watched-literal propagation.  Invariant: the literals
    /// at positions 0 and 1 of every clause of length >= 2 are exactly the
    /// watched ones, and the literal a clause propagated is kept at
    /// position 0 (both are MiniSat conventions).  Returns the conflicting
    /// clause index when one is found.
    fn propagate(&mut self) -> Option<usize> {
        while self.propagated < self.trail.len() {
            let lit = self.trail[self.propagated];
            self.propagated += 1;
            // Clauses watching `-lit` have a watched literal that just
            // became false.
            let watch_list = lit_index(-lit);
            let mut scan = 0;
            while scan < self.watches[watch_list].len() {
                let clause_index = self.watches[watch_list][scan];
                let len = self.clauses[clause_index].len();
                if len == 1 {
                    scan += 1;
                    continue;
                }
                // Put the false watched literal at position 1 so position 0
                // is the other watched literal.
                if self.clauses[clause_index][0] == -lit {
                    self.clauses[clause_index].swap(0, 1);
                }
                debug_assert_eq!(self.clauses[clause_index][1], -lit);
                let other = self.clauses[clause_index][0];
                if self.value(other) == 1 {
                    scan += 1;
                    continue;
                }
                // Find a replacement literal at position >= 2 that is not
                // false.
                let mut replacement: Option<usize> = None;
                for pos in 2..len {
                    if self.value(self.clauses[clause_index][pos]) != -1 {
                        replacement = Some(pos);
                        break;
                    }
                }
                if let Some(pos) = replacement {
                    let new_lit = self.clauses[clause_index][pos];
                    self.clauses[clause_index].swap(1, pos);
                    self.watches[watch_list].swap_remove(scan);
                    self.watches[lit_index(new_lit)].push(clause_index);
                    // A different clause swapped into `scan`; re-examine it.
                    continue;
                }
                scan += 1;
                if self.value(other) == -1 {
                    return Some(clause_index);
                }
                self.enqueue(other, clause_index + 1);
            }
        }
        None
    }

    fn backtrack(&mut self, level: u32) {
        if self.decision_level <= level {
            return;
        }
        let cut = self.trail_lim[level as usize];
        while self.trail.len() > cut {
            let lit = self.trail.pop().expect("trail nonempty above limit");
            let v = var_of(lit);
            self.assigns[v] = 0;
            self.reason[v] = 0;
        }
        self.trail_lim.truncate(level as usize);
        if self.propagated > cut {
            self.propagated = cut;
        }
        self.decision_level = level;
    }

    fn bump_var(&mut self, v: usize) {
        self.activity[v] += self.bump;
        if self.activity[v] > 1e100 {
            for a in self.activity.iter_mut() {
                *a *= 1e-100;
            }
            self.bump *= 1e-100;
        }
    }

    /// First-UIP conflict analysis, following the MiniSat structure.
    /// Returns (learned clause with the asserting literal at position 0,
    /// backjump level) and records the proof step.
    fn analyze(&mut self, conflict: usize) -> (Vec<i32>, u32) {
        let mut learned: Vec<i32> = vec![0];
        let mut seen = vec![false; self.vars + 1];
        let mut antecedents: Vec<u64> = Vec::new();
        let mut counter = 0usize;
        let mut pivot: i32 = 0;
        let mut scan = self.trail.len();
        let mut clause_index = conflict;
        loop {
            let clause = self.clauses[clause_index].clone();
            // The conflict clause is not a resolution antecedent for the
            // purposes of the RUP chain ordering here; reason clauses are.
            if pivot != 0 {
                antecedents.push((clause_index + 1) as u64);
            }
            // Reason clauses keep the propagated literal at position 0,
            // which is the pivot being resolved away - skip it.
            let start = if pivot == 0 { 0 } else { 1 };
            for &q in &clause[start..] {
                let v = var_of(q);
                if seen[v] || self.level[v] == 0 {
                    continue;
                }
                seen[v] = true;
                self.bump_var(v);
                if self.level[v] == self.decision_level {
                    counter += 1;
                } else {
                    learned.push(q);
                }
            }
            // Walk the trail backwards to the most recently assigned seen
            // variable at the current decision level.
            loop {
                scan -= 1;
                let lit = self.trail[scan];
                if seen[var_of(lit)] {
                    break;
                }
            }
            pivot = self.trail[scan];
            let pv = var_of(pivot);
            seen[pv] = false;
            counter -= 1;
            if counter == 0 {
                break;
            }
            let r = self.reason[pv];
            debug_assert!(
                r != 0,
                "non-UIP literal at decision level must have a reason"
            );
            clause_index = r - 1;
        }
        learned[0] = -pivot;
        let mut level = 0;
        for &lit in &learned[1..] {
            let l = self.level[var_of(lit)];
            if l > level {
                level = l;
            }
        }
        self.proof.push((learned.clone(), antecedents));
        (learned, level)
    }

    fn decide(&mut self) -> bool {
        let mut best = 0usize;
        let mut best_activity = -1.0;
        for v in 1..=self.vars {
            if self.assigns[v] == 0 && self.activity[v] > best_activity {
                best_activity = self.activity[v];
                best = v;
            }
        }
        if best == 0 {
            return false;
        }
        self.decision_level += 1;
        self.trail_lim.push(self.trail.len());
        let lit = if self.phase[best] {
            best as i32
        } else {
            -(best as i32)
        };
        self.enqueue(lit, 0);
        true
    }

    fn add_learned(&mut self, clause: &[i32]) -> usize {
        let index = self.clauses.len();
        self.watches[lit_index(clause[0])].push(index);
        if clause.len() > 1 {
            self.watches[lit_index(clause[1])].push(index);
        }
        self.clauses.push(clause.to_vec());
        index
    }

    /// Solve the input CNF.  On UNSAT the proof trace ends with the empty
    /// clause; the independent checker validates every step.
    pub fn solve(&mut self) -> Verdict {
        if self.clauses[..self.input_len].iter().any(|c| c.is_empty()) {
            self.proof.push((Vec::new(), Vec::new()));
            return Verdict::Unsat;
        }
        // Enqueue input units at level zero one at a time, detecting
        // contradictions as they arise: a unit already falsified by an
        // earlier unit is a level-zero conflict.
        let units: Vec<(usize, i32)> = self.clauses[..self.input_len]
            .iter()
            .enumerate()
            .filter(|(_, c)| c.len() == 1)
            .map(|(i, c)| (i, c[0]))
            .collect();
        for (index, lit) in units {
            if self.value(lit) == -1 {
                self.proof.push((Vec::new(), Vec::new()));
                return Verdict::Unsat;
            }
            self.enqueue(lit, index + 1);
        }
        // Geometric restart schedule.  CDCL without restarts is
        // heavy-tailed: a bad early decision ordering can dominate the
        // entire run, while restarting reorders decisions under the
        // activity the conflicts themselves taught.  Learned clauses
        // persist across restarts, so no inference is lost - the proof
        // log is unaffected because restarts only unassign, never forget.
        let mut conflicts = 0usize;
        let mut restart_limit = 64usize;
        loop {
            match self.propagate() {
                Some(conflict) => {
                    if self.decision_level == 0 {
                        // The final proof step is the empty clause; RUP
                        // validation of it replays level-zero propagation.
                        self.proof.push((Vec::new(), Vec::new()));
                        return Verdict::Unsat;
                    }
                    conflicts += 1;
                    if conflicts >= restart_limit {
                        self.backtrack(0);
                        conflicts = 0;
                        restart_limit = restart_limit + restart_limit / 2;
                        continue;
                    }
                    let (learned, level) = self.analyze(conflict);
                    let index = self.add_learned(&learned);
                    self.backtrack(level);
                    self.enqueue(learned[0], index + 1);
                    self.bump *= 1.05;
                }
                None => {
                    if !self.decide() {
                        return Verdict::Sat;
                    }
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn brute_force_sat(vars: u32, clauses: &[Vec<i32>]) -> bool {
        let n = vars;
        for mask in 0u64..(1u64 << n) {
            let mut all = true;
            for clause in clauses {
                let mut satisfied = false;
                for &lit in clause {
                    let v = lit.unsigned_abs();
                    let positive = (mask >> (v - 1)) & 1 == 1;
                    if positive == (lit > 0) {
                        satisfied = true;
                        break;
                    }
                }
                if !satisfied {
                    all = false;
                    break;
                }
            }
            if all {
                return true;
            }
        }
        false
    }

    /// Simple deterministic PRNG (xorshift) so tests are reproducible.
    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        fn below(&mut self, n: u64) -> u64 {
            self.next() % n
        }
    }

    #[test]
    fn solver_matches_brute_force_on_random_instances() {
        let mut rng = Rng(0x9E3779B97F4A7C15);
        let mut unsat_checked = 0usize;
        let mut sat_checked = 0usize;
        for _case in 0..300 {
            let vars = 2 + rng.below(5) as u32; // 2..=6
            let clause_count = 1 + rng.below(20) as usize;
            let mut clauses: Vec<Vec<i32>> = Vec::new();
            for _ in 0..clause_count {
                let len = 1 + rng.below(3) as usize;
                let mut clause = Vec::new();
                for _ in 0..len {
                    let v = 1 + rng.below(vars as u64) as i32;
                    let sign = if rng.below(2) == 0 { 1 } else { -1 };
                    clause.push(v * sign);
                }
                clause.sort_unstable();
                clause.dedup();
                clauses.push(clause);
            }
            let expect = brute_force_sat(vars, &clauses);
            let mut solver = Solver::new(vars, &clauses).expect("valid cnf");
            let verdict = solver.solve();
            match verdict {
                Verdict::Sat => {
                    assert!(
                        expect,
                        "solver says SAT but brute force says UNSAT: {clauses:?}"
                    );
                    crate::lrat::check_model(vars, &clauses, &solver.model())
                        .expect("SAT model must validate against the input CNF");
                    sat_checked += 1;
                }
                Verdict::Unsat => {
                    assert!(
                        !expect,
                        "solver says UNSAT but brute force says SAT: {clauses:?}"
                    );
                    let proof: Vec<Vec<i32>> =
                        solver.proof().iter().map(|(c, _)| c.clone()).collect();
                    let cert = crate::lrat::Certificate {
                        vars,
                        input: clauses.clone(),
                        proof,
                    };
                    crate::lrat::check_unsat(&cert)
                        .unwrap_or_else(|e| panic!("certificate rejected for {clauses:?}: {e}"));
                    unsat_checked += 1;
                }
            }
        }
        // Both verdicts must be exercised, or the test is vacuous.
        assert!(unsat_checked > 20, "too few UNSAT cases: {unsat_checked}");
        assert!(sat_checked > 20, "too few SAT cases: {sat_checked}");
    }

    #[test]
    fn empty_input_is_sat() {
        let mut solver = Solver::new(3, &[]).expect("valid");
        assert_eq!(solver.solve(), Verdict::Sat);
    }

    #[test]
    fn contradictory_units_are_unsat() {
        let clauses = vec![vec![1], vec![-1]];
        let mut solver = Solver::new(2, &clauses).expect("valid");
        assert_eq!(solver.solve(), Verdict::Unsat);
        let proof: Vec<Vec<i32>> = solver.proof().iter().map(|(c, _)| c.clone()).collect();
        let cert = crate::lrat::Certificate {
            vars: 2,
            input: clauses,
            proof,
        };
        crate::lrat::check_unsat(&cert).expect("certificate validates");
    }

    #[test]
    fn checker_rejects_incorrect_proof() {
        // (x) is satisfiable; claiming UNSAT with a bogus proof must fail.
        let cert = crate::lrat::Certificate {
            vars: 1,
            input: vec![vec![1]],
            proof: vec![vec![]],
        };
        assert!(crate::lrat::check_unsat(&cert).is_err());
    }
}
