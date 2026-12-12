//! Development-time congruence probe: load two terms in the Rust debug
//! format emitted by the goal/chain dumps and run the exact exit-goal
//! congruence pipeline on them.  Iterating on a captured failing pair
//! takes seconds where a full certgen reproduction takes tens of minutes.
//!
//! Usage: goalprobe VALUE_TXT EXPECTED_TXT

use amber_machine_poc::logic::{Sort, Term};
use std::rc::Rc;

struct Parser<'a> {
    text: &'a [u8],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.text.len() && (self.text[self.pos] as char).is_whitespace() {
            self.pos += 1;
        }
    }
    fn peek(&mut self) -> u8 {
        self.skip_ws();
        if self.pos < self.text.len() {
            self.text[self.pos]
        } else {
            0
        }
    }
    fn expect(&mut self, c: u8) -> Result<(), String> {
        self.skip_ws();
        if self.pos < self.text.len() && self.text[self.pos] == c {
            self.pos += 1;
            Ok(())
        } else {
            Err(format!(
                "expected '{}' at byte {} near {}",
                c as char,
                self.pos,
                self.context()
            ))
        }
    }
    fn context(&self) -> String {
        let end = (self.pos + 40).min(self.text.len());
        String::from_utf8_lossy(&self.text[self.pos..end]).into_owned()
    }
    fn ident(&mut self) -> Result<String, String> {
        self.skip_ws();
        let start = self.pos;
        while self.pos < self.text.len() {
            let c = self.text[self.pos] as char;
            if c.is_alphanumeric() || c == '_' {
                self.pos += 1;
            } else {
                break;
            }
        }
        if self.pos == start {
            return Err(format!(
                "expected ident at byte {} near {}",
                self.pos,
                self.context()
            ));
        }
        Ok(String::from_utf8_lossy(&self.text[start..self.pos]).into_owned())
    }
    fn number(&mut self) -> Result<u64, String> {
        self.skip_ws();
        let start = self.pos;
        while self.pos < self.text.len() && (self.text[self.pos] as char).is_ascii_digit() {
            self.pos += 1;
        }
        if self.pos == start {
            return Err(format!(
                "expected number at byte {} near {}",
                self.pos,
                self.context()
            ));
        }
        String::from_utf8_lossy(&self.text[start..self.pos])
            .parse()
            .map_err(|e| format!("bad number: {e}"))
    }
    fn quoted(&mut self) -> Result<&'static str, String> {
        self.skip_ws();
        self.expect(b'"')?;
        let start = self.pos;
        while self.pos < self.text.len() && self.text[self.pos] != b'"' {
            self.pos += 1;
        }
        let s = String::from_utf8_lossy(&self.text[start..self.pos]).into_owned();
        self.expect(b'"')?;
        Ok(Box::leak(s.into_boxed_str()))
    }
    fn sort(&mut self) -> Result<Sort, String> {
        match self.ident()?.as_str() {
            "Nat" => Ok(Sort::Nat),
            "Bv8" => Ok(Sort::Bv8),
            "Bv32" => Ok(Sort::Bv32),
            "Bv64" => Ok(Sort::Bv64),
            other => Err(format!("unknown sort {other}")),
        }
    }
    fn comma(&mut self) -> Result<(), String> {
        self.expect(b',')
    }

    fn term(&mut self) -> Result<Term, String> {
        self.skip_ws();
        let name = self.ident()?;
        if name == "Fold" {
            self.expect(b'{')?;
            let mut recurrence = None;
            let mut memory = None;
            let mut low = None;
            let mut high = None;
            let mut init = None;
            let mut step_var = None;
            let mut acc_var = None;
            let mut step = None;
            loop {
                self.skip_ws();
                if self.peek() == b'}' {
                    self.pos += 1;
                    break;
                }
                let field = self.ident()?;
                self.expect(b':')?;
                match field.as_str() {
                    "recurrence" => recurrence = Some(self.quoted()?),
                    "memory" => memory = Some(self.quoted()?),
                    "step_var" => step_var = Some(self.quoted()?),
                    "acc_var" => acc_var = Some(self.quoted()?),
                    "low" => low = Some(self.term()?),
                    "high" => high = Some(self.term()?),
                    "init" => init = Some(self.term()?),
                    "step" => step = Some(self.term()?),
                    other => return Err(format!("unknown fold field {other}")),
                }
                if self.peek() == b',' {
                    self.pos += 1;
                }
            }
            return Ok(Term::Fold {
                recurrence: recurrence.ok_or("fold recurrence missing")?,
                memory: memory.ok_or("fold memory missing")?,
                low: Rc::new(low.ok_or("fold low missing")?),
                high: Rc::new(high.ok_or("fold high missing")?),
                init: Rc::new(init.ok_or("fold init missing")?),
                step_var: step_var.ok_or("fold step_var missing")?,
                acc_var: acc_var.ok_or("fold acc_var missing")?,
                step: Rc::new(step.ok_or("fold step missing")?),
            });
        }
        self.expect(b'(')?;
        let node = match name.as_str() {
            "NatLit" => Term::NatLit(self.number()?),
            "BvLit" => {
                let s = self.sort()?;
                self.comma()?;
                Term::BvLit(s, self.number()?)
            }
            "Var" => {
                let v = self.quoted()?;
                self.comma()?;
                Term::Var(v, self.sort()?)
            }
            "NatAdd" => {
                let x = self.term()?;
                self.comma()?;
                Term::NatAdd(Rc::new(x), Rc::new(self.term()?))
            }
            "NatSub" => {
                let x = self.term()?;
                self.comma()?;
                Term::NatSub(Rc::new(x), Rc::new(self.term()?))
            }
            "NatScale" => {
                let k = self.number()?;
                self.comma()?;
                Term::NatScale(k, Rc::new(self.term()?))
            }
            "NatDiv" => {
                let k = self.number()?;
                self.comma()?;
                Term::NatDiv(k, Rc::new(self.term()?))
            }
            "Zext" => {
                let s = self.sort()?;
                self.comma()?;
                Term::Zext(s, Rc::new(self.term()?))
            }
            "Trunc" => {
                let s = self.sort()?;
                self.comma()?;
                Term::Trunc(s, Rc::new(self.term()?))
            }
            "NatToBv" => {
                let s = self.sort()?;
                self.comma()?;
                Term::NatToBv(s, Rc::new(self.term()?))
            }
            "BvToNat" => Term::BvToNat(Rc::new(self.term()?)),
            "BvAdd" => {
                let x = self.term()?;
                self.comma()?;
                Term::BvAdd(Rc::new(x), Rc::new(self.term()?))
            }
            "BvSub" => {
                let x = self.term()?;
                self.comma()?;
                Term::BvSub(Rc::new(x), Rc::new(self.term()?))
            }
            "BvXor" => {
                let x = self.term()?;
                self.comma()?;
                Term::BvXor(Rc::new(x), Rc::new(self.term()?))
            }
            "BvAnd" => {
                let x = self.term()?;
                self.comma()?;
                Term::BvAnd(Rc::new(x), Rc::new(self.term()?))
            }
            "BvUlt" => {
                let x = self.term()?;
                self.comma()?;
                Term::BvUlt(Rc::new(x), Rc::new(self.term()?))
            }
            "BvUle" => {
                let x = self.term()?;
                self.comma()?;
                Term::BvUle(Rc::new(x), Rc::new(self.term()?))
            }
            "BvSelect" => {
                let c = self.term()?;
                self.comma()?;
                let t = self.term()?;
                self.comma()?;
                Term::BvSelect(Rc::new(c), Rc::new(t), Rc::new(self.term()?))
            }
            "BvShr" => {
                let x = self.term()?;
                self.comma()?;
                Term::BvShr(Rc::new(x), self.number()? as u32)
            }
            "Load8" => {
                let m = self.quoted()?;
                self.comma()?;
                Term::Load8(m, Rc::new(self.term()?))
            }
            other => return Err(format!("unknown constructor {other}")),
        };
        self.expect(b')')?;
        Ok(node)
    }
}

fn run() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 {
        return Err("usage: goalprobe VALUE_TXT EXPECTED_TXT".into());
    }
    let a_text = std::fs::read_to_string(&args[1]).map_err(|e| e.to_string())?;
    let b_text = std::fs::read_to_string(&args[2]).map_err(|e| e.to_string())?;
    let a = Parser {
        text: a_text.as_bytes(),
        pos: 0,
    }
    .term()?;
    let b = Parser {
        text: b_text.as_bytes(),
        pos: 0,
    }
    .term()?;
    eprintln!("parsed both terms");
    use amber_machine_poc::logic::NatCmp;
    use amber_machine_poc::logic::Term as T;
    let natvar = |name: &'static str| T::var(name, Sort::Nat);
    let mut hypotheses: Vec<NatCmp> = Vec::new();
    // Hypothesis presets reconstructed from the loop-exit structure, for
    // iterating on which arrival equalities the byte-0 join actually needs.
    // Each is opt-in via environment because the honest capture comes from
    // the certgen goal dump itself.
    if std::env::var("PROBE_EQ_N_57A").is_ok() {
        hypotheses.push(NatCmp::Eq(
            natvar("n"),
            T::NatAdd(Rc::new(T::NatLit(57)), Rc::new(natvar("a"))),
        ));
    }
    if std::env::var("PROBE_EQ_N1_57A").is_ok() {
        hypotheses.push(NatCmp::Eq(
            T::NatAdd(Rc::new(natvar("n")), Rc::new(T::NatLit(1))),
            T::NatAdd(Rc::new(T::NatLit(57)), Rc::new(natvar("a"))),
        ));
    }
    if std::env::var("PROBE_EQ_N_56A").is_ok() {
        hypotheses.push(NatCmp::Eq(
            natvar("n"),
            T::NatAdd(Rc::new(T::NatLit(56)), Rc::new(natvar("a"))),
        ));
    }
    if std::env::var("PROBE_REAL").is_ok() {
        // The exact arrival basis of the adler-path exit state, captured
        // from the instrumented certgen goal dump: the length domain, the
        // loop-counter range, and the exit equality pinning a = n - 57
        // (the machine peels the final scanline byte after the loop).
        let lit = |k: u64| T::NatLit(k);
        let sub = |x: T, y: T| T::NatSub(Rc::new(x), Rc::new(y));
        hypotheses.push(NatCmp::Le(lit(60), natvar("n")));
        hypotheses.push(NatCmp::Le(natvar("n"), lit(64)));
        hypotheses.push(NatCmp::Le(lit(0), natvar("a")));
        hypotheses.push(NatCmp::Lt(natvar("a"), sub(natvar("n"), lit(56))));
        hypotheses.push(NatCmp::Eq(
            sub(sub(sub(natvar("n"), lit(56)), natvar("a")), lit(1)),
            lit(0),
        ));
    }
    if std::env::var("PROBE_LEN_RANGE").is_ok() {
        hypotheses.push(NatCmp::Le(T::NatLit(60), natvar("n")));
        hypotheses.push(NatCmp::Le(natvar("n"), T::NatLit(64)));
    }
    eprintln!("hypotheses: {}", hypotheses.len());
    // The legacy construction above is the input format of this
    // diagnostic tool; the machinery under test is arena-native, so
    // convert once here at the boundary.
    let ahypotheses: Vec<amber_machine_poc::arena_logic::ANatCmp> = hypotheses
        .iter()
        .map(|h| {
            let conv = |t: &Term| {
                amber_machine_poc::arena::import_global_cached(&std::rc::Rc::new(t.clone()))
            };
            match h {
                NatCmp::Le(a, b) => amber_machine_poc::arena_logic::ANatCmp::Le(conv(a), conv(b)),
                NatCmp::Lt(a, b) => amber_machine_poc::arena_logic::ANatCmp::Lt(conv(a), conv(b)),
                NatCmp::Eq(a, b) => amber_machine_poc::arena_logic::ANatCmp::Eq(conv(a), conv(b)),
            }
        })
        .collect();
    let a_id = amber_machine_poc::arena::import_global_cached(&std::rc::Rc::new(a.clone()));
    let b_id = amber_machine_poc::arena::import_global_cached(&std::rc::Rc::new(b.clone()));
    if std::env::var("PROBE_SKELETON").is_ok() {
        // Structural divergence probe: simplify both sides exactly as the
        // congruence pipeline does, then parallel-walk the simplified DAGs
        // and report the first constructor divergences with a compact
        // rendering of each side.  Pointer-pair memoization keeps the walk
        // linear in the DAG size.
        use std::collections::HashSet;
        let sa = amber_machine_poc::arena::export_global_cached(
            amber_machine_poc::arena::gsimplify(a_id),
        )
        .as_ref()
        .clone();
        let sb = amber_machine_poc::arena::export_global_cached(
            amber_machine_poc::arena::gsimplify(b_id),
        )
        .as_ref()
        .clone();
        let ra = amber_machine_poc::arena::export_global_cached(
            amber_machine_poc::arena_proof::rewrite_with_equalities_global(
                amber_machine_poc::arena::import_global_cached(&std::rc::Rc::new(sa.clone())),
                &ahypotheses,
            ),
        )
        .as_ref()
        .clone();
        let rb = amber_machine_poc::arena::export_global_cached(
            amber_machine_poc::arena_proof::rewrite_with_equalities_global(
                amber_machine_poc::arena::import_global_cached(&std::rc::Rc::new(sb.clone())),
                &ahypotheses,
            ),
        )
        .as_ref()
        .clone();
        let sa =
            amber_machine_poc::arena::export_global_cached(amber_machine_poc::arena::gsimplify(
                amber_machine_poc::arena::import_global_cached(&std::rc::Rc::new(ra)),
            ))
            .as_ref()
            .clone();
        let sb =
            amber_machine_poc::arena::export_global_cached(amber_machine_poc::arena::gsimplify(
                amber_machine_poc::arena::import_global_cached(&std::rc::Rc::new(rb)),
            ))
            .as_ref()
            .clone();
        fn compact(term: &Term, depth: usize) -> String {
            if depth == 0 {
                return format!("{:?}", std::mem::discriminant(term))
                    .split('(')
                    .next()
                    .unwrap_or("?")
                    .to_string();
            }
            match term {
                Term::NatLit(k) => format!("{k}"),
                Term::BvLit(_, v) => format!("lit{v}"),
                Term::Var(name, _) => (*name).to_string(),
                Term::NatAdd(x, y) => {
                    format!("({}+{})", compact(x, depth - 1), compact(y, depth - 1))
                }
                Term::NatSub(x, y) => {
                    format!("({}-{})", compact(x, depth - 1), compact(y, depth - 1))
                }
                Term::NatDiv(k, x) => format!("({}/{k})", compact(x, depth - 1)),
                Term::NatScale(k, x) => format!("({k}*{})", compact(x, depth - 1)),
                Term::Zext(_, x) => format!("zx({})", compact(x, depth - 1)),
                Term::Trunc(_, x) => format!("tr({})", compact(x, depth - 1)),
                Term::NatToBv(_, x) => format!("n2bv({})", compact(x, depth - 1)),
                Term::BvToNat(x) => format!("bv2n({})", compact(x, depth - 1)),
                Term::BvAdd(x, y) => {
                    format!("({}+b{})", compact(x, depth - 1), compact(y, depth - 1))
                }
                Term::BvSub(x, y) => {
                    format!("({}-b{})", compact(x, depth - 1), compact(y, depth - 1))
                }
                Term::BvXor(x, y) => {
                    format!("({}^{})", compact(x, depth - 1), compact(y, depth - 1))
                }
                Term::BvAnd(x, y) => {
                    format!("({}&{})", compact(x, depth - 1), compact(y, depth - 1))
                }
                Term::BvUlt(x, y) => {
                    format!("({}<u{})", compact(x, depth - 1), compact(y, depth - 1))
                }
                Term::BvUle(x, y) => {
                    format!("({}<=u{})", compact(x, depth - 1), compact(y, depth - 1))
                }
                Term::BvSelect(c, t, e) => format!(
                    "sel({} ? {} : {})",
                    compact(c, depth - 1),
                    compact(t, depth - 1),
                    compact(e, depth - 1)
                ),
                Term::BvShr(x, k) => format!("({}>>{k})", compact(x, depth - 1)),
                Term::Load8(_, x) => format!("ld({})", compact(x, depth - 1)),
                Term::Fold {
                    recurrence,
                    low,
                    high,
                    ..
                } => format!(
                    "fold{}({},{})",
                    recurrence,
                    compact(low, depth - 1),
                    compact(high, depth - 1)
                ),
            }
        }
        fn ctor(term: &Term) -> &'static str {
            match term {
                Term::NatLit(_) => "NatLit",
                Term::BvLit(..) => "BvLit",
                Term::Var(..) => "Var",
                Term::NatAdd(..) => "NatAdd",
                Term::NatSub(..) => "NatSub",
                Term::NatDiv(..) => "NatDiv",
                Term::NatScale(..) => "NatScale",
                Term::Zext(..) => "Zext",
                Term::Trunc(..) => "Trunc",
                Term::NatToBv(..) => "NatToBv",
                Term::BvToNat(_) => "BvToNat",
                Term::BvAdd(..) => "BvAdd",
                Term::BvSub(..) => "BvSub",
                Term::BvXor(..) => "BvXor",
                Term::BvAnd(..) => "BvAnd",
                Term::BvUlt(..) => "BvUlt",
                Term::BvUle(..) => "BvUle",
                Term::BvSelect(..) => "BvSelect",
                Term::BvShr(..) => "BvShr",
                Term::Load8(..) => "Load8",
                Term::Fold { .. } => "Fold",
            }
        }
        fn children(term: &Term) -> Vec<&Term> {
            match term {
                Term::NatLit(_) | Term::BvLit(..) | Term::Var(..) => vec![],
                Term::NatAdd(x, y)
                | Term::NatSub(x, y)
                | Term::BvAdd(x, y)
                | Term::BvSub(x, y)
                | Term::BvXor(x, y)
                | Term::BvAnd(x, y)
                | Term::BvUlt(x, y)
                | Term::BvUle(x, y) => vec![x, y],
                Term::NatDiv(_, x)
                | Term::NatScale(_, x)
                | Term::Zext(_, x)
                | Term::Trunc(_, x)
                | Term::NatToBv(_, x)
                | Term::BvToNat(x) => vec![x],
                Term::BvShr(x, _) => vec![x],
                Term::Load8(_, x) => vec![x],
                Term::BvSelect(c, t, e) => vec![c, t, e],
                Term::Fold {
                    low,
                    high,
                    init,
                    step,
                    ..
                } => {
                    vec![low.as_ref(), high.as_ref(), init.as_ref(), step.as_ref()]
                }
            }
        }
        let mut reported = 0usize;
        let mut seen: HashSet<(usize, usize)> = HashSet::new();
        fn diff(
            x: &Term,
            y: &Term,
            path: &str,
            seen: &mut HashSet<(usize, usize)>,
            reported: &mut usize,
        ) {
            if *reported >= 12 {
                return;
            }
            if !seen.insert((x as *const Term as usize, y as *const Term as usize)) {
                return;
            }
            if x == y {
                return;
            }
            if ctor(x) != ctor(y) {
                *reported += 1;
                eprintln!("DIVERGE at {path}:");
                eprintln!("  lhs ctor {}: {}", ctor(x), compact(x, 4));
                eprintln!("  rhs ctor {}: {}", ctor(y), compact(y, 4));
                return;
            }
            let cx = children(x);
            let cy = children(y);
            for (i, (a, b)) in cx.iter().zip(cy.iter()).enumerate() {
                diff(a, b, &format!("{path}/{i}"), seen, reported);
            }
        }
        diff(&sa, &sb, "", &mut seen, &mut reported);
        eprintln!("skeleton diff done, {reported} divergences");
        return Ok(());
    }
    let start = std::time::Instant::now();
    let verdict =
        amber_machine_poc::arena_proof::terms_congruent_under_global(a_id, b_id, &ahypotheses);
    eprintln!("verdict: {verdict} in {:?}", start.elapsed());
    Ok(())
}

fn main() {
    let worker = std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(|| {
            if let Err(error) = run() {
                eprintln!("{error}");
                std::process::exit(1);
            }
        })
        .expect("goalprobe worker");
    worker.join().expect("goalprobe worker completes");
}
