//! Development probe: inspect the mechanically derived stage-3 audit contract
//! for a custom entry.  Default output reports pointer-sharing-aware DAG
//! sizes; `--wire` emits the tree-expanded wire JSON for small contracts.
//! This is evidence-construction tooling only: the auditor still re-derives
//! the contract independently from the registered spec.

use amber_machine_poc::cert::{self, WireLengthDomain, WireMapFact, WireMemoryFact, WireTerm};
use amber_machine_poc::logic::Term;
use serde::Serialize;
use std::collections::HashSet;
use std::rc::Rc;

#[derive(Serialize)]
struct ProbeContract {
    length_domain: Option<WireLengthDomain>,
    output_bytes: Option<Vec<(u64, WireTerm)>>,
    output_prefixes: Vec<WireMemoryFact>,
    output_maps: Vec<WireMapFact>,
    register_results: Vec<(u8, WireTerm)>,
}

#[derive(Serialize)]
struct ProbeStats {
    output_bytes: usize,
    output_dag_nodes: usize,
    output_dag_edges: usize,
    largest_output_dag_nodes: usize,
}

fn dag_shape(roots: &[&Term]) -> (usize, usize) {
    fn visit(term: &Term, seen: &mut HashSet<*const Term>, edges: &mut usize) {
        if !seen.insert(term as *const Term) {
            return;
        }
        let mut child = |rc: &Rc<Term>| {
            *edges += 1;
            visit(rc, seen, edges);
        };
        match term {
            Term::NatLit(_) | Term::BvLit(_, _) | Term::Var(_, _) => {}
            Term::NatAdd(a, b)
            | Term::NatSub(a, b)
            | Term::BvAdd(a, b)
            | Term::BvSub(a, b)
            | Term::BvXor(a, b)
            | Term::BvAnd(a, b)
            | Term::BvUlt(a, b)
            | Term::BvUle(a, b) => {
                child(a);
                child(b);
            }
            Term::NatScale(_, a)
            | Term::NatDiv(_, a)
            | Term::Zext(_, a)
            | Term::Trunc(_, a)
            | Term::NatToBv(_, a)
            | Term::BvToNat(a)
            | Term::BvShr(a, _)
            | Term::Load8(_, a) => child(a),
            Term::BvSelect(c, t, e) => {
                child(c);
                child(t);
                child(e);
            }
            Term::Fold {
                low,
                high,
                init,
                step,
                ..
            } => {
                child(low);
                child(high);
                child(init);
                child(step);
            }
        }
    }
    let mut seen = HashSet::new();
    let mut edges = 0usize;
    for root in roots {
        visit(root, &mut seen, &mut edges);
    }
    (seen.len(), edges)
}

fn main() {
    let worker = std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(run)
        .expect("probe worker");
    worker.join().expect("probe worker completes");
}

fn run() {
    let args: Vec<String> = std::env::args().collect();
    if args.len() < 3 {
        eprintln!("usage: contractprobe ENTRY SOURCE [--wire]");
        std::process::exit(2);
    }
    let entry = args[1].clone();
    let source_text = std::fs::read_to_string(&args[2]).expect("source reads");
    amber_machine_poc::source::parse(&source_text).expect("source parses and registers");
    let registered = amber_machine_poc::registry::entry(&entry).unwrap_or_else(|| {
        eprintln!("entry {entry} is not registered");
        std::process::exit(1);
    });
    let derived = amber_machine_poc::spec_audit::derive(&registered.spec).unwrap_or_else(|err| {
        eprintln!("derive failed: {err}");
        std::process::exit(1);
    });
    if args.iter().any(|arg| arg == "--simplify") {
        let mut simplified_nodes = 0usize;
        if let Some(bytes) = &derived.postcondition {
            for (_, term) in bytes {
                let simplified = amber_machine_poc::symexec::simplify(term);
                simplified_nodes += dag_shape(&[&simplified]).0;
            }
        }
        println!("{{\"simplified_nodes\":{}}}", simplified_nodes);
        return;
    }
    if !args.iter().any(|arg| arg == "--wire") {
        let output_terms: Vec<&Term> = derived
            .postcondition
            .as_ref()
            .into_iter()
            .flat_map(|bytes| bytes.iter().map(|(_, term)| term))
            .collect();
        let (nodes, edges) = dag_shape(&output_terms);
        let largest = derived
            .postcondition
            .as_ref()
            .into_iter()
            .flat_map(|bytes| bytes.iter().map(|(_, term)| dag_shape(&[term]).0))
            .max()
            .unwrap_or(0);
        let stats = ProbeStats {
            output_bytes: output_terms.len(),
            output_dag_nodes: nodes,
            output_dag_edges: edges,
            largest_output_dag_nodes: largest,
        };
        println!("{}", serde_json::to_string_pretty(&stats).unwrap());
        return;
    }
    let length_domain = derived.length_domain.map(|domain| WireLengthDomain {
        min_len: domain.min_len,
        max_len: domain.max_len,
        len_step: domain.len_step,
        length: cert::term_to_wire(&domain.length),
    });
    let output_bytes = derived.postcondition.map(|bytes| {
        bytes
            .into_iter()
            .map(|(offset, term)| (offset, cert::term_to_wire(&term)))
            .collect()
    });
    let output_prefixes = derived
        .memory_postcondition
        .iter()
        .map(|fact| WireMemoryFact {
            dst: cert::term_to_wire(&fact.dst),
            src: cert::term_to_wire(&fact.src),
            len: cert::term_to_wire(&fact.len),
        })
        .collect();
    let output_maps = derived
        .map_postcondition
        .iter()
        .map(|fact| WireMapFact {
            dst: cert::term_to_wire(&fact.dst),
            len: cert::term_to_wire(&fact.len),
            var: fact.var.to_string(),
            expr: cert::term_to_wire(&fact.expr),
        })
        .collect();
    let register_results = derived
        .register_postcondition
        .iter()
        .map(|(reg, term)| (*reg, cert::term_to_wire(term)))
        .collect();
    let probe = ProbeContract {
        length_domain,
        output_bytes,
        output_prefixes,
        output_maps,
        register_results,
    };
    println!("{}", serde_json::to_string_pretty(&probe).unwrap());
}
