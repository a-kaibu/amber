//! Development probe: inspect the mechanically derived stage-3 audit contract
//! for a custom entry.  Output reports pointer-sharing-aware DAG sizes.
//! This is evidence-construction tooling only: the auditor still re-derives
//! the contract independently from the registered spec.  For the CBOR
//! document rendering, use `amber-machine inspect` on the emitted contract.

use amber_machine_poc::logic::Term;
use serde::Serialize;
use std::collections::HashSet;
use std::rc::Rc;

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
        eprintln!("usage: contractprobe ENTRY SOURCE [--simplify]");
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
    let exported: Vec<(u64, std::rc::Rc<Term>)> = derived
        .postcondition
        .as_ref()
        .into_iter()
        .flat_map(|bytes| bytes.iter())
        .map(|(at, id)| (*at, amber_machine_poc::arena::export_global_cached(*id)))
        .collect();
    if args.iter().any(|arg| arg == "--simplify") {
        // The diagnostic measures the production simplifier's compaction:
        // simplify in the shared arena, then count the exported DAG.
        let mut simplified_nodes = 0usize;
        for (_, id) in derived
            .postcondition
            .as_ref()
            .into_iter()
            .flat_map(|bytes| bytes.iter())
        {
            let simplified = amber_machine_poc::arena::gsimplify(*id);
            let exported = amber_machine_poc::arena::export_global_cached(simplified);
            simplified_nodes += dag_shape(&[exported.as_ref()]).0;
        }
        println!("{{\"simplified_nodes\":{}}}", simplified_nodes);
        return;
    }
    let output_terms: Vec<&Term> = exported.iter().map(|(_, term)| term.as_ref()).collect();
    let (nodes, edges) = dag_shape(&output_terms);
    let largest = exported
        .iter()
        .map(|(_, term)| dag_shape(&[term.as_ref()]).0)
        .max()
        .unwrap_or(0);
    let stats = ProbeStats {
        output_bytes: output_terms.len(),
        output_dag_nodes: nodes,
        output_dag_edges: edges,
        largest_output_dag_nodes: largest,
    };
    println!("{}", serde_json::to_string_pretty(&stats).unwrap());
}
