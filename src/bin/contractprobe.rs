//! Development probe: inspect the mechanically derived stage-3 audit contract
//! for a custom entry.  Output reports pointer-sharing-aware DAG sizes.
//! This is evidence-construction tooling only: the auditor still re-derives
//! the contract independently from the registered spec.  For the CBOR
//! document rendering, use `amber-machine inspect` on the emitted contract.

use serde::Serialize;
use std::collections::HashSet;

#[derive(Serialize)]
struct ProbeStats {
    output_bytes: usize,
    output_dag_nodes: usize,
    output_dag_edges: usize,
    largest_output_dag_nodes: usize,
}

/// The exact DAG measurement, free in a hash-consed arena: every
/// structurally distinct subterm is one node, so reachable-id counting
/// is the true shared-DAG size the legacy pointer walk approximated.
fn dag_shape(roots: &[amber_machine_poc::arena::TermId]) -> (usize, usize) {
    use amber_machine_poc::arena::{Node, gnode};
    fn children(node: &Node) -> Vec<amber_machine_poc::arena::TermId> {
        match node {
            Node::NatLit(_) | Node::BvLit(_, _) | Node::Var(_, _) => vec![],
            Node::NatAdd(a, b)
            | Node::NatSub(a, b)
            | Node::BvAdd(a, b)
            | Node::BvSub(a, b)
            | Node::BvXor(a, b)
            | Node::BvAnd(a, b)
            | Node::BvUlt(a, b)
            | Node::BvUle(a, b) => vec![*a, *b],
            Node::NatScale(_, a)
            | Node::NatDiv(_, a)
            | Node::Zext(_, a)
            | Node::Trunc(_, a)
            | Node::NatToBv(_, a)
            | Node::BvToNat(a)
            | Node::BvShr(a, _)
            | Node::Load8(_, a) => vec![*a],
            Node::BvSelect(c, t, e) => vec![*c, *t, *e],
            Node::Fold {
                low,
                high,
                init,
                step,
                ..
            } => vec![*low, *high, *init, *step],
        }
    }
    let mut seen = HashSet::new();
    let mut edges = 0usize;
    let mut stack: Vec<amber_machine_poc::arena::TermId> = roots.to_vec();
    while let Some(id) = stack.pop() {
        if !seen.insert(id) {
            continue;
        }
        let cs = children(&gnode(id));
        edges += cs.len();
        stack.extend(cs);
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
    let derived = amber_machine_poc::spec_audit::derive(
        &amber_machine_poc::arena::garena(),
        &registered.spec,
    )
    .unwrap_or_else(|err| {
        eprintln!("derive failed: {err}");
        std::process::exit(1);
    });
    let output: Vec<amber_machine_poc::arena::TermId> = derived
        .postcondition
        .as_ref()
        .into_iter()
        .flat_map(|bytes| bytes.iter())
        .map(|(_, id)| *id)
        .collect();
    if args.iter().any(|arg| arg == "--simplify") {
        // The diagnostic measures the production simplifier's compaction:
        // simplify in the shared arena, then count the reachable ids.
        let mut simplified_nodes = 0usize;
        for id in &output {
            let simplified = amber_machine_poc::arena::gsimplify(*id);
            simplified_nodes += dag_shape(&[simplified]).0;
        }
        println!("{{\"simplified_nodes\":{}}}", simplified_nodes);
        return;
    }
    let (nodes, edges) = dag_shape(&output);
    let largest = output
        .iter()
        .map(|id| dag_shape(&[*id]).0)
        .max()
        .unwrap_or(0);
    let stats = ProbeStats {
        output_bytes: output.len(),
        output_dag_nodes: nodes,
        output_dag_edges: edges,
        largest_output_dag_nodes: largest,
    };
    println!("{}", serde_json::to_string_pretty(&stats).unwrap());
}
