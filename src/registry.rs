//! Registry of user-declared package structure.
//!
//! Custom packages carry their entries, contracts, specifications, and
//! instruction-form allowlists as data.  At build time the registry is
//! populated while the package source is parsed; at audit time it is
//! populated from the approved contract set, which is the trusted policy the
//! artifact-first audit binds to.  In both paths registration happens before
//! any role-keyed lookup, mirroring how the built-in stages are known to the
//! verifier through code.
//!
//! Soundness note: the registry never influences the semantics of the
//! instruction models or the evidence checker.  It supplies exactly what the
//! built-in stages supply through hardcoding - which entries exist, what
//! their contracts mean, which instruction forms each entry declares - while
//! every obligation is still re-derived from the final artifact bytes.

use crate::common::*;
use crate::spec::{Abi, Spec};
use std::collections::BTreeMap;
use std::sync::{Mutex, OnceLock};

#[derive(Debug, Clone)]
pub struct CustomEntry {
    pub name: &'static str,
    pub contract: &'static str,
    pub spec: Spec,
    pub spec_text: String,
    /// Instruction forms the entry declares, per target, in the same surface
    /// syntax used by implementation bodies.  Forms ending in `*` are prefix
    /// patterns; every other form must match the decoded instruction text
    /// exactly.
    pub native_forms: Vec<String>,
    pub wasm_forms: Vec<String>,
}

impl CustomEntry {
    pub fn role(&self) -> Role {
        Role::Custom(self.name)
    }

    pub fn abi(&self) -> Abi {
        self.spec.abi
    }

    pub fn forms(&self, target: Target) -> &[String] {
        match target {
            Target::Native => &self.native_forms,
            Target::Wasm => &self.wasm_forms,
        }
    }
}

#[derive(Debug, Clone, Default)]
pub struct CustomPackage {
    pub name: &'static str,
    pub entries: Vec<CustomEntry>,
    /// Targets the package declares, in declaration order.  Unlike built-in
    /// packages the target set is package data rather than a fixed profile.
    pub targets: Vec<Target>,
}

impl CustomPackage {
    pub fn roles(&self) -> Vec<Role> {
        self.entries.iter().map(CustomEntry::role).collect()
    }
}

fn store() -> &'static Mutex<BTreeMap<&'static str, CustomPackage>> {
    static STORE: OnceLock<Mutex<BTreeMap<&'static str, CustomPackage>>> = OnceLock::new();
    STORE.get_or_init(|| Mutex::new(BTreeMap::new()))
}

thread_local! {
    /// The package the current verification or execution is scoped to.
    /// Custom artifacts are built and verified one package at a time; every
    /// entry resolution inside such a flow must stay within that package so
    /// same-named entries in unrelated packages can never be picked up.
    static CONTEXT: std::cell::RefCell<Option<&'static str>> = const { std::cell::RefCell::new(None) };
}

/// Establish the package verification context for the current thread.  The
/// verify/model/replay command paths set this from the approved contract
/// set right after registration; the build path sets it while the package
/// source is compiled.  Nested establishment is not supported: the context
/// is a flat per-verification scope, cleared with `None` when the flow ends.
pub fn set_context(package: Option<&'static str>) {
    CONTEXT.with(|context| *context.borrow_mut() = package);
}

/// The current thread's verification context, when established.
pub fn context() -> Option<&'static str> {
    CONTEXT.with(|context| *context.borrow())
}

/// Register a custom package.  Registration is idempotent only when the
/// package structure is identical; conflicting re-registration is rejected so
/// a run can never mix two meanings for one package name.
pub fn register_package(package: CustomPackage) -> Answer<()> {
    for entry in &package.entries {
        require(
            Role::parse(entry.name).is_err(),
            format!(
                "custom entry {} collides with a built-in entry name",
                entry.name
            ),
        )?;
    }
    let mut guard = store().lock().expect("registry lock");
    match guard.get(package.name) {
        Some(existing) if equivalent(existing, &package) => Ok(()),
        Some(_) => Err(format!(
            "conflicting re-registration of custom package {}",
            package.name
        )),
        None => {
            guard.insert(package.name, package);
            Ok(())
        }
    }
}

fn equivalent(existing: &CustomPackage, new: &CustomPackage) -> bool {
    // CustomPackage cannot derive PartialEq because Spec contains no equality
    // implementation; compare the canonical serialized structure instead.
    existing.name == new.name
        && existing.targets == new.targets
        && existing.entries.len() == new.entries.len()
        && existing
            .entries
            .iter()
            .zip(&new.entries)
            .all(|(a, b)| {
                a.name == b.name
                    && a.contract == b.contract
                    && a.spec_text == b.spec_text
                    && a.native_forms == b.native_forms
                    && a.wasm_forms == b.wasm_forms
            })
}

/// The registered structure of a custom package, or `None` when the name is
/// not a custom package known to this run.
pub fn package(name: &str) -> Option<CustomPackage> {
    store()
        .lock()
        .expect("registry lock")
        .get(name)
        .cloned()
}

/// Metadata for one custom entry inside a specific package.  This is the
/// package-qualified lookup every verification-context-aware path prefers.
pub fn entry_in_package(package: &str, name: &str) -> Option<CustomEntry> {
    store()
        .lock()
        .expect("registry lock")
        .get(package)
        .and_then(|package| {
            package
                .entries
                .iter()
                .find(|entry| entry.name == name)
                .cloned()
        })
}

fn equivalent_entry(a: &CustomEntry, b: &CustomEntry) -> bool {
    a.name == b.name
        && a.contract == b.contract
        && a.spec_text == b.spec_text
        && a.native_forms == b.native_forms
        && a.wasm_forms == b.wasm_forms
}

/// Metadata for one custom entry, looked up by its interned name.
///
/// Resolution is explicit about scope: inside an established verification
/// context the lookup never leaves the context package.  Without a context
/// the lookup tolerates the transitional flat call sites, but fail-closed:
/// if two registered packages carry structurally different entries under the
/// same name the lookup answers `None` rather than picking one arbitrarily.
pub fn entry(name: &str) -> Option<CustomEntry> {
    if let Some(package) = context() {
        return entry_in_package(package, name);
    }
    let guard = store().lock().expect("registry lock");
    let mut found: Option<CustomEntry> = None;
    for package in guard.values() {
        for candidate in package.entries.iter() {
            if candidate.name != name {
                continue;
            }
            match &found {
                None => found = Some(candidate.clone()),
                Some(existing) if equivalent_entry(existing, candidate) => {}
                Some(_) => return None,
            }
        }
    }
    found
}

/// Whether the stage refers to a registered custom package.  Built-in stages
/// and unregistered custom names both answer false; the latter surfaces as a
/// hard error wherever the package structure is required.
pub fn registered(stage: Stage) -> bool {
    match stage {
        Stage::Custom(name) => store().lock().expect("registry lock").contains_key(name),
        _ => false,
    }
}
