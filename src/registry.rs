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

/// Metadata for one custom entry, looked up by its interned name.
pub fn entry(name: &str) -> Option<CustomEntry> {
    store()
        .lock()
        .expect("registry lock")
        .values()
        .flat_map(|package| package.entries.iter().cloned())
        .find(|entry| entry.name == name)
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
