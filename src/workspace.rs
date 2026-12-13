use crate::{
    common::*,
    elf_component::EXPORTS,
    source::{self, Line, Package},
    spec::Spec,
};
use serde::{Deserialize, Serialize};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
};

const SCHEMA: &str = "amber-workspace-v1";
const LOCK_SCHEMA: &str = "amber-workspace-lock-v1";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Manifest {
    schema: String,
    profile: String,
    entry: String,
    representation: Option<String>,
    packages: Vec<PackageSpec>,
    targets: Vec<Recipe>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PackageSpec {
    name: String,
    sources: Vec<String>,
    #[serde(default)]
    dependencies: Vec<String>,
    #[serde(default)]
    test_dependencies: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Recipe {
    target: Target,
    model: String,
    abi: String,
    loader: String,
    #[serde(default)]
    cpu_features: Vec<String>,
    entries: Vec<Selection>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Selection {
    role: Role,
    provider: String,
    contract: Option<String>,
}

#[derive(Debug, Clone, Eq, PartialEq, Ord, PartialOrd)]
struct Module {
    package: String,
    name: String,
}

#[derive(Debug, Clone, Eq, PartialEq, Ord, PartialOrd)]
struct Name {
    module: Module,
    local: String,
}

impl Name {
    fn in_module(module: &Module, local: &str) -> Answer<Self> {
        identifier(local)?;
        Ok(Self {
            module: module.clone(),
            local: local.into(),
        })
    }

    fn resolve(module: &Module, text: &str) -> Answer<Self> {
        let parts: Vec<_> = text.split("::").collect();
        match parts.as_slice() {
            [local] => Self::in_module(module, local),
            [scope, local] => Self::in_module(&Module::new(&module.package, scope)?, local),
            [package, scope, local] => Self::in_module(&Module::new(package, scope)?, local),
            _ => Err(format!("invalid qualified name {text}")),
        }
    }

    fn qualified(&self) -> String {
        format!(
            "{}::{}::{}",
            self.module.package, self.module.name, self.local
        )
    }
}

impl Module {
    fn new(package: &str, name: &str) -> Answer<Self> {
        identifier(package)?;
        identifier(name)?;
        Ok(Self {
            package: package.into(),
            name: name.into(),
        })
    }
}

fn identifier(text: &str) -> Answer<()> {
    require(
        text.len() <= 120
            && text
                .bytes()
                .next()
                .is_some_and(|byte| byte.is_ascii_alphabetic() || byte == b'_')
            && text
                .bytes()
                .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'_' | b'-')),
        format!("invalid workspace name {text}"),
    )
}

#[derive(Debug, Copy, Clone)]
enum Visibility {
    Module,
    Package,
    Public,
}

#[derive(Debug)]
struct Contract {
    visibility: Visibility,
    id: String,
    /// Inline specification contracts: the exact spec text and its parsed
    /// form.  Built-in-meaning contracts carry none; spec contracts are
    /// user data, validated at declaration and carried to registration so
    /// the machine derives obligations from the specification alone.
    spec: Option<(String, Spec)>,
}

#[derive(Debug)]
struct Provider {
    visibility: Visibility,
    target: Target,
    contract: Option<Name>,
    body: Vec<Line>,
}

struct Representation {
    visibility: Visibility,
    model: String,
    size: usize,
    alignment: usize,
    fields: BTreeMap<String, (String, usize)>,
}

fn check_representation(repr: &Representation) -> Answer<()> {
    let expected: BTreeMap<_, _> = [
        ("budget", "u64le", crate::up::BUDGET),
        ("total", "u64le", crate::up::TOTAL),
        ("width", "u8", crate::up::WIDTH),
        ("column", "u8", crate::up::COLUMN),
        ("phase", "u8", crate::up::PHASE),
        ("previous", "bytes64", crate::up::PREVIOUS),
    ]
    .into_iter()
    .map(|(name, ty, offset)| (name.to_string(), (ty.to_string(), offset)))
    .collect();
    require(
        repr.model == "up-le88-v1"
            && repr.size == crate::up::WORKSPACE_SIZE
            && repr.alignment == crate::up::WORKSPACE_ALIGNMENT
            && repr.fields == expected,
        "workspace representation differs from the verified Up ABI",
    )
}

enum Body {
    Implementation(Name, Provider),
    Representation(Name, Representation),
}

struct TestDeclaration {
    name: Name,
    contract: Name,
    source: String,
    corpus: String,
}

#[derive(Clone, Debug, Serialize)]
pub struct TestPlan {
    pub name: String,
    pub contract: String,
    pub id: String,
    pub source: String,
    pub corpus: String,
    pub corpus_digest: String,
    /// The custom entry role under test, resolved from the selection during
    /// resolution.  Built-in test drivers dispatch on the contract id and
    /// carry none, keeping committed built-in test-plan digests exact.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub entry: Option<String>,
}

#[derive(Serialize)]
struct Selected {
    provider: String,
    contract: Option<String>,
    id: Option<String>,
}

#[derive(Serialize)]
struct WorkspaceLock {
    schema: &'static str,
    profile: Stage,
    manifest: String,
    targets: BTreeMap<Target, LockedTarget>,
    representation: Option<String>,
    sources: BTreeMap<String, String>,
    providers: BTreeMap<Target, BTreeMap<Role, Selected>>,
    exports: BTreeMap<Role, String>,
    tests: Vec<TestPlan>,
}

#[derive(Serialize)]
struct LockedTarget {
    model: &'static str,
    abi: &'static str,
    loader: &'static str,
    features: &'static [&'static str],
}

pub struct Loaded {
    pub package: Package,
    pub seal: Option<String>,
    pub exports: Option<BTreeMap<Role, String>>,
    pub tests: Vec<TestPlan>,
    pub root: Option<PathBuf>,
}

impl Loaded {
    pub fn require_c_exports(&self) -> Answer<()> {
        if matches!(self.package.stage, Stage::Custom(_)) {
            // Custom workspaces export exactly the entries their modules
            // declare: at least one, and every one a selected entry - the
            // resolution already validated native providers for each.
            require(
                self.exports
                    .as_ref()
                    .is_some_and(|exports| !exports.is_empty()),
                "custom component build requires at least one export declaration",
            )?;
            return Ok(());
        }
        if let Some(exports) = &self.exports {
            require(
                exports.len() == EXPORTS.len()
                    && EXPORTS
                        .iter()
                        .all(|(role, symbol)| exports.get(role).is_some_and(|s| s == symbol)),
                "component build requires the four explicit C export declarations",
            )?;
        }
        Ok(())
    }

    pub fn corpus(&self, test: &TestPlan) -> Answer<Vec<u8>> {
        let root = self
            .root
            .as_ref()
            .ok_or("test requires a local workspace")?;
        let bytes = read(&workspace_file(root, &test.corpus)?)?;
        require(
            digest(&bytes) == test.corpus_digest,
            "test corpus changed after resolution",
        )?;
        Ok(bytes)
    }
}

#[derive(Default)]
struct Definitions {
    modules: BTreeSet<Module>,
    contracts: BTreeMap<Name, Contract>,
    representations: BTreeMap<Name, Representation>,
    providers: BTreeMap<Name, Provider>,
    tests: BTreeMap<Name, TestDeclaration>,
    exports: BTreeMap<(Module, Role), String>,
}

impl Definitions {
    fn parse(&mut self, owner: &str, path: &str, body: &str) -> Answer<()> {
        let mut module = None;
        let mut open = None::<Body>;
        let mut open_spec = None::<(Module, String, String, Visibility, String)>;
        for (index, raw) in body.lines().enumerate() {
            let number = index + 1;
            let text = raw.split('#').next().unwrap_or("").trim();
            if text.is_empty() {
                continue;
            }
            let step = (|| -> Answer<()> {
                if let Some((scope, local, id, visibility, mut spec_text)) = open_spec.take() {
                    if text == "}" {
                        let spec = crate::spec::parse_spec(&spec_text)
                            .map_err(|error| format!("contract {id}: {error}"))?;
                        let name = Name::in_module(&scope, &local)?;
                        require(
                            self.contracts
                                .insert(
                                    name.clone(),
                                    Contract {
                                        visibility,
                                        id,
                                        spec: Some((spec_text, spec)),
                                    },
                                )
                                .is_none(),
                            format!("duplicate contract {}", name.qualified()),
                        )?;
                    } else {
                        spec_text.push_str(text);
                        spec_text.push('\n');
                        open_spec = Some((scope, local, id, visibility, spec_text));
                    }
                    return Ok(());
                }
                if open.is_some() && text == "}" {
                    match open.take().unwrap() {
                        Body::Implementation(name, provider) => {
                            require(!provider.body.is_empty(), "empty implementation")?;
                            require(
                                self.providers.insert(name.clone(), provider).is_none(),
                                format!("duplicate implementation {}", name.qualified()),
                            )?;
                        }
                        Body::Representation(name, repr) => {
                            check_representation(&repr)?;
                            require(
                                self.representations.insert(name, repr).is_none(),
                                "duplicate representation",
                            )?;
                        }
                    }
                    return Ok(());
                }
                match open.as_mut() {
                    Some(Body::Implementation(_, provider)) => {
                        provider.body.push(source::instruction(text, number)?);
                        return Ok(());
                    }
                    Some(Body::Representation(_, repr)) => {
                        let fields: Vec<_> = text.split_whitespace().collect();
                        let ["field", field, ty, at] = fields.as_slice() else {
                            return Err("expected representation field NAME TYPE OFFSET".into());
                        };
                        identifier(field)?;
                        let at = at.parse::<usize>().map_err(|_| "invalid field offset")?;
                        require(
                            repr.fields
                                .insert((*field).into(), ((*ty).into(), at))
                                .is_none(),
                            "duplicate representation field",
                        )?;
                        return Ok(());
                    }
                    None => {}
                }

                let mut tokens: Vec<_> = text.split_whitespace().collect();
                let visibility = match tokens.first().copied() {
                    Some("pub") => {
                        tokens.remove(0);
                        Visibility::Public
                    }
                    Some("pub(package)") => {
                        tokens.remove(0);
                        Visibility::Package
                    }
                    _ => Visibility::Module,
                };
                if let ["module", name] = tokens.as_slice() {
                    require(
                        module.is_none() && matches!(visibility, Visibility::Module),
                        "one unqualified module declaration is required per file",
                    )?;
                    let current = Module::new(owner, name)?;
                    self.modules.insert(current.clone());
                    module = Some(current);
                    return Ok(());
                }
                let current = module
                    .as_ref()
                    .ok_or("declare the module before other declarations")?;
                match tokens.as_slice() {
                    ["contract", local, ":", id, "=", "spec", "{"] => {
                        require(open_spec.is_none(), "nested spec contract declaration")?;
                        open_spec = Some((
                            current.clone(),
                            (*local).into(),
                            (*id).into(),
                            visibility,
                            String::new(),
                        ));
                    }
                    ["contract", local, ":", id, "=", definition] => {
                        require(
                            source::contract_definition(id, definition),
                            "unsupported contract model",
                        )?;
                        let name = Name::in_module(current, local)?;
                        require(
                            self.contracts
                                .insert(
                                    name.clone(),
                                    Contract {
                                        visibility,
                                        id: (*id).into(),
                                        spec: None,
                                    },
                                )
                                .is_none(),
                            format!("duplicate contract {}", name.qualified()),
                        )?;
                    }
                    ["implementation", target, local, "implements", contract, "{"] => {
                        open = Some(Body::Implementation(
                            Name::in_module(current, local)?,
                            Provider {
                                visibility,
                                target: Target::parse(target)?,
                                contract: Some(Name::resolve(current, contract)?),
                                body: Vec::new(),
                            },
                        ));
                    }
                    ["implementation", target, local, "{"] => {
                        open = Some(Body::Implementation(
                            Name::in_module(current, local)?,
                            Provider {
                                visibility,
                                target: Target::parse(target)?,
                                contract: None,
                                body: Vec::new(),
                            },
                        ));
                    }
                    ["representation", name, model, size, alignment, "{"] => {
                        open = Some(Body::Representation(
                            Name::in_module(current, name)?,
                            Representation {
                                visibility,
                                model: (*model).into(),
                                size: size.parse().map_err(|_| "invalid workspace size")?,
                                alignment: alignment
                                    .parse()
                                    .map_err(|_| "invalid workspace alignment")?,
                                fields: BTreeMap::new(),
                            },
                        ));
                    }
                    ["test", local, "contract", contract, "corpus", corpus] => {
                        require(
                            matches!(visibility, Visibility::Module),
                            "test declarations have no visibility alias",
                        )?;
                        let name = Name::in_module(current, local)?;
                        let declaration = TestDeclaration {
                            name: name.clone(),
                            contract: Name::resolve(current, contract)?,
                            source: path.into(),
                            corpus: (*corpus).into(),
                        };
                        require(
                            self.tests.insert(name.clone(), declaration).is_none(),
                            format!("duplicate test {}", name.qualified()),
                        )?;
                    }
                    ["export", role, "as", symbol] => {
                        require(
                            matches!(visibility, Visibility::Module),
                            "export is independent of visibility",
                        )?;
                        // Built-in profiles export exactly their hardcoded
                        // ABI entries; custom workspaces export whichever
                        // registered entries they choose.  The symbol must
                        // be a valid C identifier either way: it becomes
                        // the linkable name a C client declares.
                        let role = match Role::parse(role) {
                            Ok(role) => {
                                require(
                                    EXPORTS.iter().any(|(r, name)| *r == role && name == symbol),
                                    "unsupported C ABI export",
                                )?;
                                role
                            }
                            Err(error) => {
                                // Unregistered names cannot validate here:
                                // parsing runs before registration.  Any
                                // valid identifier shape becomes a custom
                                // candidate; resolution rejects it unless a
                                // selected entry with that exact name
                                // exists, so a misspelled export still
                                // fails - one stage later, with the same
                                // certainty.
                                if custom_identifier(role).is_ok() {
                                    Role::Custom(intern(role))
                                } else {
                                    return Err(error);
                                }
                            }
                        };
                        require(
                            !symbol.is_empty()
                                && symbol
                                    .bytes()
                                    .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                                && !symbol.bytes().next().unwrap().is_ascii_digit(),
                            "C export symbol is not a valid C identifier",
                        )?;
                        require(
                            self.exports
                                .insert((current.clone(), role), (*symbol).into())
                                .is_none(),
                            "duplicate C export",
                        )?;
                    }
                    _ => return Err("unsupported workspace declaration".into()),
                }
                Ok(())
            })();
            step.map_err(|error| format!("{path}:{number}: {error}"))?;
        }
        require(
            module.is_some() && open.is_none() && open_spec.is_none(),
            format!("{path}: missing module or unterminated body"),
        )
    }
}

fn workspace_file(root: &Path, name: &str) -> Answer<PathBuf> {
    require(
        name.split('/').all(|part| {
            !part.is_empty() && part != "." && part != ".." && !part.contains(['\\', ':', '\0'])
        }),
        format!("expected a workspace-relative file path: {name}"),
    )?;
    let path = fs::canonicalize(root.join(name)).map_err(|e| format!("{name}: {e}"))?;
    require(
        path.starts_with(root) && path.is_file(),
        format!("file outside the local workspace: {name}"),
    )?;
    Ok(path)
}

fn require_visible(
    from: &Module,
    target: &Name,
    visibility: Visibility,
    specs: &BTreeMap<String, &PackageSpec>,
    in_test: bool,
) -> Answer<()> {
    let allowed = if from == &target.module {
        true
    } else if from.package == target.module.package {
        matches!(visibility, Visibility::Package | Visibility::Public)
    } else {
        let spec = specs
            .get(&from.package)
            .ok_or("requesting package is unknown")?;
        let production = spec.dependencies.contains(&target.module.package);
        let testing = in_test && spec.test_dependencies.contains(&target.module.package);
        if !production && !testing && spec.test_dependencies.contains(&target.module.package) {
            return Err(format!(
                "product reference to test-only dependency {}",
                target.qualified()
            ));
        }
        (production || testing) && matches!(visibility, Visibility::Public)
    };
    require(
        allowed,
        format!(
            "{} is not visible to {}::{}",
            target.qualified(),
            from.package,
            from.name
        ),
    )
}

fn visible_contract<'a>(
    defs: &'a Definitions,
    from: &Module,
    name: &Name,
    specs: &BTreeMap<String, &PackageSpec>,
    in_test: bool,
) -> Answer<&'a Contract> {
    let contract = defs
        .contracts
        .get(name)
        .ok_or_else(|| format!("unknown contract {}", name.qualified()))?;
    require_visible(from, name, contract.visibility, specs, in_test)?;
    Ok(contract)
}

fn package_index(manifest: &Manifest) -> Answer<BTreeMap<String, &PackageSpec>> {
    let mut specs = BTreeMap::new();
    for spec in &manifest.packages {
        identifier(&spec.name)?;
        require(
            !spec.sources.is_empty(),
            format!("package {} has no sources", spec.name),
        )?;
        require(
            specs.insert(spec.name.clone(), spec).is_none(),
            format!("duplicate package {}", spec.name),
        )?;
    }
    for spec in specs.values() {
        let mut seen = BTreeSet::new();
        for dependency in spec.dependencies.iter().chain(&spec.test_dependencies) {
            require(
                dependency != &spec.name
                    && specs.contains_key(dependency)
                    && seen.insert(dependency),
                format!(
                    "invalid or duplicate dependency {} in {}",
                    dependency, spec.name
                ),
            )?;
        }
    }
    Ok(specs)
}

fn select(
    manifest: &Manifest,
    entry: &Module,
    defs: &Definitions,
    specs: &BTreeMap<String, &PackageSpec>,
    stage: Stage,
) -> Answer<BTreeMap<Target, BTreeMap<Role, (Name, Option<Name>)>>> {
    let mut selected: BTreeMap<Target, BTreeMap<Role, (Name, Option<Name>)>> = BTreeMap::new();
    let mut role_contracts = BTreeMap::new();
    for recipe in &manifest.targets {
        require(
            !selected.contains_key(&recipe.target),
            "duplicate target recipe",
        )?;
        let (_, model, abi, loader) = machine_profiles(stage)
            .into_iter()
            .find(|row| row.0 == recipe.target)
            .ok_or("no machine support for declared target")?;
        let features: &[&str] = if stage.has_sse2() && recipe.target == Target::Native {
            &["sse2"]
        } else {
            &[]
        };
        require(
            recipe.model == model
                && recipe.abi == abi
                && recipe.loader == loader
                && recipe.cpu_features == features,
            "target recipe specifies an unsupported model, ABI, loader or feature",
        )?;
        let mut entries = BTreeMap::new();
        for selection in &recipe.entries {
            let name = Name::resolve(entry, &selection.provider)?;
            let provider = defs
                .providers
                .get(&name)
                .ok_or_else(|| format!("unknown implementation {}", name.qualified()))?;
            require_visible(entry, &name, provider.visibility, specs, false)?;
            require(
                provider.target == recipe.target,
                "provider target differs from the target recipe",
            )?;

            let want = selection
                .contract
                .as_deref()
                .map(|id| Name::resolve(entry, id))
                .transpose()?;
            require(
                want == provider.contract,
                format!(
                    "provider {} does not implement the selected nominal contract",
                    name.qualified()
                ),
            )?;
            let actual = match &want {
                Some(contract) => Some(
                    visible_contract(defs, entry, contract, specs, false)?
                        .id
                        .as_str(),
                ),
                None => None,
            };
            require(
                actual == selection.role.contract(stage),
                "provider contract differs from the role's machine contract",
            )?;
            if let Some(already) = role_contracts.insert(selection.role, want.clone()) {
                require(
                    already == want,
                    "targets must implement the same nominal contract for a role",
                )?;
            }
            require(
                entries.insert(selection.role, (name, want)).is_none(),
                "duplicate or ambiguous provider selection",
            )?;
        }

        let required: BTreeSet<_> = stage.roles(recipe.target).into_iter().collect();
        require(
            entries.keys().copied().collect::<BTreeSet<_>>() == required,
            format!(
                "target recipe has missing or extra roles: {:?}",
                recipe.target
            ),
        )?;
        selected.insert(recipe.target, entries);
    }
    require(
        !selected.is_empty(),
        "workspace must declare at least one execution target",
    )?;
    Ok(selected)
}

fn tests(
    defs: &Definitions,
    specs: &BTreeMap<String, &PackageSpec>,
    root: &Path,
    selected: &BTreeMap<Target, BTreeMap<Role, (Name, Option<Name>)>>,
) -> Answer<Vec<TestPlan>> {
    defs.tests
        .values()
        .map(|item| {
            let contract = visible_contract(defs, &item.name.module, &item.contract, specs, true)?;
            let bytes = read(&workspace_file(root, &item.corpus)?)?;
            let entry = if matches!(contract.id.as_str(), COPY | COPY64 | UP_STEP) {
                None
            } else {
                // Custom spec contracts test through the custom corpus
                // driver.  The entry under test is the selected role whose
                // provider implements this contract; resolution already
                // guarantees the selection is consistent across targets
                // because registration binds one contract per role.
                require(
                    contract.spec.is_some(),
                    format!("no supported test driver for {}", contract.id),
                )?;
                let qualified = item.contract.qualified();
                let mut roles = selected
                    .values()
                    .flat_map(|entries| entries.iter())
                    .filter(|(_, (_, contract_name))| {
                        contract_name.as_ref().map(Name::qualified).as_deref()
                            == Some(qualified.as_str())
                    })
                    .map(|(role, _)| *role);
                let role = roles
                    .next()
                    .ok_or_else(|| format!("test contract {qualified} has no selected provider"))?;
                let Role::Custom(name) = role else {
                    return Err(format!("test contract {qualified} selects a built-in role"));
                };
                Some(name.to_owned())
            };
            let plan = TestPlan {
                name: item.name.qualified(),
                contract: item.contract.qualified(),
                id: contract.id.clone(),
                source: item.source.clone(),
                corpus: item.corpus.clone(),
                corpus_digest: digest(&bytes),
                entry,
            };
            crate::workspace_test::parse(&plan, &bytes)?;
            Ok(plan)
        })
        .collect()
}

fn resolve(path: &Path, contents: &[u8]) -> Answer<(Loaded, Vec<u8>)> {
    let manifest: Manifest = parse_json(contents)?;
    require(
        manifest.schema == SCHEMA,
        "unsupported local workspace manifest schema",
    )?;
    let manifest_path = fs::canonicalize(path).map_err(|e| e.to_string())?;
    let root = manifest_path
        .parent()
        .ok_or("workspace manifest has no directory")?
        .to_path_buf();
    let stage = match Stage::parse(&manifest.profile) {
        Ok(stage) => stage,
        Err(_) => {
            // Custom workspaces name their own profile: any valid package
            // identifier that is not a built-in stage becomes the custom
            // stage identity, exactly as a flat custom package declaration
            // does in source.rs.  All further structure is package data.
            require_package_name(&manifest.profile)?;
            Stage::Custom(intern(&manifest.profile))
        }
    };
    require(
        stage != Stage::WasiStdout,
        "amber-wasi-stdout supports only flat .amber inputs; workspace composition is unsupported",
    )?;
    let (pkg, module) = manifest
        .entry
        .split_once("::")
        .ok_or("entry must identify package::module")?;
    let entry = Module::new(pkg, module)?;
    let specs = package_index(&manifest)?;

    let mut defs = Definitions::default();
    let mut paths = BTreeSet::new();
    let mut sources = BTreeMap::new();
    for spec in specs.values() {
        for source in &spec.sources {
            let path = workspace_file(&root, source)?;
            require(
                paths.insert(path.clone()),
                "source file listed more than once",
            )?;
            let contents = read(&path)?;
            let body = std::str::from_utf8(&contents).map_err(|e| format!("{source}: {e}"))?;
            defs.parse(&spec.name, source, body)?;
            sources.insert(source.clone(), digest(&contents));
        }
    }
    require(
        defs.modules.contains(&entry),
        "workspace entry module is missing",
    )?;
    for (name, provider) in &defs.providers {
        if let Some(contract) = &provider.contract {
            visible_contract(&defs, &name.module, contract, &specs, false)?;
        }
    }
    let representation = if stage.has_stream() {
        let key = manifest
            .representation
            .as_deref()
            .ok_or("stream workspace requires a named representation")?;
        let name = Name::resolve(&entry, key)?;
        let repr = defs
            .representations
            .get(&name)
            .ok_or("unknown workspace representation")?;
        require_visible(&entry, &name, repr.visibility, &specs, false)?;
        check_representation(repr)?;
        Some(name.qualified())
    } else {
        require(
            manifest.representation.is_none(),
            "workspace representation requires a stream profile",
        )?;
        None
    };
    if let Stage::Custom(package_name) = stage {
        // Register the workspace's custom entries before any role-keyed
        // lookup: selection, contract resolution and machine derivation all
        // read entry structure through the registry exactly as the flat
        // custom package path does.  Entries are the roles the target
        // recipes name; each one's contract comes from the provider the
        // recipe selects, and every target must agree on one contract —
        // checked during selection below.
        let mut registered = BTreeMap::new();
        for recipe in &manifest.targets {
            for selection in &recipe.entries {
                let Role::Custom(entry_name) = selection.role else {
                    return Err(format!(
                        "custom workspace recipes name custom entries, not built-in role {}",
                        format!("{:?}", selection.role)
                    ));
                };
                let name = Name::resolve(&entry, &selection.provider)?;
                let provider = defs
                    .providers
                    .get(&name)
                    .ok_or_else(|| format!("unknown implementation {}", name.qualified()))?;
                let contract_name = provider.contract.as_ref().ok_or_else(|| {
                    format!("custom entry {} implements no contract", name.qualified())
                })?;
                let contract = defs
                    .contracts
                    .get(contract_name)
                    .ok_or_else(|| format!("unknown contract {}", contract_name.qualified()))?;
                let (text, spec) = contract.spec.clone().ok_or_else(|| {
                    format!(
                        "custom entry contract {} is not a specification",
                        contract_name.qualified()
                    )
                })?;
                match registered.insert(selection.role, (contract.id.clone(), text, spec)) {
                    None => {}
                    Some(_existing) => {
                        return Err(format!(
                            "custom entry {} selected with conflicting contracts",
                            entry_name
                        ));
                    }
                }
            }
        }
        require(
            !registered.is_empty(),
            "custom workspace selects no entries",
        )?;
        let mut names: Vec<_> = registered.keys().copied().collect();
        names.sort();
        let mut entries = Vec::new();
        for role in names {
            let Role::Custom(entry_name) = role else {
                unreachable!()
            };
            let (id, text, spec) = registered[&role].clone();
            let mut native_forms = Vec::new();
            let mut wasm_forms = Vec::new();
            for recipe in &manifest.targets {
                for selection in &recipe.entries {
                    if selection.role != role {
                        continue;
                    }
                    let name = Name::resolve(&entry, &selection.provider)?;
                    let provider = &defs.providers[&name];
                    let mut forms = Vec::new();
                    for line in &provider.body {
                        let normalized = crate::native::normalize_native_form(&line.text);
                        if !forms.contains(&normalized) {
                            forms.push(normalized);
                        }
                    }
                    match recipe.target {
                        Target::Native => native_forms = forms,
                        Target::Wasm => wasm_forms = forms,
                    }
                }
            }
            entries.push(crate::registry::CustomEntry {
                name: entry_name,
                contract: intern(&id),
                spec,
                spec_text: text,
                native_forms,
                wasm_forms,
            });
        }
        crate::registry::register_package(crate::registry::CustomPackage {
            name: package_name,
            entries,
            targets: manifest
                .targets
                .iter()
                .map(|recipe| recipe.target)
                .collect(),
        })?;
        crate::registry::set_context(Some(package_name));
    }
    let selected = select(&manifest, &entry, &defs, &specs, stage)?;
    let tests = tests(&defs, &specs, &root, &selected)?;
    let selected_contracts: BTreeSet<_> = selected
        .values()
        .flat_map(|entries| {
            entries
                .values()
                .filter_map(|(_, contract)| contract.as_ref().map(Name::qualified))
        })
        .collect();
    require(
        tests
            .iter()
            .all(|test| selected_contracts.contains(&test.contract)),
        "test contract has no selected nominal provider in the product",
    )?;

    let mut providers = BTreeMap::new();
    let mut entries = BTreeMap::new();
    for (target, selection) in &selected {
        let mut target_lock = BTreeMap::new();
        for (role, (name, contract)) in selection {
            let implementation = &defs.providers[name];
            for instruction in &implementation.body {
                if let Some(symbol) = instruction.text.strip_prefix("call ") {
                    // Custom entries are call targets exactly as the native
                    // encoder resolves them: scoped to the registered
                    // package context, so a same-named entry elsewhere can
                    // never be picked up.  Built-in roles still parse
                    // directly.
                    let called = match Role::parse(symbol) {
                        Ok(role) => role,
                        Err(error) => {
                            if crate::registry::entry(symbol).is_some() {
                                Role::Custom(intern(symbol))
                            } else {
                                return Err(error);
                            }
                        }
                    };
                    let (callee, _) = selection.get(&called).ok_or("missing target callee")?;
                    require_visible(
                        &name.module,
                        callee,
                        defs.providers[callee].visibility,
                        &specs,
                        false,
                    )?;
                }
            }
            target_lock.insert(
                *role,
                Selected {
                    provider: name.qualified(),
                    contract: contract.as_ref().map(Name::qualified),
                    id: role.contract(stage).map(str::to_owned),
                },
            );
            entries.insert(
                (*target, *role),
                implementation
                    .body
                    .iter()
                    .map(|line| Line {
                        number: line.number,
                        text: line.text.clone(),
                        exact: line.exact.clone(),
                    })
                    .collect(),
            );
        }
        providers.insert(*target, target_lock);
    }
    // Export declarations belong to the entry module: the component's
    // external interface is a property of the composition root, not of
    // whichever module happens to define an entry.  Declaring one
    // elsewhere is almost certainly a mistake, so it is a precise error
    // rather than silently ignored.
    for ((scope, role), _) in &defs.exports {
        let label = match role {
            Role::Custom(name) => (*name).to_string(),
            _ => format!("{:?}", role),
        };
        require(
            scope == &entry,
            format!(
                "export of {label} belongs in the entry module {}::{}, not {}::{}",
                entry.package, entry.name, scope.package, scope.name
            ),
        )?;
    }
    let mut exports = BTreeMap::new();
    for ((scope, role), name) in &defs.exports {
        if scope == &entry {
            require(
                selected
                    .get(&Target::Native)
                    .is_some_and(|entries| entries.contains_key(role)),
                "C export has no native provider",
            )?;
            require(
                !exports.values().any(|existing| existing == name),
                format!("duplicate C export symbol {name}"),
            )?;
            exports.insert(*role, name.clone());
        }
    }
    let lock = WorkspaceLock {
        schema: LOCK_SCHEMA,
        profile: stage,
        manifest: digest(contents),
        representation,
        targets: machine_profiles(stage)
            .into_iter()
            .filter(|(target, _, _, _)| selected.contains_key(target))
            .map(|(target, model, abi, loader)| {
                (
                    target,
                    LockedTarget {
                        model,
                        abi,
                        loader,
                        features: if stage.has_sse2() && target == Target::Native {
                            &["sse2"]
                        } else {
                            &[]
                        },
                    },
                )
            })
            .collect(),
        sources,
        providers,
        exports: exports.clone(),
        tests: tests.clone(),
    };
    let mut bytes = serde_json::to_vec_pretty(&lock).map_err(|e| e.to_string())?;
    bytes.push(b'\n');
    let loaded = Loaded {
        package: Package { stage, entries },
        seal: Some(digest(&bytes)),
        exports: Some(exports),
        tests,
        root: Some(root),
    };
    Ok((loaded, bytes))
}

pub fn lock_path(manifest: &Path) -> PathBuf {
    manifest.with_extension("lock.json")
}

pub fn lock(manifest: &Path) -> Answer<String> {
    let (loaded, bytes) = resolve(manifest, &read(manifest)?)?;
    fs::write(lock_path(manifest), bytes).map_err(|e| e.to_string())?;
    loaded.seal.ok_or("missing workspace seal".into())
}

pub fn load(path: &Path) -> Answer<Loaded> {
    let contents = read(path)?;
    let body = std::str::from_utf8(&contents).map_err(|e| e.to_string())?;
    if body.trim_start().starts_with('{') {
        let (loaded, generated) = resolve(path, &contents)?;
        let existing = read(&lock_path(path))?;
        require(
            existing == generated,
            "workspace lock mismatch, resolve the reviewed inputs with lock",
        )?;
        Ok(loaded)
    } else {
        Ok(Loaded {
            package: source::parse(body)?,
            seal: None,
            exports: None,
            tests: vec![],
            root: None,
        })
    }
}
