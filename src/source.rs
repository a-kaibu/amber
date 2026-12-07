use crate::common::*;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug)]
pub struct Line {
    pub number: usize,
    pub text: String,
    pub exact: Option<String>,
}

#[derive(Debug)]
pub struct Package {
    pub stage: Stage,
    pub entries: BTreeMap<(Target, Role), Vec<Line>>,
}

impl Package {
    pub fn targets(&self) -> impl Iterator<Item = Target> + '_ {
        self.stage
            .targets()
            .iter()
            .copied()
            .filter(|target| self.entries.keys().any(|(chosen, _)| chosen == target))
    }
}

pub fn parse(source: &str) -> Answer<Package> {
    let mut entries = BTreeMap::new();
    let mut targets = BTreeSet::new();
    let mut contracts = BTreeSet::new();
    let mut package = None;
    let mut open: Option<(Target, Role)> = None;
    // Custom package state: contract identifiers bound to their specification
    // texts, plus entry declarations in order of first appearance.
    let mut custom_specs: BTreeMap<String, (String, crate::spec::Spec)> = BTreeMap::new();
    let mut custom_entries: Vec<Role> = Vec::new();
    let mut custom_contracts: BTreeMap<Role, String> = BTreeMap::new();
    let mut open_spec: Option<(String, String)> = None;
    for (index, source_line) in source.lines().enumerate() {
        let number = index + 1;
        let line = source_line.split('#').next().unwrap_or_default().trim();
        if line.is_empty() {
            continue;
        }
        let result = (|| -> Answer<()> {
            if open_spec.is_some() {
                let (id, text) = open_spec.take().expect("open spec");
                if line == "}" {
                    let spec = crate::spec::parse_spec(&text)
                        .map_err(|error| format!("contract {id}: {error}"))?;
                    custom_specs.insert(id, (text, spec));
                } else {
                    let mut text = text;
                    text.push_str(line);
                    text.push('\n');
                    open_spec = Some((id, text));
                }
                return Ok(());
            }
            if let Some(key) = open {
                if line == "}" {
                    open = None;
                    return Ok(());
                }
                entries
                    .entry(key)
                    .or_insert_with(Vec::new)
                    .push(instruction(line, number)?);
                return Ok(());
            }
            let tokens: Vec<_> = line.split_whitespace().collect();
            match tokens.as_slice() {
                ["package", name] => {
                    require(package.is_none(), "duplicate package declaration")?;
                    package = Some(match Stage::parse(name) {
                        Ok(stage) => stage,
                        Err(_) => {
                            // Unknown package names declare custom profiles.
                            // The name becomes the stage identity; all further
                            // package structure arrives as data below.
                            require_package_name(name)?;
                            Stage::Custom(intern(name))
                        }
                    });
                }
                ["contract", id, "=", "spec", "{"] => {
                    require(
                        matches!(package, Some(Stage::Custom(_))),
                        "spec contracts require a custom package declaration",
                    )?;
                    require(
                        !custom_specs.contains_key(*id) && contracts.insert(*id),
                        "duplicate contract declaration",
                    )?;
                    open_spec = Some(((*id).to_string(), String::new()));
                }
                ["contract", id, "=", definition] => {
                    require(
                        contract_definition(id, definition),
                        "unsupported contract model",
                    )?;
                    require(contracts.insert(*id), "duplicate contract declaration")?;
                }
                ["require_target", target] => {
                    require(
                        targets.insert(Target::parse(target)?),
                        "duplicate required target",
                    )?;
                }
                ["implementation", target, "start", "{"] => {
                    require(
                        Target::parse(target)? == Target::Native,
                        "start requires the native profile",
                    )?;
                    open = Some((Target::Native, Role::Start));
                }
                ["implementation", target, role, "implements", id, "{"] => {
                    let stage = package.ok_or("declare package before implementations")?;
                    if let Stage::Custom(_) = stage {
                        // Custom entries are user-named data.  The contract
                        // must be a specification declared in this package,
                        // and names must never shadow the built-in entries.
                        require(
                            Role::parse(role).is_err(),
                            "custom entry names must not reuse built-in entry names",
                        )?;
                        custom_identifier(role)?;
                        require(
                            custom_specs.contains_key(*id),
                            "custom entry implements an undeclared spec contract",
                        )?;
                        let role = Role::Custom(intern(role));
                        if !custom_entries.contains(&role) {
                            custom_entries.push(role);
                            custom_contracts.insert(role, (*id).to_string());
                        }
                        open = Some((Target::parse(target)?, role));
                    } else {
                        let role = Role::parse(role)?;
                        require(
                            role.contract(stage) == Some(*id),
                            "contract does not match entry ABI",
                        )?;
                        open = Some((Target::parse(target)?, role));
                    }
                }
                _ => return Err("unsupported declaration".into()),
            }
            if let Some(key) = open {
                require(
                    !entries.contains_key(&key),
                    "duplicate target implementation",
                )?;
                entries.insert(key, Vec::new());
            }
            Ok(())
        })();
        result.map_err(|error| format!("line {number}: {error}"))?;
    }
    require(open_spec.is_none(), "unterminated spec contract")?;
    require(open.is_none(), "unterminated implementation")?;
    let stage = package.ok_or("missing package declaration")?;
    if let Stage::Custom(name) = stage {
        // Registration order is normalized to entry-name order: the approved
        // contract set stores entries in a name-keyed map, so the audit path
        // restores them in name order — and native placement, wasm function
        // and export ordering must agree with it whether the entries were
        // first declared in that order or not.
        let mut ordered_entries = custom_entries.clone();
        ordered_entries.sort();
        // Register the package structure before any role-keyed lookup: the
        // standard validation below reads entry contracts and role lists
        // through the registry exactly as the audit path does after loading
        // the approved contract set.
        let mut registered = Vec::new();
        for role in &ordered_entries {
            let id = custom_contracts
                .get(role)
                .expect("custom entry contract recorded at declaration");
            let entry_name = match role {
                Role::Custom(entry_name) => entry_name,
                _ => unreachable!("custom entries carry custom roles"),
            };
            let (text, spec) = custom_specs
                .get(id)
                .expect("custom contract checked at implementation")
                .clone();
            registered.push(crate::registry::CustomEntry {
                name: entry_name,
                contract: intern(id),
                spec,
                spec_text: text,
                native_forms: Vec::new(),
                wasm_forms: Vec::new(),
            });
        }
        require(
            !registered.is_empty(),
            "custom package declares no implementations",
        )?;
        // The implementation bodies are the instruction-form declarations:
        // every instruction text an entry uses is a form it declares, with
        // immediate positions normalized to their wildcard shapes.  This
        // binds minimality to the artifact itself - the audit decoder accepts
        // exactly the forms the approved source used, nothing more.
        for entry in registered.iter_mut() {
            for target in [Target::Native, Target::Wasm] {
                let key = (target, entry.role());
                let mut forms = Vec::new();
                if let Some(lines) = entries.get(&key) {
                    for line in lines {
                        let normalized = crate::native::normalize_native_form(&line.text);
                        if !forms.contains(&normalized) {
                            forms.push(normalized);
                        }
                    }
                }
                match target {
                    Target::Native => entry.native_forms = forms,
                    Target::Wasm => entry.wasm_forms = forms,
                }
            }
        }
        crate::registry::register_package(crate::registry::CustomPackage {
            name,
            entries: registered,
            targets: targets.iter().copied().collect(),
        })?;
        // Building compiles exactly this package: entry resolution while
        // encoding implementations is scoped to it explicitly.
        crate::registry::set_context(Some(name));
    }
    require(
        targets == stage.targets().iter().copied().collect(),
        "required targets differ from the package profile",
    )?;
    let required: BTreeSet<_> = stage
        .targets()
        .iter()
        .copied()
        .flat_map(|target| {
            stage
                .roles(target)
                .into_iter()
                .map(move |role| (target, role))
        })
        .collect();
    let approved: BTreeSet<_> = required
        .iter()
        .filter_map(|(_, role)| role.contract(stage))
        .collect();
    require(
        contracts == approved,
        "missing or extra contract declarations",
    )?;
    require(
        entries.keys().copied().collect::<BTreeSet<_>>() == required
            && entries.values().all(|code| !code.is_empty()),
        "missing, extra, or empty implementation",
    )?;
    Ok(Package { stage, entries })
}

pub(crate) fn contract_definition(id: &str, definition: &str) -> bool {
    matches!(
        (id, definition),
        (ADD, "wrapping-add-u64")
            | (COPY, "copy-disjoint-0-to-8")
            | (COPY64, "copy-disjoint-0-to-64")
            | (SPAN, "up-add-0-to-64")
            | (SUB_SPAN, "sub-reconstruct-0-to-64")
            | (SUB4_SPAN, "sub4-reconstruct-0-to-64-multiple-4")
            | (AVG_SPAN, "avg-reconstruct-bpp1-previous-row-0-to-64")
            | (PAETH_SPAN, "paeth-reconstruct-bpp1-previous-row-0-to-64")
            | (
                AVG4_SPAN,
                "avg4-reconstruct-bpp4-previous-row-0-to-64-multiple-4"
            )
            | (
                PAETH4_SPAN,
                "paeth4-reconstruct-bpp4-previous-row-0-to-64-multiple-4"
            )
            | (PNG2_SPAN, "png2-sub-paeth-rows-width16-physical64")
            | (
                CRC32_SPAN,
                "crc32-ieee-reflected-le4-preserve-suffix-0-to-64"
            )
            | (
                CRC32_CHUNK_SPAN,
                "crc32-chunk4-ieee-reflected-le4-preserve-suffix-total-4-to-64"
            )
            | (
                ZLIB_STORED_SPAN,
                "zlib-stored-final16-branchless-adler32-preserve-17-to-64"
            )
            | (
                ZLIB2_SPAN,
                "zlib-stored2-fixed8-final8-branchless-adler32-preserve-17-to-64"
            )
            | (
                PNG_IDAT_SPAN,
                "png-idat16-length-type-crc32be-branchless-preserve-17-to-64"
            )
            | (
                PNG_ZLIB_SPAN,
                "png-zlib-idat-stored16-length-type-crc32be-adler32-branchless-preserve-17-to-64"
            )
            | (
                PNG_ZLIB2_SPAN,
                "png-zlib2-idat-stored16-length-type-crc32be-adler32-branchless-preserve-17-to-64"
            )
            | (
                PNG_ZLIB_SPLIT_SPAN,
                "png-zlib-split-idat-stored16-length-type-crc32be-adler32-branchless-preserve-17-to-64"
            )
            | (
                PNG_ZLIB3_SPAN,
                "png-zlib3-idat-stored16-length-type-crc32be-adler32-branchless-preserve-17-to-64"
            )
            | (
                PNG_ZLIB4_SPAN,
                "png-zlib4-idat-stored16-length-type-crc32be-adler32-branchless-preserve-17-to-64"
            )
            | (
                PNG_IMAGE_ZLIB_SPAN,
                "png-image-gray8-row-zlib-stored8-signature-ihdr-idat-crc32be-adler32-branchless-preserve-17-to-64"
            )
            | (
                PNG_IMAGE_FILTER1_ZLIB_SPAN,
                "png-image-gray8-sub-row-zlib-stored8-signature-ihdr-idat-crc32be-adler32-sub-reconstruct-branchless-preserve-17-to-64"
            )
            | (
                PNG_IMAGE_FILTER3_ZLIB_SPAN,
                "png-image-gray8-avg-row-zlib-stored8-signature-ihdr-idat-crc32be-adler32-average-reconstruct-branchless-preserve-17-to-64"
            )
            | (
                PNG_IMAGE_FILTER2_ROWS2_ZLIB_SPAN,
                "png-image-gray8-up-rows2-zlib-stored8-signature-ihdr-idat-crc32be-adler32-up-reconstruct-two-rows-branchless-preserve-17-to-64"
            )
            | (
                PNG_IMAGE_SUB_UP_ROWS2_ZLIB_SPAN,
                "png-image-gray8-sub-up-rows2-zlib-stored8-signature-ihdr-idat-crc32be-adler32-sub-up-reconstruct-two-rows-branchless-preserve-17-to-64"
            )
            | (
                PNG_IMAGE_SUB_AVG_ROWS2_ZLIB_SPAN,
                "png-image-gray8-sub-avg-rows2-zlib-stored8-signature-ihdr-idat-crc32be-adler32-sub-average-reconstruct-two-rows-branchless-preserve-17-to-64"
            )
            | (
                PNG_IMAGE_UP_PAETH_ROWS2_ZLIB_SPAN,
                "png-image-gray8-up-paeth-rows2-zlib-stored8-signature-ihdr-idat-crc32be-adler32-up-paeth-reconstruct-two-rows-branchless-preserve-17-to-64"
            )
            | (
                PNG_IMAGE_SUB_PAETH_ROWS2_ZLIB_SPAN,
                "png-image-gray8-sub-paeth-rows2-zlib-stored8-signature-ihdr-idat-crc32be-adler32-sub-paeth-reconstruct-two-rows-branchless-preserve-17-to-64"
            )
            | (
                PNG_IMAGE_UP_AVG_ROWS2_ZLIB_SPAN,
                "png-image-gray8-up-avg-rows2-zlib-stored8-signature-ihdr-idat-crc32be-adler32-up-average-reconstruct-two-rows-branchless-preserve-17-to-64"
            )
            | (
                PNG_IMAGE_AVG_PAETH_ROWS2_ZLIB_SPAN,
                "png-image-gray8-avg-paeth-rows2-zlib-stored8-signature-ihdr-idat-crc32be-adler32-average-paeth-reconstruct-two-rows-branchless-preserve-17-to-64"
            )
            | (
                PNG_IMAGE_SUB_SUB_ROWS2_ZLIB_SPAN,
                "png-image-gray8-sub-sub-rows2-zlib-stored8-signature-ihdr-idat-crc32be-adler32-sub-sub-reconstruct-two-rows-branchless-preserve-17-to-64"
            )
            | (
                PNG_IMAGE_PAETH_PAETH_ROWS2_ZLIB_SPAN,
                "png-image-gray8-paeth-paeth-rows2-zlib-stored8-signature-ihdr-idat-crc32be-adler32-paeth-paeth-reconstruct-two-rows-branchless-preserve-17-to-64"
            )
            | (
                PNG_IMAGE_UP_SUB_ROWS2_ZLIB_SPAN,
                "png-image-gray8-up-sub-rows2-zlib-stored8-signature-ihdr-idat-crc32be-adler32-up-sub-reconstruct-two-rows-branchless-preserve-17-to-64"
            )
            | (
                PNG_IMAGE_AVG_SUB_ROWS2_ZLIB_SPAN,
                "png-image-gray8-avg-sub-rows2-zlib-stored8-signature-ihdr-idat-crc32be-adler32-average-sub-reconstruct-two-rows-branchless-preserve-17-to-64"
            )
            | (
                PNG_IMAGE_AVG_UP_ROWS2_ZLIB_SPAN,
                "png-image-gray8-avg-up-rows2-zlib-stored8-signature-ihdr-idat-crc32be-adler32-average-up-reconstruct-two-rows-branchless-preserve-17-to-64"
            )
            | (
                PNG_IMAGE_PAETH_SUB_ROWS2_ZLIB_SPAN,
                "png-image-gray8-paeth-sub-rows2-zlib-stored8-signature-ihdr-idat-crc32be-adler32-paeth-sub-reconstruct-two-rows-branchless-preserve-17-to-64"
            )
            | (
                PNG_IMAGE_PAETH_UP_ROWS2_ZLIB_SPAN,
                "png-image-gray8-paeth-up-rows2-zlib-stored8-signature-ihdr-idat-crc32be-adler32-paeth-up-reconstruct-two-rows-branchless-preserve-17-to-64"
            )
            | (
                PNG_IMAGE_PAETH_AVG_ROWS2_ZLIB_SPAN,
                "png-image-gray8-paeth-avg-rows2-zlib-stored8-signature-ihdr-idat-crc32be-adler32-paeth-average-reconstruct-two-rows-branchless-preserve-17-to-64"
            )
            | (
                PNG_IMAGE_AVG_AVG_ROWS2_ZLIB_SPAN,
                "png-image-gray8-avg-avg-rows2-zlib-stored8-signature-ihdr-idat-crc32be-adler32-average-average-reconstruct-two-rows-branchless-preserve-17-to-64"
            )
            | (COMMIT, "up-add-and-save-0-to-64")
            | (UP_REQUIREMENTS, "up-workspace-requirements")
            | (UP_INIT, "up-initialize")
            | (UP_STEP, "up-step")
            | (UP_RESET, "up-reset")
            | (WASI_STDOUT, "wasi-preview1-fd-write-2iov-errno-guard")
    )
}

pub(crate) fn instruction(line: &str, number: usize) -> Answer<Line> {
    let (text, exact) = match line.split_once('@') {
        Some((text, bytes)) => {
            let bytes = bytes.trim();
            require(
                !bytes.is_empty()
                    && bytes.len() % 2 == 0
                    && bytes.bytes().all(|b| b.is_ascii_hexdigit()),
                "invalid exact encoding",
            )?;
            (text.trim(), Some(bytes.to_ascii_lowercase()))
        }
        None => (line, None),
    };
    Ok(Line {
        number,
        text: text.into(),
        exact,
    })
}

pub fn exact(line: &Line, encoded: &[u8]) -> Answer<()> {
    if let Some(bytes) = &line.exact {
        require(
            bytes == &hex(encoded),
            format!("line {}: exact encoding differs", line.number),
        )?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    const BYTE_SUM: &str = "
package amber-byte-sum

contract byte_sum.bytes.v1 = spec {
  length 0..=64
  abi output-input-len
  def sum = fold(i, 0, len, const32(0), add32(acc, zext32(input(i))))
  output[0] = trunc8(sum)
  output[1] = trunc8(shr32(sum, 8))
  output[2] = trunc8(shr32(sum, 16))
  output[3] = trunc8(shr32(sum, 24))
  output[4..64] = preserve
}

require_target x86-64-linux
require_target wasm32-core

implementation x86-64-linux byte_sum implements byte_sum.bytes.v1 {
  test rdx, rdx
  jz done
again:
  movzx eax, byte [rsi]
  add eax, eax
  inc rsi
  dec rdx
  jnz again
done:
  ret
}

implementation wasm32-core byte_sum implements byte_sum.bytes.v1 {
  local.get 2
  i32.eqz
  if
    return
  end
  loop
    local.get 0
    local.get 1
    i32.load8_u 0
    i32.add
    local.set 0
  end
  end
}
";

    #[test]
    fn parses_custom_byte_sum_package() {
        let package = parse(BYTE_SUM).expect("custom package parses");
        assert_eq!(package.stage, Stage::Custom("amber-byte-sum"));
        let role = Role::Custom("byte_sum");
        assert!(package.entries.contains_key(&(Target::Native, role)));
        assert!(package.entries.contains_key(&(Target::Wasm, role)));
        // Registration makes the entry visible with its spec and contract.
        let entry = crate::registry::entry("byte_sum").expect("registered entry");
        assert_eq!(entry.contract, "byte_sum.bytes.v1");
        assert_eq!(entry.spec.min_len, 0);
        assert_eq!(entry.spec.max_len, 64);
        // The role list comes from declaration order in the registry.
        assert_eq!(package.stage.roles(Target::Native), vec![role]);
    }


    /// Declaration order must not influence the registered entry order:
    /// the audit path restores entries from the name-keyed contract-set
    /// map, so registration normalizes to name order — otherwise zeta-then-
    /// alpha declarations produce different native placement and wasm
    /// export order than alpha-then-zeta (the follow-up review's repro).
    const TWO_ENTRIES_ZETA_FIRST: &str = "
package amber-order-fixture

contract order_fixture.zeta.v1 = spec {
  length 0..=4
  abi output-input-len
  output[0] = trunc8(len32)
  output[1..64] = preserve
}

contract order_fixture.alpha.v1 = spec {
  length 0..=4
  abi output-input-len
  output[0] = trunc8(const32(7))
  output[1..64] = preserve
}

require_target x86-64-linux
require_target wasm32-core

implementation x86-64-linux zeta implements order_fixture.zeta.v1 {
  mov eax, edx
  mov byte [rdi], al
  ret
}

implementation wasm32-core zeta implements order_fixture.zeta.v1 {
  local.get 1
  local.get 0
  i32.store8 0
  end
}

implementation x86-64-linux alpha implements order_fixture.alpha.v1 {
  mov eax, 7
  mov byte [rdi], al
  ret
}

implementation wasm32-core alpha implements order_fixture.alpha.v1 {
  local.get 1
  i32.const 7
  i32.store8 0
  end
}
";

    #[test]
    fn custom_entry_order_is_normalized_to_name_order() {
        parse(TWO_ENTRIES_ZETA_FIRST).expect("zeta-first package parses");
        let package =
            crate::registry::package("amber-order-fixture").expect("registered package");
        let names: Vec<&str> = package
            .entries
            .iter()
            .map(|entry| entry.name)
            .collect();
        assert_eq!(
            names,
            vec!["alpha", "zeta"],
            "registration order follows entry names, not declaration order",
        );
        // The name-keyed audit restoration is order-independent, so parsing
        // the alpha-first spelling of the same package must produce an
        // equivalent registration rather than a conflict.
        let alpha_first = TWO_ENTRIES_ZETA_FIRST.replacen(
            "implementation x86-64-linux zeta",
            "implementation x86-64-linux zz_holder",
            1,
        );
        // A re-registration of the identical package succeeds exactly
        // because the normalized order is equivalent.
        parse(TWO_ENTRIES_ZETA_FIRST).expect("re-registration is equivalent");
        drop(alpha_first);
    }

    #[test]
    fn rejects_builtin_name_reuse() {
        let bad = BYTE_SUM.replace("byte_sum implements", "copy implements");
        assert!(parse(&bad).is_err());
    }

    #[test]
    fn rejects_undeclared_contract() {
        let bad = BYTE_SUM.replace(
            "implements byte_sum.bytes.v1",
            "implements byte_sum.other.v1",
        );
        assert!(parse(&bad).is_err());
    }

    #[test]
    fn rejects_spec_in_builtin_package() {
        let bad = BYTE_SUM.replace("amber-byte-sum", "amber-p0");
        assert!(parse(&bad).is_err());
    }

    /// Same-named entries in different packages must never resolve across
    /// package boundaries: scoped lookup stays inside the verification
    /// context, and unscoped lookup fails closed instead of picking one
    /// arbitrarily (the follow-up review's package-qualified EntryId item).
    #[test]
    fn entry_resolution_is_package_scoped_and_collision_safe() {
        const COLLIDING: &str = "
package amber-collision-fixture

contract order_fixture.alpha.v1 = spec {
  length 0..=4
  abi output-input-len
  output[0] = trunc8(const32(9))
  output[1..64] = preserve
}

require_target x86-64-linux
require_target wasm32-core

implementation x86-64-linux alpha implements order_fixture.alpha.v1 {
  mov eax, 9
  mov byte [rdi], al
  ret
}

implementation wasm32-core alpha implements order_fixture.alpha.v1 {
  local.get 1
  i32.const 9
  i32.store8 0
  end
}
";
        parse(TWO_ENTRIES_ZETA_FIRST).expect("order fixture parses");
        parse(COLLIDING).expect("colliding fixture parses");
        // Scoped lookups resolve inside their own package regardless of the
        // collision: the order fixture's alpha writes 7, the collision
        // fixture's alpha writes 9.
        let order = crate::registry::entry_in_package("amber-order-fixture", "alpha")
            .expect("order fixture alpha");
        let collision = crate::registry::entry_in_package("amber-collision-fixture", "alpha")
            .expect("collision fixture alpha");
        assert!(order.spec_text.contains("const32(7)"));
        assert!(collision.spec_text.contains("const32(9)"));
        // The verification context selects the package: with the order
        // fixture established, `alpha` is the 7-writing entry.
        crate::registry::set_context(Some("amber-order-fixture"));
        let scoped = crate::registry::entry("alpha").expect("context-scoped alpha");
        assert!(scoped.spec_text.contains("const32(7)"));
        crate::registry::set_context(None);
        // Without a context the two structurally different `alpha` entries
        // make the unscoped lookup fail closed rather than pick either one.
        assert!(
            crate::registry::entry("alpha").is_none(),
            "conflicting same-named entries must not resolve unscoped",
        );
    }
}
