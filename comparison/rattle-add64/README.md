# Rattle comparison fixture: add64

This directory archives the Rattle-side artifact of the comparison experiment
described in `docs/machine-optimality-design.md` ("Relation to the Rattle
comparison PoC").  It is reference material, not part of the Amber build; the
files are plain AnTT source checked by the AnTT proof checker against Rattle's
assembly logic.

## Contents

- `Add64.antt` — the fixture module.  Proves that the machine-code body
  `mov rax (reg rdi); add rax (reg rsi); ret` implements the wrapping-addition
  contract `result = (x + y) mod 2^64` for inputs `x` in `rdi`, `y` in `rsi`,
  result in `rax`, as a fully parameterized `RattleAssembly.Body.Implements`
  record.  Also proves (`code-bytes`) the logic's canonical encoding of the
  body: `48 8b c7 48 03 c6 c3`.
- `Lib.antt` — the project root module (`pub mod Add64`).
- `antt-project.json` — the project file mounting `RattleAssembly` and the
  `std`/`native` libraries from a Rattle source checkout.

## Layout expected by the project file

```
fixture/
  antt-project.json
  src/
    Lib.antt
    Add64.antt
```

The mounts in `antt-project.json` assume the fixture directory sits next to a
Rattle checkout at `../src/rattle` (adjust the paths to wherever the Rattle
tree lives).  The Rattle baseline used for the experiment is public commit
`3237c1496bb7566637d2bacf51c67d8c984d4e56`; only the `antt` crate sources and
`rattle/logic/{assembly,semantics}` libraries are needed — no Bazel bootstrap.

## Reproduction

Build the AnTT proof checker standalone (no Rattle compiler bootstrap needed):

```sh
cd rattle/antt            # inside a Rattle checkout
cargo build --release     # ~14 minutes on a 20-core x86-64 host
```

Then check the fixture:

```sh
export ANTT_CACHE_DIR=$(mktemp -d)
/path/to/antt check src --no-cache     # full independent re-check
```

Expected result: `src/Add64.antt: 7 declaration(s) admitted, 0 rejected`.
The deeper slow-kernel re-check (independent kernel whose rules carry the
project's machine-checked soundness proof):

```sh
export ANTT_CACHE_DIR=$(mktemp -d)
/path/to/antt check src
/path/to/antt-core --allow-native-ext nat,char,string \
  --show OptproofFixture.Add64.add64-implements "$ANTT_CACHE_DIR"
```

Expected result: `passed`, reporting that the theorem rests on 1704 other
items, that 369 items took an answer from native code (the `nat` arithmetic
extension), and that there are no axioms.

## Mutation check

Replacing `add` with `sub` in the instruction body makes the proof fail with
`NoProofFound` on the residual goal `(x + 2^64 - y) % 2^64 ≡ sum x y`: the
machine semantics genuinely computes instruction-level arithmetic, so the
correctness proof is not vacuous.

## Measured results (20-core x86-64 Linux host, December 2026)

| measurement | value |
|---|---|
| fixture check, cold (`--no-cache`, whole dependency closure) | 1.26 s wall, 188 MB max RSS |
| fixture check, warm cache | 0.11 s |
| `antt-core` slow-kernel re-check of `add64-implements` | 0.29 s, passed, 0 axioms |
| RattleAssembly logic library baseline | 1165 declarations admitted |

See the design document for the full comparison table against the Amber-side
evidence measurements taken on the same host.
