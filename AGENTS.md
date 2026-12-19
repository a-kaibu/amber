# Amber repository agent notes

## Toolchain on this Windows host

Use the pinned Rust 1.100.0 gnullvm toolchain explicitly; the system PATH may otherwise select an incompatible MSVC linker/toolchain mixture:

```sh
export PATH="/c/Users/kota/prj/amber/target/bootstrap/rustup-home/toolchains/1.100.0-x86_64-pc-windows-gnullvm/bin:$PATH"
cargo fmt --all
cargo test --locked
cargo build --release --locked
```

Useful local tools:

- Python: `C:\Users\kota\AppData\Roaming\uv\python\cpython-3.11.13-windows-x86_64-none\python.exe`
- Node: `C:\Users\kota\.vite-plus\bin\node.exe`
- C++: `C:\Strawberry\c\bin\g++.exe`
- Go: `C:\Program Files\Go\bin\go.exe`

## Core validation commands

After a release build, representative local gates are:

```sh
PY=/c/Users/kota/AppData/Roaming/uv/python/cpython-3.11.13-windows-x86_64-none/python.exe
NODE=/c/Users/kota/.vite-plus/bin/node.exe
"$PY" tests/p0.py --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --node "$NODE" --out target/p0-check
"$PY" tests/p1_stream.py --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --node "$NODE" --out target/p1-stream-check
"$PY" tests/p1_stream.py --simd --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --node "$NODE" --out target/p2-stream-check
"$PY" tests/p1_stream.py --simd --workspace --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --node "$NODE" --out target/p2-workspace-check
"$PY" tests/workspace_runner.py --regressions --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --node "$NODE" --out target/workspace-check
"$PY" tests/p2_ffi.py --workspace --release --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --cxx 'C:/Strawberry/c/bin/g++.exe' --go 'C:/Program Files/Go/bin/go.exe' --out target/p2-ffi-check
"$PY" tests/p3_sub.py --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --node "$NODE" --out target/p3-check
"$PY" tests/zlib_stored.py --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --node "$NODE" --out target/zlib-stored-check
"$PY" tests/png_idat.py --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --node "$NODE" --out target/png-idat-check
"$PY" tests/png_zlib.py --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --node "$NODE" --out target/png-zlib-check
"$PY" tests/wasi_stdout.py --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --node "$NODE" --out target/wasi-check
"$PY" tests/attestation.py --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --out target/attestation-check
```

Representative custom-package migration gates (all on `harness_common`; each verifies both targets, executes the native model per case before issuing receipts, cross-checks an independent Python oracle, and refutes a wasm mutation with replay evidence):

```sh
"$PY" tests/byte_sum.py --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --node "$NODE" --out target/byte-sum-check
"$PY" tests/filter0_stream.py --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --node "$NODE" --out target/f0-check
"$PY" tests/filter1_stream.py --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --node "$NODE" --out target/f1-check
"$PY" tests/filter3_stream.py --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --node "$NODE" --out target/f3-check
"$PY" tests/compose_demo.py --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --node "$NODE" --out target/cd-check
```

Stage-3 composition gates (call composition, memory chaining, loop-carried calls; the certgen harness covers sumxor/copysum/copyloop positive+negative):

```sh
"$PY" tests/certgen_custom.py --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --node "$NODE" --out target/certgen-custom-check
"$PY" tests/byte_sum_inductive.py --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --node "$NODE" --out target/bsi-check
"$PY" tests/sum32_bounded.py --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --node "$NODE" --out target/s32b-check
"$PY" tests/twoloop_certgen.py --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --node "$NODE" --out target/twoloop-check
"$PY" tests/sub4_filter_certgen.py --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --node "$NODE" --out target/sub4-check
```

The filter2 rows2 certificate gate (the design's largest solverless audit -
five interleaved loops; generation and the independent audit each take tens
of minutes, so treat this as a slow acceptance gate rather than a quick
regression):

```sh
"$PY" tests/filter2_certgen.py --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --node "$NODE" --out target/filter2-certgen-check
```

Core IR proof-of-concept gate (the vertical slice of `docs/core-ir-design.md`:
type checking -> machine-code generation -> independent audit; needs the
coreirgen binary built first):

```sh
cargo build --release --locked --bin coreirgen
"$PY" tests/coreir_poc.py --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --node "$NODE" --out target/coreir-check
```

Finite machine-code minimality gate (the initial optimization-evidence
prototype in `docs/machine-optimality-design.md`; positive audits plus logical
CBOR mutations, no Linux execution requirement):

```sh
cargo build --release --locked --bin optproof
"$PY" tests/optproof.py --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --node "$NODE" --out target/optproof-check
```

Stage-4/5/6 workspace gate (custom entries composed across modules, common-CLI
tests, verified C component libraries with header generation; slow - several
bounded verifications):

```sh
"$PY" tests/workspace_custom.py --tool target/release/amber-machine.exe --prover target/release/amber-prover.exe --node "$NODE" --out target/ws-check
```

On this Windows host, Linux execution is expected to be reported as `not_run`. Do not treat that as a test failure; full Linux execution requires CI or a Linux x86-64 host.

`tests/attestation.py` is not idempotent in an existing output directory: `keygen` refuses to overwrite an existing secret key. Use a fresh `--out` directory when rerunning it.

## Verification foundation (kohaku Phase 1)

The Sail-derived instruction semantics and the certificate pipeline have
their own validation gates:

```sh
# Hardware conformance: Sail-derived bitvector semantics vs real x86-64
# execution (build isa_probe first; needs the Strawberry g++ on Windows,
# plain g++ on Linux):
"$PY" tests/isa_conformance.py --cxx 'C:/Strawberry/c/bin/g++.exe' --isa-probe target/release/isa_probe.exe --out target/isa-conformance

# Certified semantic lemmas + solver/checker unit tests (in the lib suite):
cargo test --release --locked --lib
```

Key facts about the new modules:

- `src/bv.rs` — shared bitvector expressions, concrete evaluation, and the
  Tseitin bit-blaster.  Encoding correctness is validated semantically
  through the certificate pipeline; do not trust a blast that has not
  been exercised by a theorem test.
- `src/csat.rs` — CDCL solver, generation-time tooling only, never part
  of the trusted base.  Its random-instance tests validate verdicts
  against brute force and certificates against the independent checker.
- `src/lrat.rs` — independent clausal-proof checker (RUP validation over
  the full preceding clause database).  Audit-side; keep it small and
  free of solver machinery.
- `src/isa_x86.rs` — transliteration of sail-x86 (MIT) ALU semantics with
  exact line citations.  Undefined flags are fresh input variables.
- Design document: `docs/architecture.md` — read it before changing the
  verification architecture.

## x86 decoder cross-check against the Intel executable specification

`tests/x86_spec_check.py` validates both artifact decoders (the flat
`x86.rs` decoder and the native custom-entry decoder in `native.rs`)
against Intel's machine-readable executable specification.  The spec is
NOT redistributed - clone it first (the file layout is referenced as
`target/sdm-spec`):

```sh
git clone --depth 1 https://github.com/intel/SDM target/sdm-spec
cargo build --release --locked --bin x86probe
"$PY" tests/x86_spec_check.py
```

The check derives operand routing authoritatively from the spec XMLs and
drives the real decoders through `src/bin/x86probe` across the register
permutation space (1600+ vectors): REX extension bits, operand direction,
width discipline, sign extension of immediates and displacements, branch
target arithmetic, and the fail-closed rejection boundaries.  Run it after
any decoder change.  CI runs it in the `spec-crosscheck` job.

## Evidence discipline

Stream witness hints in prover requests are untrusted generation input only. Audit must regenerate obligations from the decoded artifact and independently validate evidence embedded in the proof. Do not weaken exact artifact/layout/contract-set/binding checks to make tests pass.

## Digest-bound JSON files on Windows

Contract locks and corpora are hashed as file bytes. Python text-mode writes on this Windows host emit CRLF, while the repository canonicalizes text files to LF (`eol=lf`). After editing digest-bound files such as `examples/*contract-set.json` or `examples/*corpus.json`, write them as binary LF (for example `Path.write_bytes((json.dumps(..., indent=2) + "\n").encode())`) and recompute digests from those bytes. Otherwise Windows-generated lock/corpus digests will not match a Linux checkout.

## Local harness invocation on Windows

Bare `python` may resolve to the Windows Store stub (`WindowsApps/python`),
which dies silently after printing `Python ` — harnesses exit 49 with no
traceback.  Always invoke acceptance harnesses with the explicit interpreter
`/c/Users/kota/AppData/Roaming/uv/python/cpython-3.11.13-windows-x86_64-none/python.exe`
and a forward-slash `--node` path.

## Certificate family format: deterministic CBOR over a hash-consed term arena

Certificates, audit contracts, and evidence inputs are deterministic CBOR (RFC 8949 §4.2.1), NOT JSON.  The authoritative format specification is `docs/cbor-format.md` (CDDL); if implementation and document disagree, the implementation is wrong.  Key points for any work in this area:

- Terms are document-wide structurally hash-consed DAGs: flat integer-op nodes referencing children by index, children before parents, no duplicate structural nodes.  Decode-side canonicality validation is part of the trusted base.
- Rust encoders/decoders: `src/cbor.rs` (the codec), `src/certcbor.rs` (the document layer).  Python reference implementation for harnesses and evidence authoring: `tests/cborlite.py` + `tests/certdoc.py` — the two implementations cross-validate byte-exactly in the harnesses.
- Human/LLM inspection: `amber-machine inspect FILE` renders any document as table-preserving JSON (nodes stay `%n` references, never tree-expanded).
- Negative tests must mutate the logical document through certdoc and re-encode — bit-flipping CBOR mostly tests canonicity rejection, not semantic corruption.
- Outputs are exact bytes: never append newlines or re-serialize; the digest binding covers the file byte for byte, and equality assertions compare bytes.

## MODEL_ID bumps and certificate regeneration

`src/cert.rs::MODEL_ID` is hashed into every certificate; validation rejects
certificates whose model digest differs from the current build.  Any change
to the decoder, the symbolic semantics, the proof rules, composition, or the
spec-to-contract translation MUST bump the version string (see the comment
on the constant), and the committed artifacts must then be regenerated in
the same commit:

```sh
cargo build --release --locked --bin amber-certgen
./target/release/amber-certgen.exe byte_sum examples/byte-sum-certificate.cbor examples/byte-sum-audit-contract.cbor
./target/release/amber-certgen.exe copy_disjoint examples/copy-disjoint-certificate.cbor examples/copy-disjoint-audit-contract.cbor
./target/release/amber-certgen.exe copy2_chunked examples/copy2-chunked-certificate.cbor examples/copy2-chunked-audit-contract.cbor
```

certgen validates the evidence by full audit before writing, so a
successful regeneration is itself the positive check.  The harnesses
(`byte_sum_inductive.py`, `certgen_custom.py`, `copy2_acceptance.py`)
consume the committed certificates as fixtures and verify byte-identity of
regeneration — they fail until the artifacts are refreshed.
