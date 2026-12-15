# distribution Specification

## Purpose

Release tarballs for Linux and macOS, a container image and thin Python and TypeScript wrappers, so that LeanRDF's checkers and MCP server run without a Lean toolchain, with checksums and build provenance.

## Requirements

### Requirement: Release executables
A release SHALL ship the executables `leanrdf-check`, `leanrdf-decide`, `leanrdf-shacl`, `leanrdf-sparql`, `leanrdf-gate`, `leanrdf-policy`, `leanrdf-sg` and `leanrdf-mcp`, each built by `lake build` in its package on the pinned toolchain. It SHALL NOT ship the Elpi tools (`leanrdf-demo`, `leanrdf-oxilite`, `leanrdf-classify`, `leanrdf-bench-stages`) nor the test, benchmark, fuzzing and trust-manifest executables.

#### Scenario: The eight executables are staged
- **WHEN** `scripts/dist.sh` runs
- **THEN** the staged `bin/` holds exactly the eight executables, each from its package's `.lake/build/bin/`

#### Scenario: The Elpi tools are not shipped
- **WHEN** the list of executables of `scripts/dist.sh` is inspected
- **THEN** it names no executable of `leanrdf-elpi`, `leanrdf-fuzz` or `leanrdf-trust`

### Requirement: Release tarball
`scripts/dist.sh` SHALL write `leanrdf-VERSION-OS-ARCH.tar.gz`, where VERSION is `LeanRDF.release`, OS is `linux` or `darwin` and ARCH is `x86_64` or `arm64`, holding one directory of that name with `bin/`, `LICENSE-MIT`, `LICENSE-APACHE`, `README.md` and `SHA256SUMS` of the other files, and a file `leanrdf-VERSION-OS-ARCH.tar.gz.sha256` with the tarball's digest. It SHALL fail when a package of an executable is not at that version.

#### Scenario: The tarball names its version and platform
- **WHEN** `scripts/dist.sh` runs on macOS arm64 at version 0.9.0
- **THEN** it writes `dist/leanrdf-0.9.0-darwin-arm64.tar.gz` and `dist/leanrdf-0.9.0-darwin-arm64.tar.gz.sha256`

#### Scenario: Checksums cover every file
- **WHEN** the tarball is unpacked and `SHA256SUMS` is checked in its directory
- **THEN** every executable, both licences and the README match

### Requirement: No Lean toolchain needed
The released executables SHALL run with no Lean toolchain installed: they SHALL link only the system's C and C++ libraries (on Linux the C library and its companions, on macOS `/usr/lib` and `/System/Library`), which `scripts/dist.sh` SHALL check with `ldd` or `otool -L` before packing. `scripts/dist-smoke.sh` SHALL run them from a fresh directory outside the repository with an empty environment and `PATH=/usr/bin:/bin`.

#### Scenario: Only system libraries are linked
- **WHEN** an executable links a shared library outside the system's
- **THEN** `scripts/dist.sh` fails and names the library

#### Scenario: The executables run with an empty environment
- **WHEN** `scripts/dist-smoke.sh` runs on a tarball
- **THEN** no `lean`, `lake` or `elan` is on the test PATH; `leanrdf-check` reports `proven` (exit 0) on a recorded certificate and `input-error` (exit 3) on a missing file, `leanrdf-decide` `refuted` (5), `leanrdf-shacl` `rejected` (1), `leanrdf-sparql` `proven` (0); and `leanrdf-mcp` answers `initialize` and a `tools/call` of `check` with a proven verdict

### Requirement: Release workflow
`.github/workflows/release.yaml` SHALL run on a push of a tag `v*` and on `workflow_dispatch` with an input `dry_run`, true by default. It SHALL build and smoke-test tarballs on `ubuntu-latest` (x86_64) and `macos-latest` (arm64) with the pinned toolchain, installed as CI installs it, and upload each as a workflow artifact. Its actions SHALL use majors that run on Node 24.

#### Scenario: Only a tag push publishes
- **WHEN** the workflow runs on a pull request branch by `workflow_dispatch` with `dry_run` true
- **THEN** the tarballs are workflow artifacts, no release asset is uploaded, no provenance is recorded and no image is pushed

### Requirement: Tag publishing
Only on a tag push, or a dispatch on a tag with `dry_run` false, the release workflow SHALL check that the tag is `v` followed by the release version, record SLSA build provenance of the tarballs, and attach the tarballs and a `SHA256SUMS` of them to the GitHub release of the tag. Write permissions SHALL be granted to the publishing jobs only.

#### Scenario: A tag push attaches the tarballs
- **WHEN** the tag `vX.Y.Z` is pushed and both tarballs build
- **THEN** `leanrdf-X.Y.Z-linux-x86_64.tar.gz`, `leanrdf-X.Y.Z-darwin-arm64.tar.gz` and `SHA256SUMS` are attached to the release `vX.Y.Z`, and `gh attestation verify` accepts each tarball

### Requirement: Container image
The repository SHALL have a multi-stage `Dockerfile`: a build stage that installs elan and the pinned toolchain and runs `scripts/dist.sh`, and a final `debian:bookworm-slim` stage with only the staged executables on `PATH`, the licences and the README, run as a non-root user in `/work`, with no entrypoint. The release workflow SHALL build and run the image, and push it to `ghcr.io/volland/rdf-lean:VERSION` and `:latest` on a tag push only.

#### Scenario: The image runs a checker without Lean
- **WHEN** `docker run --rm -v "$PWD/examples/certificate-check:/work" IMAGE leanrdf-check --data university.nt --query query-kurt-person.nt --cert kurt-person.json --json` runs
- **THEN** the verdict is `proven` with exit 0, and the image contains no Lean toolchain

### Requirement: Language wrappers
The repository SHALL have a Python package `leanrdf` (`wrappers/python/`, Python ≥ 3.9, standard library only) and a TypeScript package `@leanrdf/client` (`wrappers/typescript/`, Node.js ≥ 18, no runtime dependencies) at the release version. Each SHALL offer the nine tools of `leanrdf-mcp` as functions, mapping arguments to flags as `leanrdf-mcp` does, `--json` last, and run the executable in `LEANRDF_BIN` or else on `PATH`.

#### Scenario: Arguments map as in the MCP server
- **WHEN** `gate` is given `clash` `["a.json", "b.json"]` and `tx` 9
- **THEN** the command line is `leanrdf-gate admit … --tx 9 --first-eid 40 --clash a.json --clash b.json --json`, the list the MCP server's test expects

#### Scenario: Every tool runs on the examples
- **WHEN** the wrappers' tests run with `LEANRDF_BIN` naming a staged `bin/`
- **THEN** each function returns the verdict and exit code the command line gives on the files of `examples/`, in Python and in TypeScript

#### Scenario: Tests skip without executables
- **WHEN** the tests run with no `LEANRDF_BIN` and no executables on `PATH`
- **THEN** the argument-mapping tests pass and the tests that run executables are skipped

#### Scenario: The wrappers carry the release version
- **WHEN** `scripts/check_release.py` runs
- **THEN** `pyproject.toml`, `leanrdf.__version__` and `package.json` are at the release version, and `package.json` has no runtime dependencies

#### Scenario: The wrappers pass axioms
- **WHEN** `entail` is given `axioms` `"r.n3"`
- **THEN** the command line has `--axioms r.n3` before `--json`

#### Scenario: The wrappers pass a query regime
- **WHEN** `query` is given `regime` `"rdfs"` and `axioms` `"r.n3"`
- **THEN** the command line has `--regime rdfs --axioms r.n3` before `--json`

### Requirement: Wrapper verdicts
A wrapper call SHALL return the verdict, the exit code, the theorem and the parsed JSON of the command line, adding none of its own. Exit code 3 SHALL raise (in TypeScript, reject with) an input error; every other verdict SHALL be returned. Each function's documentation SHALL say that `unknown` never means `refuted`.

#### Scenario: Only input errors raise
- **WHEN** `check` is called with a data file that does not exist, and `entail` with `max_triples` 1
- **THEN** the first raises the input error with the verdict `input-error` and exit 3, and the second returns the verdict `unknown` with exit 1

### Requirement: Manual publishing
No workflow SHALL publish the wrappers to PyPI or npm. Each wrapper's README SHALL document the manual steps a maintainer runs to publish it.

#### Scenario: No workflow publishes the wrappers
- **WHEN** the workflows and `package.json` are inspected
- **THEN** none runs `twine`, `npm publish` or a publish script

### Requirement: Wrapper explanations
The Python and TypeScript wrappers SHALL offer `explain` (`leanrdf-check --explain`, with `data`, `query`, `cert`, `countermodel`, `regime`, `datatypes` and `axioms`) and the `minimize` (Boolean) and `out` arguments of `check`, mapped as the MCP server maps them.

#### Scenario: The wrappers explain
- **WHEN** `explain` is called on the subclass chain, the NDA certificate with `axioms`, a tampered certificate and Dave's countermodel, and `check` with `minimize` on the padded certificate
- **THEN** the explanation has 9 steps, the NDA assumptions are both rules, the tampered certificate gives `rejected` with no explanation, one triple is false in the model, and `minimized` is 12 → 9; a non-Boolean `minimize` raises before anything runs
