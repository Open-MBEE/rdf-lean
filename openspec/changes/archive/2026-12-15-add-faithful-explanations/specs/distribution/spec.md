## MODIFIED Requirements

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

## ADDED Requirements

### Requirement: Wrapper explanations
The Python and TypeScript wrappers SHALL offer `explain` (`leanrdf-check --explain`, with `data`, `query`, `cert`, `countermodel`, `regime`, `datatypes` and `axioms`) and the `minimize` (Boolean) and `out` arguments of `check`, mapped as the MCP server maps them.

#### Scenario: The wrappers explain
- **WHEN** `explain` is called on the subclass chain, the NDA certificate with `axioms`, a tampered certificate and Dave's countermodel, and `check` with `minimize` on the padded certificate
- **THEN** the explanation has 9 steps, the NDA assumptions are both rules, the tampered certificate gives `rejected` with no explanation, one triple is false in the model, and `minimized` is 12 → 9; a non-Boolean `minimize` raises before anything runs
