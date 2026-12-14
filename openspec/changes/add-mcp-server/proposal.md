## Why

Agents are LeanRDF's main users, and today they reach its checkers by running a command line and parsing its output. Every command line already prints a JSON verdict (`--json`, the first half of F3), but an agent still has to know the executables, their flags and their exit codes. The Model Context Protocol is how agent hosts discover and call tools. An MCP server that serves the command lines as tools removes the last hand-written glue between an agent and a certified answer, without adding a place where that answer could be rephrased.

## What Changes

- New Lake package `mcp/` (`leanrdf-mcp` 0.9.0, MIT OR Apache-2.0), requiring by path `leanrdf`, `leanrdf-sparql`, `leanrdf-shacl`, `leanrdf-check`, `leanrdf-decide`, `leanrdf-gate` and `leanrdf-policy`. No lean-elpi.
- The executable `leanrdf-mcp`: MCP over stdio, JSON-RPC 2.0, one message per line, with `initialize`, `notifications/initialized`, `ping`, `tools/list` and `tools/call`.
- Eight tools, each a command line called in-process with `--json`:
  - `check`, `check_countermodel` and `impact` (`leanrdf-check`);
  - `entail` (`leanrdf-decide`);
  - `validate` (`leanrdf-shacl validate`);
  - `query` (`leanrdf-sparql query`);
  - `gate` (`leanrdf-gate admit`);
  - `policy_decide` (`leanrdf-policy decide`).
  
  Each tool has a JSON Schema built from the same parameter list as its flag mapping, and a description that names what each verdict proves and that `unknown` never means `refuted`.
- Results: the command line's JSON, unchanged, as text and as `structuredContent`; `isError` only for exit code 3 (`input-error`). The server adds no verdict or theorem.
- `--json` for `leanrdf-shacl validate` and `leanrdf-sparql query`, the two command lines without a JSON verdict. Their logic already lives in library functions (`runCommand`); without `--json` their output is unchanged.
- `examples/mcp/`: a recorded session replayed by `scripts/examples.sh mcp`, and a client configuration.
- CI job `mcp`; the package in `scripts/check_release.py` and `scripts/toolchain.sh`; docs page `site/content/docs/mcp.md`.
- Not served: `classify` (needs lean-elpi) and `explain` (no command line yet), recorded as a simplification.

## Capabilities

### New Capabilities

- `mcp-server`: the package, JSON-RPC over stdio, initialization, the tools, the argument mapping, the tool results and the session example.

### Modified Capabilities

- `shacl-core`: a JSON verdict for `leanrdf-shacl validate`.
- `sparql-syntax`: a JSON verdict for `leanrdf-sparql query`.
- `release`: `leanrdf-mcp` joins the packages that carry the release version.

## Impact

**Roadmap:** F3, the MCP half (`docs/ROADMAP.md` §5); the `--json` half shipped with F1. Built after F4, F5, F6, F7 and F9, so the tools carry every verdict from day one.

**Code:**
- new package: `mcp/` (`lakefile.lean`, `LeanRDFMcp/{Tools,Server}.lean`, `McpMain.lean`, `McpTestsMain.lean`);
- `shacl/LeanRDFShacl/Run.lean`, `shacl/ShaclMain.lean`: `--json`;
- `sparql/LeanRDFSparql/{Results,Run}.lean`, `sparql/SparqlMain.lean`: `--json`;
- `examples/mcp/`, `scripts/examples.sh`, `.github/workflows/ci.yaml`, `scripts/check_release.py`, `scripts/toolchain.sh`;
- docs: `site/content/docs/mcp.md`, `packages.md`, `cli.md`, `CHANGELOG.md`, `docs/ROADMAP.md`.

**tg.md sections touched:**
- binding decisions: [[decisions#One verdict vocabulary for every tool]], [[decisions#Layers as packages in one repository]], [[decisions#Elpi finds, Lean checks]], [[decisions#Demo never claims non-entailment]];
- new decisions: *An MCP server package without Elpi*, *The MCP server passes verdicts through*, *Only input errors are tool errors*, *JSON verdicts for SHACL and SPARQL*, *Line-delimited JSON-RPC without a library*;
- a new constraint: *Model Context Protocol 2025-06-18*;
- a new simplification: *No classify or explain tools*.

**Trusted base:** unchanged. The server maps argument names to flags and copies output; no theorem is added, so `trust/theorems.json` and `trust/manifest.lock.json` need nothing.
