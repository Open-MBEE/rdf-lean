## 1. Command lines with JSON verdicts

- [x] 1.1 Check `sparql/SparqlMain.lean` and `shacl/ShaclMain.lean`: their logic already lives in `runCommand`, so nothing moves
- [x] 1.2 `leanrdf-shacl validate --json`: `Result.toJsonObj`, `SchemaReport.toVerdict`, `input-error`; annotate `[[openspec:shacl-core#SHACL JSON verdict]]`; tests in `ShaclTests/Scenarios.lean`
- [x] 1.3 `leanrdf-sparql query --json`: `Answer.toJsonValue`, `Answer.toVerdict`, `input-error` on standard output; annotate `[[openspec:sparql-syntax#SPARQL JSON verdict]]`; tests in `SparqlTests/Syntax.lean`

## 2. Package and server

- [x] 2.1 `mcp/lakefile.lean` (`leanrdf-mcp` 0.9.0; requires `leanrdf`, `leanrdf-sparql`, `leanrdf-shacl`, `leanrdf-check`, `leanrdf-decide`, `leanrdf-gate`, `leanrdf-policy` by path; lib `LeanRDFMcp`, `lean_exe leanrdf-mcp`, test driver `mcpTests`), `lean-toolchain`, `lake-manifest.json` without lean-elpi; annotate `[[openspec:mcp-server#MCP server package]]`
- [x] 2.2 `LeanRDFMcp/Tools.lean`: parameters, `Tool.inputSchema`, `Tool.args`, the eight tools with their descriptions; annotate `[[openspec:mcp-server#Tools]]` and `[[openspec:mcp-server#Argument mapping]]`
- [x] 2.3 `LeanRDFMcp/Server.lean`: `handle`, `handleLine`, `serve`, `initializeResult`, `toolResult`, `callTool`; annotate `[[openspec:mcp-server#JSON-RPC over stdio]]`, `[[openspec:mcp-server#Initialization]]` and `[[openspec:mcp-server#Tool results]]`
- [x] 2.4 `McpMain.lean`: serve standard input and output, one log line on standard error

## 3. Tests

- [x] 3.1 `McpTestsMain.lean`: initialize (echo and fallback), ping, notifications, a malformed line, a batch, an unknown method, tools/list, the argument mapping, invalid params, and a whole session through `serve`
- [x] 3.2 Every tool on files under `examples/`, its `structuredContent` and text compared with the command line's `run` for the same arguments; refuted and rejected are not tool errors, input errors are; `entail` evidence accepted by `check`
- [x] 3.3 Each test with `-- @tg: verifies:: [[openspec:mcp-server#<Requirement>#<Scenario>]]`; `check_release.py` verifies the package has no Elpi

## 4. Example, CI and docs

- [x] 4.1 `examples/mcp/` (`session.jsonl`, `session.sh`, `expected/session.txt`, `README.md` with a client configuration), `scripts/examples.sh mcp`; annotate `[[openspec:mcp-server#MCP session example]]`
- [x] 4.2 CI job `mcp` (no lean-elpi, build, test, examples); `mcp` in `scripts/toolchain.sh` (the Lean 4.36 job) and `scripts/check_release.py`
- [x] 4.3 `site/content/docs/mcp.md`; `packages.md` (thirteen packages, the table, the executables); `cli.md` (`--json` for SHACL and SPARQL, `leanrdf-mcp`); `examples/README.md`; `CHANGELOG.md` (Unreleased); `docs/ROADMAP.md`

## 5. tg.md

- [x] 5.1 Decisions *An MCP server package without Elpi*, *The MCP server passes verdicts through*, *Only input errors are tool errors*, *JSON verdicts for SHACL and SPARQL*, *Line-delimited JSON-RPC without a library*; `mcp-server` in the `openspec:` frontmatter of `decisions.md`
- [x] 5.2 Constraint *Model Context Protocol 2025-06-18*; simplification *No classify or explain tools*
- [x] 5.3 `add-mcp-server` in `tg.md/changes.md`
- [x] 5.4 `tg check`, `tg ontology check`, `tg trace mcp-server --gaps`, `openspec validate add-mcp-server --strict`
