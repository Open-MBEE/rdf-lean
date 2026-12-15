import Lake

open Lake DSL

/-- The MCP server: the command lines of LeanRDF as Model Context Protocol tools, over stdio
(JSON-RPC 2.0, one message per line). Each tool calls a command line's `run` in-process with
`--json` and returns its JSON unchanged: the server maps arguments and adds no claim, theorem
or verdict of its own. Requires no lean-elpi. -/
-- @tg: implements:: [[openspec:mcp-server#MCP server package]]
-- @tg: implements:: [[openspec:release#Release version]]
package «leanrdf-mcp» where
  testDriver := "mcpTests"
  version := v!"0.12.0"
  description := "A Model Context Protocol server for LeanRDF: certificate checks, entailment decisions, SHACL, SPARQL, the write gate and policy decisions as tools whose results are the checkers' JSON verdicts."
  keywords := #["rdf", "mcp", "agents", "certificates", "verification", "json-rpc"]
  homepage := "https://volland.github.io/rdf-lean/"
  license := "MIT OR Apache-2.0"
  licenseFiles := #["../LICENSE-MIT", "../LICENSE-APACHE"]
  leanOptions := #[⟨`autoImplicit, false⟩]

require leanrdf from ".."
require «leanrdf-sparql» from "../sparql"
require «leanrdf-shacl» from "../shacl"
require «leanrdf-check» from "../check"
require «leanrdf-decide» from "../decide"
require «leanrdf-gate» from "../gate"
require «leanrdf-policy» from "../policy"

@[default_target] lean_lib LeanRDFMcp

/-- `lake test`: scripted JSON-RPC sessions through the message loop, on the files of
`examples/`. -/
lean_exe mcpTests where
  root := `McpTestsMain

/-- `lake exe leanrdf-mcp`: the server, on standard input and output. -/
@[default_target] lean_exe «leanrdf-mcp» where
  root := `McpMain
