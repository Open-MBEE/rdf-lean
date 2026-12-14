## Context

- Every command line of LeanRDF that an agent needs has a library function `run : List String → IO (UInt32 × String)` that returns the exit code and the output: `LeanRDF.Check.Cli.run` (with `impact` as a subcommand, `runImpact`), `LeanRDF.Decide.Cli.run`, `LeanRDF.Gate.Cli.run`, `LeanRDF.Policy.Cli.run`, and `LeanRDF.Shacl.runCommand` and `LeanRDF.Sparql.runCommand`. The `main` of each executable only prints.
- `leanrdf-check`, `leanrdf-decide`, `leanrdf-gate` and `leanrdf-policy` print a JSON verdict with `--json`, in the vocabulary of [[decisions#One verdict vocabulary for every tool]]. `leanrdf-shacl` prints a Turtle report and `leanrdf-sparql` the SPARQL result formats, without a verdict.
- MCP (revision 2025-06-18) over stdio is newline-delimited JSON-RPC 2.0 ([[constraints#Model Context Protocol 2025-06-18]]). Lean core has `Lean.Json`; there is no Lean MCP library.

## Goals / Non-Goals

**Goals:**
- An agent host can discover and call LeanRDF's checkers with no glue code.
- A tool result is exactly the command line's verdict: no claim is added, merged or lost.
- `unknown`, `rejected` and `refuted` reach the agent as answers, not as tool failures.

**Non-Goals:**
- Resources, prompts, sampling, cancellation and progress notifications.
- The HTTP transport.
- Tools that search with lean-elpi (`classify`), or that do not exist yet (`explain`).

## Decisions

### A package `mcp/` without Elpi

`leanrdf-mcp` requires the packages whose command lines it serves, by path, and not lean-elpi. See [[decisions#An MCP server package without Elpi]].

### Verdicts pass through

`tools/call` maps the arguments to flags, appends `--json`, calls `run` in-process and returns its output as the text content and, parsed, as `structuredContent`. The server adds no verdict, theorem or claim. Its trusted part is the mapping from argument names to flags, and a mistake there can only make a tool read the wrong file or fail, which the verdict's digests show. Spawning the executables was rejected: it needs their paths and gives nothing more. See [[decisions#The MCP server passes verdicts through]].

### Only input errors are tool errors

`isError` is true exactly for exit code 3. An unknown tool and a missing, unknown or ill-typed argument are JSON-RPC errors -32602, raised before anything runs. See [[decisions#Only input errors are tool errors]].

### JSON verdicts for SHACL and SPARQL

`leanrdf-shacl validate --json` reports `proven` (exit 0, `validateSchema_conforms`) or `rejected` (exit 1, the existing code, with `reason`, `results` by `validateSchema_sound` and `undetermined` by `validateSchema_undetermined`). `leanrdf-sparql query --json` reports `proven` with `executeRows_answer`, `form`, and `results` (SPARQL Query Results JSON) or `graph` (N-Triples). Both report `input-error` with exit 3. Their logic already lived in `runCommand`, so nothing is moved; without `--json` they are unchanged. See [[decisions#JSON verdicts for SHACL and SPARQL]].

### The protocol

One message per line, read with `IO.FS.Stream.getLine` and parsed with `Lean.Json.parse`; each answer is written with `Json.compress` (which escapes newlines) and flushed.

| Input | Answer |
|---|---|
| a line that is not JSON | -32700, `id` null |
| an array (a batch), a non-object, a message without `method` and without `result`/`error`, `jsonrpc` other than `"2.0"` | -32600 |
| a message with `result` or `error` (a response) | none |
| a notification (no `id`), any method | none |
| `initialize` | the client's protocol version if supported (`2025-06-18`, `2025-03-26`, `2024-11-05`), else `2025-06-18`; `capabilities: {tools: {}}`; `serverInfo: {name: "leanrdf-mcp", title, version: LeanRDF.release}`; `instructions` |
| `ping` | `{}` |
| `tools/list` | the eight tools |
| `tools/call` | the result, or -32602 |
| any other method | -32601 |

The server does not require `initialize` before other requests. See [[decisions#Line-delimited JSON-RPC without a library]].

### Tools and their flags

A tool is a list of parameters, each with a key, a flag and a kind (path, text, enum, natural, integer, repeated array, comma-joined array). `Tool.inputSchema` and `Tool.args` are both computed from that list, so they cannot disagree. Keys use snake case.

| Tool | Command line | Arguments → flags |
|---|---|---|
| `check` | `leanrdf-check` | `data` `--data`, `statements` `--statements`, `view` `--view`, `valid_at` `--valid-at`, `query` `--query`, `cert` `--cert` (required), `regime` `--rules`, `datatypes` `--datatypes a,b` |
| `check_countermodel` | `leanrdf-check` | `data`, `query`, `countermodel` `--countermodel` (required), `regime`, `datatypes` |
| `impact` | `leanrdf-check impact` | `statements`, `from` `--from`, `to` `--to` (required), `regime`, `certificates` (positional) |
| `entail` | `leanrdf-decide` | `data`, `query` (required), `regime`, `evidence` `--evidence`, `max_triples`, `max_assignments` |
| `validate` | `leanrdf-shacl validate` | `data`, `shapes` (required) |
| `query` | `leanrdf-sparql query` | `location` `--location`, `query` `--query` (the text) |
| `gate` | `leanrdf-gate admit` | `store`, `add`, `shapes`, `tx`, `first_eid` (required), `remove`, `manifest`, `policy`, `clash` (`--clash` each), `clash_rules`, `model` |
| `policy_decide` | `leanrdf-policy decide` | `policies`, `data`, `agent`, `action`, `target`, `purpose` (required), `permit`, `absence`, `deny`, `clash`, `prefixes` (`--prefix` each) |

Flags that only write files for people (`--emit-envelope`, `--emit-lean`, the gate's `--out`) are not mapped: the gate returns its records in the result. `entail`'s `evidence` is mapped because its file is the input of `check`.

## Risks / Trade-offs

- [A command line prints something that is not a JSON object] → `isError` true with the raw text, no `structuredContent`. The tests check every tool's output is an object.
- [Paths relative to the server's working directory surprise a client] → the README, the docs page and the instructions of `initialize` say so.
- [A long check blocks the server] → requests are answered in order; a client that needs concurrency starts more servers.
- [`classify` and `explain` are missing] → recorded in [[simplifications#No classify or explain tools]].
