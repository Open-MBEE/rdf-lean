---
title: MCP server
order: 12
summary: leanrdf-mcp serves LeanRDF's checkers to agents as Model Context Protocol tools over stdio: the tools and their arguments, the results, the protocol, and what the server adds to the trusted base (nothing).
---
# MCP server

`leanrdf-mcp` (package `mcp/`) lets an agent call LeanRDF's checkers as Model Context Protocol tools. It requires `leanrdf`, `leanrdf-sparql`, `leanrdf-shacl`, `leanrdf-check`, `leanrdf-decide`, `leanrdf-gate` and `leanrdf-policy`, and not lean-elpi. Each tool calls a command line's `run` in-process with `--json`, and its result is that command line's JSON, unchanged. The server adds no verdict, theorem or claim of its own.

## Running it

```
cd mcp && lake build
lake exe leanrdf-mcp          # or .lake/build/bin/leanrdf-mcp
```

The server speaks MCP over stdio: JSON-RPC 2.0, one message per line. Standard output carries protocol messages only; one line goes to standard error when it starts. File arguments are paths relative to the server's working directory. A client configuration:

```json
{
  "mcpServers": {
    "leanrdf": {
      "command": "/path/to/rdf-lean/mcp/.lake/build/bin/leanrdf-mcp",
      "cwd": "/path/to/your/data"
    }
  }
}
```

or `"command": "lake", "args": ["exe", "leanrdf-mcp"], "cwd": "/path/to/rdf-lean/mcp"`.

## The tools

| Tool | Command line | Arguments (flag) |
|---|---|---|
| `check` | `leanrdf-check` | `data` (`--data`), `statements` (`--statements`), `view` (`--view`), `valid_at` (`--valid-at`), `query` (`--query`), `cert` (`--cert`, required), `regime` (`--rules`: simple, rdf, rdfs, owl, el), `datatypes` (`--datatypes`, an array joined by commas), `axioms` (`--axioms`: domain rules), `minimize` (a Boolean: `--minimize` when true), `out` (`--out`: write the minimized certificate) |
| `check_countermodel` | `leanrdf-check --countermodel` | `data`, `query`, `countermodel` (required), `regime` (simple, rdf, rdfs), `datatypes`, `axioms` |
| `impact` | `leanrdf-check impact` | `statements`, `from`, `to` (required), `regime`, `certificates` (an array, positional) |
| `entail` | `leanrdf-decide` | `data`, `query` (required), `regime` (simple, rdf, rdfs), `evidence` (`--evidence`: write the certificate or countermodel), `max_triples`, `max_assignments`, `axioms` |
| `validate` | `leanrdf-shacl validate` | `data`, `shapes` (required) |
| `query` | `leanrdf-sparql query` | `location` (a file), `query` (the text), `regime` (`--regime`: simple, rdf, rdfs; none by default), `axioms` (`--axioms`: domain rules added to the closure) |
| `gate` | `leanrdf-gate admit` | `store`, `add`, `shapes`, `tx`, `first_eid` (required), `remove`, `manifest`, `policy` (default, require-model), `clash` (an array, `--clash` each), `clash_rules` (rdfs, owl, el), `model` |
| `policy_decide` | `leanrdf-policy decide` | `policies`, `data`, `agent`, `action`, `target`, `purpose` (required), `permit`, `absence`, `deny`, `clash`, `prefixes` (an array of `p=IRI`, `--prefix` each), `axioms` |
| `explain` | `leanrdf-check --explain` | `data` (required), `query`, `cert`, `countermodel`, `regime` (simple, rdf, rdfs, owl, el), `datatypes`, `axioms`; the result's `explanation` is read off the accepted, minimized certificate (see [Explanations](/docs/explanations/)), or `null` when it is rejected |

Each tool has a JSON Schema `inputSchema` built from the same parameter list as the mapping, so the schema and the flags cannot drift apart, and its description names what each verdict proves and by which theorem. The flags that only write files for humans (`--emit-envelope`, `--emit-lean`, the gate's `--out`) are not tools' arguments: the gate returns its records in the result. `entail`'s `evidence` is the exception, because its file is the input of `check`.

## Results

A `tools/call` result has the command line's output as one text content item and, parsed, as `structuredContent`:

```json
{"content": [{"type": "text", "text": "{\"verdict\":\"refuted\",\"exit\":5,\"theorem\":\"checkCountermodel_sound_rdfs\",…}"}],
 "structuredContent": {"verdict": "refuted", "exit": 5, "theorem": "checkCountermodel_sound_rdfs", …},
 "isError": false}
```

`isError` is true only for exit code 3, `input-error`: a missing file, a parse error, ill-formed shapes. Every other verdict is a normal result: `proven`, `rejected`, `inconsistent`, `refuted`, `unknown`, and the policy decisions permit, deny and not decided. A refutation is an answer, not a failure of the tool, and `unknown` never means `refuted`.

`validate` and `query` use the `--json` output of `leanrdf-shacl` and `leanrdf-sparql`, added with the server: `proven` when the data conforms (`validateSchema_conforms`) or when the query ran (`executeRows_answer`, or `regimeRows_answer` under a `regime`, with `complete` saying whether a missing row is a real absence; see [SPARQL under entailment regimes](/docs/sparql-entailment/)), `rejected` with the results and the undetermined focus nodes when it does not conform. See [Command-line tools](/docs/cli/).

## The protocol

| Method | Answer |
|---|---|
| `initialize` | the client's `protocolVersion` when it is `2025-06-18`, `2025-03-26` or `2024-11-05`, otherwise `2025-06-18`; `capabilities` `{"tools": {}}`; `serverInfo` `{"name": "leanrdf-mcp", "version": "0.13.0"}` (the release) |
| `notifications/initialized` | none (no notification gets an answer) |
| `ping` | `{}` |
| `tools/list` | the nine tools |
| `tools/call` | the tool's result |

Errors: a line that is not JSON is -32700 (with `id` null), a message that is not a request object (a batch included) -32600, an unknown method -32601, and an unknown tool or a missing, unknown or ill-typed argument -32602, before anything runs.

## What the server is trusted for

Nothing that a verdict rests on. A verdict and its theorem come from the command line, which comes from the verified checkers; the server only maps argument names to flags and copies the output. The worst a bug in the mapping can do is check the wrong files or fail to run, which the result shows: its digests name the graphs that were read. `trust/theorems.json` is unchanged, because the package proves nothing new.

Not served: `classify`, which the roadmap names. Classification needs lean-elpi's search (`leanrdf-classify`), which the server does not depend on; a closure in Lean exists but is too slow for a tool today. `explain` is served since F16.

See [`examples/mcp/`](https://github.com/Volland/rdf-lean/tree/main/examples/mcp): a recorded session, replayed in CI.
