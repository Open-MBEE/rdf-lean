# mcp-server Specification

## Purpose

`leanrdf-mcp`, a Model Context Protocol server over stdio that offers LeanRDF's checkers and decision tools to agents as MCP tools, returning each command line's JSON verdict unchanged, so it adds no claim to the trusted base.

## Requirements

### Requirement: MCP server package
The repository SHALL have a Lake package `mcp/` named `leanrdf-mcp`, at the release version, licensed `MIT OR Apache-2.0`, on the toolchain of the other packages, that requires by path `leanrdf`, `leanrdf-sparql`, `leanrdf-shacl`, `leanrdf-check`, `leanrdf-decide`, `leanrdf-gate` and `leanrdf-policy`, and not lean-elpi. Its executable `leanrdf-mcp` SHALL serve the Model Context Protocol on standard input and output.

#### Scenario: The package has no Elpi
- **WHEN** `mcp/lake-manifest.json` is inspected
- **THEN** it does not name `lean-elpi`, and `lake build` in `mcp/` builds the executable `leanrdf-mcp`

### Requirement: JSON-RPC over stdio
The server SHALL read JSON-RPC 2.0 messages, one per line, and write each answer as one line of JSON on standard output, and nothing else there; logs SHALL go to standard error. A request (a message with an `id`) SHALL get exactly one answer with the same `id`; a notification SHALL get none. A line that is not JSON SHALL be answered with error -32700 and `id` null, a message that is not a request object (a batch included) with -32600, and an unknown method with -32601.

#### Scenario: A notification gets no answer
- **WHEN** the line `{"jsonrpc":"2.0","method":"notifications/initialized"}` is read
- **THEN** nothing is written

#### Scenario: A malformed line is a parse error
- **WHEN** a line that is not JSON is read
- **THEN** the answer is an error with code -32700 and `id` null

#### Scenario: An unknown method is not found
- **WHEN** a request with the method `resources/list` is read
- **THEN** the answer is an error with code -32601 and the request's `id`

#### Scenario: A session writes one line per request
- **WHEN** a session of requests, notifications, a blank line and a malformed line is served
- **THEN** each output line is a JSON-RPC 2.0 message, and there is one per request and one for the malformed line

### Requirement: Initialization
`initialize` SHALL answer with the client's `protocolVersion` when the server speaks it (`2025-06-18`, `2025-03-26` or `2024-11-05`) and `2025-06-18` otherwise, the capabilities `{"tools": {}}`, and `serverInfo` with the name `leanrdf-mcp` and the version `LeanRDF.release`. `ping` SHALL answer with an empty result.

#### Scenario: A supported version is echoed
- **WHEN** `initialize` is called with `protocolVersion` `2025-03-26`
- **THEN** the result has `protocolVersion` `2025-03-26`, `capabilities.tools` `{}`, and `serverInfo` `{name: "leanrdf-mcp", version: "0.9.0"}`

#### Scenario: An unknown version gets the server's
- **WHEN** `initialize` is called with `protocolVersion` `1999-01-01`
- **THEN** the result has `protocolVersion` `2025-06-18`

#### Scenario: Ping
- **WHEN** `ping` is called
- **THEN** the result is `{}`

### Requirement: Tools
`tools/list` SHALL list the tools `check`, `check_countermodel`, `impact`, `entail`, `validate`, `query`, `gate`, `policy_decide` and `explain`, each with a JSON Schema `inputSchema` and a description that names what a verdict proves and that `unknown` never means `refuted`. Each tool SHALL call one command line of LeanRDF.

#### Scenario: Each tool calls one command line
- **WHEN** each tool is called
- **THEN** `check`, `check_countermodel` and `impact` run `leanrdf-check`, `entail` runs `leanrdf-decide`, `validate` runs `leanrdf-shacl validate`, `query` runs `leanrdf-sparql query`, `gate` runs `leanrdf-gate admit`, `policy_decide` runs `leanrdf-policy decide` and `explain` runs `leanrdf-check --explain`

#### Scenario: Eight tools with schemas
- **WHEN** `tools/list` is called
- **THEN** the eight tools of the first release are listed first, in that order, each with an `inputSchema` of type `object` with `additionalProperties` false, and each description contains "`unknown` never means `refuted`"

#### Scenario: Nine tools with schemas
- **WHEN** `tools/list` is called
- **THEN** the nine tools are listed, in that order, each with an `inputSchema` of type `object` with `additionalProperties` false, and each description contains "`unknown` never means `refuted`"

### Requirement: Argument mapping
A `tools/call` SHALL map each argument to its flag (paths relative to the server's working directory, arrays to repeated flags or positional arguments, datatypes joined by commas, `axioms` to `--axioms`, the `regime` of `query` to `--regime`, a Boolean to its flag alone or nothing), add `--json`, and call the command line's `run` in-process. An unknown tool, a missing required argument, an argument the tool does not have and a value of the wrong type SHALL be error -32602, and nothing SHALL run.

#### Scenario: Arguments become flags
- **WHEN** `gate` is called with `clash` `["a.json", "b.json"]` and `tx` 9
- **THEN** the command line has `--clash a.json --clash b.json`, `--tx 9`, and ends with `--json`

#### Scenario: Bad arguments are invalid params
- **WHEN** `tools/call` names an unknown tool, omits a required argument, passes an argument the tool does not have, or passes a string where a number is expected
- **THEN** each answer is an error with code -32602

#### Scenario: Axioms become a flag
- **WHEN** `entail` is called with `axioms` `"r.n3"`
- **THEN** the command line has `--axioms r.n3` before `--json`

#### Scenario: A query regime becomes a flag
- **WHEN** `query` is called with `regime` `"rdf"` and `axioms` `"r.n3"`
- **THEN** the command line has `--regime rdf --axioms r.n3` before `--json`

#### Scenario: Minimize becomes a flag
- **WHEN** `check` is called with `minimize` true and `out` `"m.json"`, with `minimize` false, or with `minimize` `"yes"`
- **THEN** the first command line has `--minimize --out m.json` before `--json`, the second has no `--minimize`, and the third is error -32602

### Requirement: Tool results
The result of a `tools/call` SHALL be the command line's JSON output unchanged: as the text of one `text` content item, and as `structuredContent`. `isError` SHALL be true exactly when the exit code is 3 (`input-error`). Every other verdict (`proven`, `unknown`, `rejected`, `inconsistent`, `refuted`, and the policy decisions permit, deny and not decided) SHALL be a normal result. The server SHALL add no verdict, theorem or claim of its own.

#### Scenario: The result is the command line's JSON
- **WHEN** each tool is called on the files of `examples/`
- **THEN** its `structuredContent` equals the JSON that the command line's `run` returns for the same arguments with `--json`, and the text content is that output

#### Scenario: An input error is a tool error
- **WHEN** `check` is called with a data file that does not exist
- **THEN** the result has `isError` true and `structuredContent.verdict` `input-error`

#### Scenario: Refuted and rejected are not tool errors
- **WHEN** `check_countermodel` refutes a query, or `validate` finds a violation
- **THEN** the result has `isError` false and the verdict `refuted` or `rejected`

### Requirement: MCP session example
`examples/mcp/` SHALL hold a recorded session (the input lines and the expected output) that `scripts/examples.sh mcp` replays through the built `leanrdf-mcp`, and a README with a client configuration.

#### Scenario: The recorded session is checked in CI
- **WHEN** `scripts/examples.sh mcp` runs
- **THEN** the server's output for the recorded input matches the recorded output

### Requirement: Explain tool
The tool `explain` SHALL run `leanrdf-check --explain` with the arguments `data` (required), `query`, `cert`, `countermodel`, `regime`, `datatypes` and `axioms`, and return its JSON unchanged: the verdict with the field `explanation`, read off the accepted and minimized certificate (or the countermodel's false query triples), or `null` for a rejected certificate. `isError` SHALL be true only for exit 3, as for every tool.

#### Scenario: The explanation is the command line's
- **WHEN** `explain` is called on the subclass chain, on the NDA certificate with `axioms`, and on Dave's countermodel with `axioms`
- **THEN** each `structuredContent` equals the JSON of `leanrdf-check --explain … --json`, with 9 steps for the chain, both NDA rules as assumptions, and one triple false in the model

#### Scenario: A rejected certificate is not a tool error
- **WHEN** `explain` is called with a tampered certificate
- **THEN** the result has `isError` false, the verdict `rejected` and `explanation` null
