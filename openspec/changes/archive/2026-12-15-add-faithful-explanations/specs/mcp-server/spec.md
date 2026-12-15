## MODIFIED Requirements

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

## ADDED Requirements

### Requirement: Explain tool
The tool `explain` SHALL run `leanrdf-check --explain` with the arguments `data` (required), `query`, `cert`, `countermodel`, `regime`, `datatypes` and `axioms`, and return its JSON unchanged: the verdict with the field `explanation`, read off the accepted and minimized certificate (or the countermodel's false query triples), or `null` for a rejected certificate. `isError` SHALL be true only for exit 3, as for every tool.

#### Scenario: The explanation is the command line's
- **WHEN** `explain` is called on the subclass chain, on the NDA certificate with `axioms`, and on Dave's countermodel with `axioms`
- **THEN** each `structuredContent` equals the JSON of `leanrdf-check --explain … --json`, with 9 steps for the chain, both NDA rules as assumptions, and one triple false in the model

#### Scenario: A rejected certificate is not a tool error
- **WHEN** `explain` is called with a tampered certificate
- **THEN** the result has `isError` false, the verdict `rejected` and `explanation` null
