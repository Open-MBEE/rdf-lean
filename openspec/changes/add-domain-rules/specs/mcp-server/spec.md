## MODIFIED Requirements

### Requirement: Argument mapping
A `tools/call` SHALL map each argument to the flag of the tool's command line (paths relative to the server's working directory, arrays of certificates or prefixes to repeated flags or positional arguments, datatypes joined by commas, `axioms` to `--axioms`), add `--json`, and call the command line's `run` in-process. An unknown tool, a missing required argument, an argument the tool does not have and a value of the wrong type SHALL be answered with error -32602, without running anything.

#### Scenario: Arguments become flags
- **WHEN** `gate` is called with `clash` `["a.json", "b.json"]` and `tx` 9
- **THEN** the command line has `--clash a.json --clash b.json`, `--tx 9`, and ends with `--json`

#### Scenario: Bad arguments are invalid params
- **WHEN** `tools/call` names an unknown tool, omits a required argument, passes an argument the tool does not have, or passes a string where a number is expected
- **THEN** each answer is an error with code -32602

#### Scenario: Axioms become a flag
- **WHEN** `entail` is called with `axioms` `"r.n3"`
- **THEN** the command line has `--axioms r.n3` before `--json`
