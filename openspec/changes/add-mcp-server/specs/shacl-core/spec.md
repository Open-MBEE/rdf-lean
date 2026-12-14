## ADDED Requirements

### Requirement: SHACL JSON verdict
`leanrdf-shacl validate … --json` SHALL print the report as one JSON object in the verdict vocabulary of `leanrdf-check`, with the same exit codes: `proven` (0) when the data conforms, `rejected` (1) otherwise, with its results, its undetermined focus nodes and the theorems they stand for; an input error SHALL be the `input-error` verdict (3). Without `--json` the output SHALL be unchanged.

#### Scenario: JSON verdict of a violation
- **WHEN** the sample data with one missing name is validated with `--json`
- **THEN** the output is a JSON object with `verdict` `rejected`, `exit` 1, `conforms` false, one result for `ex:bob`, and `validateSchema_sound` among its theorems, and the exit code is 1

#### Scenario: JSON input error
- **WHEN** a missing file is validated with `--json`
- **THEN** the output is a JSON object with `verdict` `input-error` and the exit code is 3
