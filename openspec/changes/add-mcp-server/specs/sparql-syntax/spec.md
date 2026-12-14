## ADDED Requirements

### Requirement: SPARQL JSON verdict
`leanrdf-sparql query … --json` SHALL print one JSON object in the verdict vocabulary of `leanrdf-check`: `proven` (0) with the theorem `executeRows_answer`, the answer's `form`, and the answer (SPARQL Query Results JSON in `results`, or N-Triples in `graph`); a load, parse or query error SHALL be the `input-error` verdict (3) on standard output. Without `--json` the output SHALL be unchanged.

#### Scenario: JSON verdict of a SELECT
- **WHEN** `leanrdf-sparql query --location pets.ttl --query 'SELECT ?s WHERE { ?s a <http://example.org/Cat> }' --json` runs
- **THEN** the output is a JSON object with `verdict` `proven`, `form` `solutions`, and `results` binding `s` to `http://example.org/tom`

#### Scenario: JSON input error
- **WHEN** a missing file is queried with `--json`
- **THEN** the output is a JSON object with `verdict` `input-error` and the exit code is 3
