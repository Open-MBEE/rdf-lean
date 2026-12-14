## MODIFIED Requirements

### Requirement: Decision command line
`leanrdf-decide --data D --query Q [--rules simple|rdf|rdfs] [--json] [--evidence OUT.json] [--max-triples N] [--max-assignments N] [--axioms R]` SHALL run `decideEntailment` and exit with the existing verdict codes: 0 proven, 1 unknown, 3 input error, 4 inconsistent, 5 refuted. The report SHALL name the theorem, say whether the input is in the fragment, and tell `resource limit` from `outside the fragment` for `unknown`. Evidence files SHALL be checkable by `leanrdf-check`.

#### Scenario: JSON for a refutation
- **WHEN** the pet ontology and `ex:tom rdf:type ex:Dog` are decided with `--json`
- **THEN** the output has `"verdict": "refuted"`, `"exit": 5`, `"theorem": "checkCountermodel_sound_rdfs"` and `"fragment": true`

#### Scenario: Evidence is checked independently
- **WHEN** `leanrdf-decide --evidence M.json` refutes a query and `leanrdf-check --countermodel M.json` runs on the same data and query
- **THEN** `leanrdf-check` exits 5

#### Scenario: A limit is not a verdict
- **WHEN** a query whose search needs more assignments than `--max-assignments` is decided
- **THEN** it exits 1 with the reason `resource limit`, and the report says whether the input is in the fragment

#### Scenario: Axioms change the theorem
- **WHEN** a query is proven with `--axioms rules.n3 --json`
- **THEN** the output names `checkQuery_sound_under` and lists the axioms, and the fragment is not claimed
