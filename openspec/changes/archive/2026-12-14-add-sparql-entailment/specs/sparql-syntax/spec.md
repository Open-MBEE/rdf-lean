## MODIFIED Requirements

### Requirement: SPARQL command line
`lake exe leanrdf-sparql query --location FILE --query Q [--results-format F]` SHALL load an N-Triples, N-Quads, Turtle, TriG or RDF/XML file chosen by extension, load each `FROM` and `FROM NAMED` graph from the dataset's named graphs or else from a `file:` IRI, run the query, and print the results, with oxilite's flag names; `--regime` and `--axioms` SHALL run it under a regime. It SHALL exit with 0 on success and 3 on a load, parse or query error.

#### Scenario: Same flags as oxilite
- **WHEN** `leanrdf-sparql query --location pets.ttl --query 'SELECT ?s WHERE { ?s a <http://example.org/Cat> }' --results-format tsv` runs
- **THEN** it prints the TSV header `?s` and the row `<http://example.org/tom>`, and exits with 0

#### Scenario: RDF/XML data
- **WHEN** `leanrdf-sparql query --location sq01.rdf --query 'ASK { ?s ?p ?o }'` runs
- **THEN** it prints `true` and exits with 0

#### Scenario: FROM a local file
- **WHEN** `leanrdf-sparql query --location pets.ttl --query 'SELECT ?s FROM <more.ttl> WHERE { ?s ?p ?o }'` runs with `more.ttl` beside `pets.ttl`
- **THEN** the subjects of `more.ttl` are printed, none of `pets.ttl`, and the exit code is 0

#### Scenario: FROM a store graph
- **WHEN** a TriG file with a named graph `ex:g1` is queried with `FROM ex:g1`
- **THEN** the default graph of the query is the graph `ex:g1`

#### Scenario: A remote FROM is an input error
- **WHEN** a query with `FROM <http://example.org/remote>` runs and no store graph has that name
- **THEN** it exits with 3 and names the IRI

#### Scenario: A regime query
- **WHEN** `leanrdf-sparql query --location campus.ttl --query 'SELECT ?x WHERE { ?x a ex:Person }' --regime rdfs` runs
- **THEN** it prints the people the data entails, Emmy, Kurt and Marie, and exits with 0

### Requirement: SPARQL JSON verdict
`leanrdf-sparql query … --json` SHALL print one JSON object in the verdict vocabulary of `leanrdf-check`: `proven` (0) with the theorem `executeRows_answer` (`regimeRows_answer` and the regime fields under a regime), the answer's `form`, and the answer (SPARQL Query Results JSON in `results`, or N-Triples in `graph`); a load, parse or query error SHALL be `input-error` (3) on standard output. Without `--json` the output SHALL be unchanged.

#### Scenario: JSON verdict of a SELECT
- **WHEN** `leanrdf-sparql query --location pets.ttl --query 'SELECT ?s WHERE { ?s a <http://example.org/Cat> }' --json` runs
- **THEN** the output is a JSON object with `verdict` `proven`, `form` `solutions`, and `results` binding `s` to `http://example.org/tom`

#### Scenario: JSON input error
- **WHEN** a missing file is queried with `--json`
- **THEN** the output is a JSON object with `verdict` `input-error` and the exit code is 3

#### Scenario: JSON verdict under a regime
- **WHEN** the same query runs with `--regime rdfs --json`
- **THEN** the object has `theorem` `regimeRows_answer`, `regime` `rdfs`, `closureTriples`, and `complete`
