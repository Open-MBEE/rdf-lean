## MODIFIED Requirements

### Requirement: SPARQL command line
`lake exe leanrdf-sparql query --location FILE --query Q [--results-format F]` SHALL load an N-Triples, N-Quads, Turtle, TriG or RDF/XML file chosen by extension, run the query, and print the results in the format, with oxilite's flag names. It SHALL exit with 0 on success and 3 on a load, parse or query error.

#### Scenario: Same flags as oxilite
- **WHEN** `leanrdf-sparql query --location pets.ttl --query 'SELECT ?s WHERE { ?s a <http://example.org/Cat> }' --results-format tsv` runs
- **THEN** it prints the TSV header `?s` and the row `<http://example.org/tom>`, and exits with 0

#### Scenario: RDF/XML data
- **WHEN** `leanrdf-sparql query --location sq01.rdf --query 'ASK { ?s ?p ?o }'` runs
- **THEN** it prints `true` and exits with 0

### Requirement: SPARQL W3C conformance
`lake test` in `sparql/` SHALL run the W3C `sparql11` query tests, reading RDF/XML data and results with `RdfXml.parse`. Every syntax test SHALL pass. Every evaluation test SHALL pass unless the skip list names it with a reason from `update`, `service`, `entailment` or `hash-function`, and a listed test that passes SHALL fail the run.

#### Scenario: Syntax tests
- **WHEN** the `syntax-query` manifest runs
- **THEN** every positive test parses and every negative test is rejected

#### Scenario: Evaluation tests
- **WHEN** the evaluation manifests run
- **THEN** every test not on the skip list passes, and the skip list has no passing test

#### Scenario: Subqueries over RDF/XML data pass
- **WHEN** `subquery/subquery01` to `subquery/subquery10` run
- **THEN** each passes, and the skip list is empty

### Requirement: Differential run against oxilite
`scripts/sparql-diff.sh OXILITE` SHALL run every evaluation query of the suite that both engines support on oxilite and on LeanRDF, reading RDF/XML data with `RdfXml.parse`, compare the results as multisets up to blank-node renaming (as sequences when the query has ORDER BY), and write `sparql/diff-report.md` with every difference classified as a LeanRDF bug, an oxilite difference or a specification ambiguity. The committed report SHALL list no unfixed LeanRDF bug.

#### Scenario: Report committed
- **WHEN** the change is archived
- **THEN** `sparql/diff-report.md` exists, gives the oxilite version and the counts, and lists no LeanRDF bug

#### Scenario: RDF/XML tests are compared
- **WHEN** the report is regenerated
- **THEN** `subquery/subquery01` to `subquery/subquery10` each have an outcome other than "not compared", and the only tests left "not compared" are the four with a `FROM` clause
