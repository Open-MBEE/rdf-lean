# sparql-syntax Specification

## Purpose
TBD - created by archiving change add-sparql-syntax. Update Purpose after archive.

## Requirements

### Requirement: SPARQL parsing
`Sparql.parse src base` SHALL accept exactly the queries of the `QueryUnit` production of SPARQL 1.1 §19 that satisfy the §19.8 restrictions, producing a syntax tree, and SHALL reject every other input with a `ParseError` carrying the line and column.

#### Scenario: A full SELECT query
- **WHEN** a query with `PREFIX`, `SELECT DISTINCT`, `FROM NAMED`, `OPTIONAL`, `FILTER`, `GROUP BY`, `HAVING`, `ORDER BY DESC` and `LIMIT` is parsed
- **THEN** the syntax tree has each clause in place

#### Scenario: Scope restrictions
- **WHEN** `SELECT ?x WHERE { ?s ?p ?o } GROUP BY ?s` is parsed
- **THEN** the result is a `ParseError`, because `?x` is neither grouped nor aggregated

#### Scenario: Keywords by the longest match
- **WHEN** `SELECT ?y FROM<h:/>FROMNAMED<tp:>{ ... }` is parsed
- **THEN** it is accepted with a `FROM` and a `FROM NAMED` clause, because terminals are read by the longest match (§19.8, note 3) and white space only separates terminals that would otherwise be read as one (§19.3); a prefixed name such as `from:p` is still a prefixed name, and a run that is no keyword such as `ORDERBY ?s LIMITS` is still rejected

### Requirement: Translation to the algebra
`Sparql.translate` SHALL translate a syntax tree to the algebra by §18.2, including Group, Aggregation, AggregateJoin and the aggregates `COUNT`, `SUM`, `MIN`, `MAX`, `AVG`, `SAMPLE` and `GROUP_CONCAT`, property paths by §18.4, and subqueries, and the evaluator SHALL evaluate the result.

#### Scenario: Filters scope over the group
- **WHEN** `{ ?s :p ?o . FILTER(?o > 1) OPTIONAL { ?s :q ?r } }` is translated
- **THEN** the algebra is `Filter(?o > 1, LeftJoin(BGP(?s :p ?o), BGP(?s :q ?r), true))`

#### Scenario: Property paths
- **WHEN** `?x :knows+ ?y` is evaluated on a three-person chain
- **THEN** the result holds the three reachable pairs and no others

#### Scenario: Aggregates
- **WHEN** `SELECT ?s (COUNT(?o) AS ?n) WHERE { ?s :p ?o } GROUP BY ?s` is evaluated
- **THEN** each subject appears once with the number of its objects

### Requirement: Result formats
Query results SHALL be written as SPARQL Query Results JSON, XML, CSV and TSV, and CONSTRUCT and DESCRIBE results as N-Triples. JSON, XML and TSV results SHALL also be read, for the tests. A triple term SHALL be written and read in the RDF 1.2 forms of each format (JSON `{"type": "triple", "value": {"subject", "predicate", "object"}}`, XML `<triple>` with `<subject>`, `<predicate>`, `<object>`, TSV and CSV `<<( s p o )>>`), and a directional literal with its base direction; CONSTRUCT results with triple terms SHALL be written as RDF 1.2 N-Triples.

#### Scenario: Round trip through each readable format
- **WHEN** a result with an IRI, a blank node, a language-tagged literal and an unbound variable is written as JSON, XML and TSV and read back
- **THEN** the same solutions are read

#### Scenario: Triple terms round-trip through each readable format
- **WHEN** a result binding a nested triple term and a directional literal is written as JSON, XML and TSV and read back
- **THEN** the same solutions are read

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
`scripts/sparql-diff.sh OXILITE` SHALL run every evaluation query of the suite on oxilite and on LeanRDF, with `FROM` and `FROM NAMED` graphs loaded into the oxilite store as named graphs, compare the results as multisets up to blank-node renaming, and write `sparql/diff-report.md` classifying every difference as a LeanRDF bug, an oxilite difference or a specification ambiguity. It SHALL list no unfixed LeanRDF bug.

#### Scenario: Report committed
- **WHEN** the change is archived
- **THEN** `sparql/diff-report.md` exists, gives the oxilite version and the counts, and lists no LeanRDF bug

#### Scenario: Nothing is left uncompared
- **WHEN** the report is regenerated
- **THEN** no test has the outcome "not compared", and the four `FROM` tests and the ten RDF/XML subqueries each have an outcome

#### Scenario: RDF/XML data is read
- **WHEN** a test's data is RDF/XML
- **THEN** LeanRDF reads it with `RdfXml.parse`, as `add-rdf-xml` requires, and the test is compared

#### Scenario: Ordered results are compared as sequences
- **WHEN** a compared query has ORDER BY
- **THEN** the two results are compared as sequences, not multisets

#### Scenario: RDF/XML tests are compared
- **WHEN** the report is regenerated
- **THEN** `subquery/subquery01` to `subquery/subquery10` each have an outcome other than "not compared"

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
