# certificates Specification

## Purpose
Proof DAG certificates for RDFS entailment: their JSON form with N-Triples terms, a verified checker whose acceptance yields Derives and RDFS entailment, an export to CertifyingDatalog for independent cross-checks, and certificates built from Elpi closures.

## Requirements

### Requirement: Certificate format
A certificate SHALL consist of a version, nodes (an id, a conclusion triple, a rule name, premise ids), goal ids and an instance mapping from blank nodes to terms. Its JSON form SHALL write every term in RDF 1.2 N-Triples term syntax, triple terms, directional literals and generalized triples included, and reading JSON SHALL return an error for malformed input.

Version 2 SHALL add an `envelope` object with these fields:
- `graph` and `query`: digests;
- `rules`: an object with `id` and `digest`;
- `regime`;
- `checker`: the package and version that wrote the certificate;
- `toolchain`;
- `theorem`.

Reading SHALL accept versions 1 and 2 and reject every other version. The checker SHALL NOT read the envelope: soundness never depends on it.

#### Scenario: JSON round-trips
- **WHEN** a certificate with a mapping and a certificate with a literal subject are rendered to JSON and parsed back
- **THEN** each parses to itself

#### Scenario: RDF 1.2 terms in certificates
- **WHEN** a certificate whose conclusion has a nested triple-term subject and a directional literal, and whose mapping sends a blank node to a triple term, is rendered to JSON and parsed back
- **THEN** it parses to itself and the checker gives the same verdict on both

#### Scenario: Version 2 round-trips
- **WHEN** a version-2 certificate with every envelope field is rendered and parsed back
- **THEN** it parses to itself, and a version-1 certificate still parses with no envelope

#### Scenario: The envelope does not change the checker's verdict
- **WHEN** the same nodes are checked with no envelope and with an envelope whose digests are wrong
- **THEN** `checkQuery` gives the same result on both

### Requirement: Checker
`check`, `checkCert` and `checkQuery` SHALL accept a certificate only when node `i` has id `i`, every `fact` node has no premises and a conclusion in the graph, every other node names a rule of the rule list whose body matches its premises (earlier nodes only, in body order), whose guards check under the match, and whose instantiated head equals its conclusion, and, for `checkQuery`, every query triple instantiated by the mapping is an accepted conclusion.

#### Scenario: A valid certificate is accepted
- **WHEN** a certificate of `ex:x rdf:type ex:C` by rdfs11 and rdfs9 is checked against its graph
- **THEN** `check` returns that triple

#### Scenario: Tampered certificates are rejected
- **WHEN** a node names an unknown rule, refers to a later premise, has a wrong conclusion, claims a fact not in the graph, lists premises in the wrong order, has a wrong id, or lacks a premise, or a query triple is not certified
- **THEN** the checker returns an error

### Requirement: Checker soundness
`check_sound` SHALL prove that `check rules g c = .ok t` implies `Derives rules g t`. `checkQuery_sound` SHALL prove that `checkQuery rdfsRules g q c = .ok ()` implies `g.RDFSEntails q`. `checkQuery_sound_rdf` and `checkQuery_sound_simple` SHALL prove the same for `rdfRules` with `g.RDFEntails q`, and for `simpleRules` with `g.SimpleEntails q`. All four SHALL use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

#### Scenario: An accepted certificate gives Derives
- **WHEN** the checker accepts the certificate of `ex:x rdf:type ex:C`
- **THEN** a Lean theorem `Derives rdfsRules g (ex:x rdf:type ex:C)` is obtained from it

#### Scenario: An accepted query certificate gives RDFS entailment
- **WHEN** the checker accepts a certificate for `_:who rdf:type ex:C` with `_:who ↦ ex:x`
- **THEN** a Lean theorem `g.RDFSEntails q` is obtained from it

#### Scenario: Checker theorems are axiom-clean
- **WHEN** the axioms of `check_sound` and `checkQuery_sound` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: A proposition certificate gives RDFS entailment
- **WHEN** the checker accepts a certificate for `_:n rdf:type rdfs:Proposition . ex:r rdf:reifies _:n .` with `_:n ↦ <<( ex:a ex:p ex:b )>>` over `ex:r rdf:reifies <<( ex:a ex:p ex:b )>> .`
- **THEN** a Lean theorem `g.RDFSEntails q` is obtained from it

#### Scenario: Regime certificates give their entailment
- **WHEN** `checkQuery simpleRules` accepts a certificate of fact nodes only, and `checkQuery rdfRules` accepts one using rdfD2
- **THEN** `g.SimpleEntails q` and `g.RDFEntails q` are obtained from them, and the regime theorems are axiom-clean

### Requirement: CertifyingDatalog export
`toDatalog` SHALL write a certificate, its rules and its graph as a CertifyingDatalog `GraphProblemInput`: `triple(s, p, o)` atoms over N-Triples constants, every rule, graph triples as rules with the body `graph()`, and one edge per node with its premises as predecessors (`graph()` for a fact). Guards and triple-term patterns SHALL become body atoms over one predicate per guard kind and over `tt/4`, backed by facts.

#### Scenario: Export has the GraphProblemInput shape
- **WHEN** a five-node certificate is exported under `rdfsRules`
- **THEN** the JSON has five edges, the last with two predecessors, and a program of every rule of `rdfsRules` and three facts over the symbol `triple`, each with the body `graph()`

#### Scenario: Proposition rules are exported
- **WHEN** a certificate that uses `Grdfs14-o` on `ex:r rdf:reifies <<( ex:a ex:p ex:b )>>` is exported
- **THEN** the program contains `Grdfs14-o` with a `tt` body atom, the fact `tt(c, <http://example.org/a>, <http://example.org/p>, <http://example.org/b>)` for the triple term `c`, and that fact among the predecessors of the node

#### Scenario: A guard is exported as a fact
- **WHEN** a certificate that uses a rule with a `stringLiteral` guard on `"x"^^xsd:string` is exported
- **THEN** the rule has a `stringLiteral` body atom, and the program has the fact `stringLiteral("x")`, over the N-Triples constant of `"x"^^xsd:string`

#### Scenario: No rule is left out
- **WHEN** `rdfsRules`, `owlRules` and `owlELRules` are exported
- **THEN** every rule of each list appears in the program

### Requirement: Certificates from Elpi
The bridge SHALL turn a closure and a query graph into a certificate: an instance mapping for the query's blank nodes, the closure entries the goals need and no others, numbered so that premises precede conclusions. A query with no derived instance SHALL give an error.

#### Scenario: Elpi certificates are accepted
- **WHEN** a five-triple N-Triples graph and the query `_:pet rdf:type ex:Animal` are saturated and certified
- **THEN** `checkQuery rdfsRules` accepts the certificate

#### Scenario: Certificates are pruned
- **WHEN** the certificate above is built
- **THEN** it has seven nodes (the unrelated `rdfs:label` fact is left out) and maps `_:pet` to `ex:rex`

#### Scenario: Non-derived queries have no certificate
- **WHEN** `ex:alice rdf:type ex:Dog` is queried against the same graph
- **THEN** certification returns an error

### Requirement: End-to-end
The pipeline from N-Triples text through Elpi saturation and certification to the checker SHALL yield a Lean proposition `g.RDFSEntails q`.

#### Scenario: Parse, derive, check, obtain entailment
- **WHEN** the five-triple graph and the `_:pet` query are parsed, saturated, certified and checked
- **THEN** a Lean theorem `g.RDFSEntails q` is obtained

### Requirement: Checking modulo values
`checkQueryOver ds rules g q c` SHALL be `checkQuery rules (g.vnorm ds) (q.vnorm ds) c`. `checkQueryOver_sound` SHALL prove that acceptance under `rdfsRulesOver ds` gives `g.RDFSEntailsOver ds q`, `checkQueryOver_sound_rdf` the same for `rdfRulesOver ds` and `RDFEntailsOver`, and `checkQueryOver_sound_d` for `simpleRules` and a well-formed `q`, `DEntailsOver`. `checkQuery` and `Derives` SHALL not change.

#### Scenario: Different lexical forms of one value
- **WHEN** a certificate of fact nodes for `ex:a ex:age "42"^^xsd:integer` is checked by `checkQueryOver [integer] simpleRules` against `ex:a ex:age "042"^^xsd:integer`
- **THEN** it is accepted, and `g.DEntailsOver [integer] q` is obtained

#### Scenario: Without the datatype the forms differ
- **WHEN** the same certificate is checked by `checkQuery simpleRules`
- **THEN** it is rejected, because the fact is not in the graph

#### Scenario: Value checking theorems are axiom-clean
- **WHEN** the axioms of `checkQueryOver_sound`, `checkQueryOver_sound_rdf` and `checkQueryOver_sound_d` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`
