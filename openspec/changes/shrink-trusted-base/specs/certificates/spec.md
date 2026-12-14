## MODIFIED Requirements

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
