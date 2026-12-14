## ADDED Requirements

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
