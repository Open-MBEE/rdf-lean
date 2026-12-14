## ADDED Requirements

### Requirement: Value comparison guards
`Guard` SHALL gain `valueCompare op a b` over variables or literals, holding when both sides have values and they stand in `op` by `DValue.Lt` or value equality. `Guard.check` SHALL decide it with `DValue.compare?`, and `Guard.check_sound` SHALL cover it. `Guard.render` SHALL render it injectively, and no rule of `rdfRulesOver` or `rdfsRulesOver` SHALL use it.

#### Scenario: Comparisons use values
- **WHEN** `valueCompare ge ?age "18"^^xsd:integer` is checked with `?age ↦ "18.0"^^xsd:decimal` and with `?age ↦ "17"^^xsd:integer`
- **THEN** it accepts the first and rejects the second

#### Scenario: A value-less side never compares
- **WHEN** `valueCompare ne ?x "1"^^xsd:integer` is checked with `?x ↦ ex:a` and with `?x ↦ "c"^^xsd:integer`
- **THEN** it rejects both

#### Scenario: A domain rule with a comparison is sound
- **WHEN** the rule `?p ex:age ?a ⇒ ?p rdf:type ex:Adult` with the guard `valueCompare ge ?a "18"^^xsd:integer` is used in a certificate checked by `checkQueryOver [integer]`
- **THEN** the checker accepts it for `ex:bob ex:age "042"^^xsd:integer`, and `Guard.check_sound` gives the guard's meaning in every `XsdInterp [integer]`
