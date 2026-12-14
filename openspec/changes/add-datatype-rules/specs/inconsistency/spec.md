## ADDED Requirements

### Requirement: Ill-typed literal clashes
`dClashRulesOver ds` SHALL be the clash rules `d-clash-s`, `d-clash-p` and `d-clash-o`: a triple whose subject, predicate or object satisfies `containsIllTyped ds`, proven sound under `XsdCore ds`. `checkClash_sound_over_d`, `_rdf` and `_rdfs` SHALL prove that acceptance gives `¬ ∃ I : XsdInterp ds, C I ∧ I.Satisfies g` for no condition, `IsRDF` and `IsRDFS`; under RDFS the clash rules SHALL be `rdfsClashRules ++ dClashRulesOver ds`.

#### Scenario: An ill-typed integer in a triple term clashes
- **WHEN** `:a1 :p1 <<( :a :b "c"^^xsd:integer )>> .` is checked with a clash certificate using `d-clash-o` over `[integer]`
- **THEN** the checker accepts it under `rdfRulesOver [integer]`, and `¬ ∃ I : XsdInterp [integer], I.IsRDF ∧ I.Satisfies g` is obtained

#### Scenario: A well-typed integer does not clash
- **WHEN** `d-clash-o` is matched against `:a1 :p1 <<( :a :b "1"^^xsd:integer )>> .` over `[integer]`
- **THEN** the guard fails and the clash certificate is rejected

#### Scenario: Datatype clash theorems are axiom-clean
- **WHEN** the axioms of the three `checkClash_sound_over_*` theorems are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`
