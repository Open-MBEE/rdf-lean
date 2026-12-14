## ADDED Requirements

### Requirement: Value guards
`Guard` SHALL gain `valueIn v d` (`v` is a well-typed literal of the recognized datatype `d`: its datatype is `d` and its value, in the value space of `d`, exists) and `containsIllTyped ds v` (an ill-typed literal of a datatype in `ds` occurs in `v` at any depth). `Guard.check_sound` SHALL cover them, and `Guard.render` SHALL render each new guard so that the rendering stays injective and the five existing guards render as before.

#### Scenario: valueIn accepts well-typed literals of its datatype
- **WHEN** `valueIn ?l integer` is checked with `?l ↦ "7"^^xsd:integer`, `?l ↦ "c"^^xsd:integer` and `?l ↦ "7"^^xsd:string`, and `valueIn ?l decimal` with `?l ↦ "7"^^xsd:integer`
- **THEN** it accepts the first and rejects the other three; an integer literal is typed `xsd:decimal` by `GrdfD1-decimal-of-integer`, not by the guard

#### Scenario: containsIllTyped looks inside triple terms
- **WHEN** `containsIllTyped [integer] ?o` is checked with `?o ↦ <<( :a :b "c"^^xsd:integer )>>` and with `?o ↦ <<( :a :b "1"^^xsd:integer )>>`
- **THEN** it accepts the first and rejects the second

#### Scenario: New guards have their own rendering
- **WHEN** `Guard.render` is applied to `valueIn "l" integer`, `valueIn "l" decimal` and `containsIllTyped [integer] "l"`
- **THEN** the three lines differ from each other and from the rendering of every existing guard

### Requirement: Datatype rules over recognized datatypes
`datatypeRulesOver ds` SHALL give, for each `d ∈ ds`, GrdfD1 for `d` with the guard `valueIn` in subject and object position, and `GrdfD1-decimal-of-integer` when both are in `ds`. `rdfRulesOver ds` SHALL be `rdfRules` followed by them; `rdfsRulesOver ds` SHALL be `rdfsRules` followed by them, the inside-proposition forms and `d rdf:type rdfs:Datatype` for each `d`. Each list SHALL be proven sound for its `Over` relation.

#### Scenario: An integer literal is typed
- **WHEN** `ex:a ex:age "42"^^xsd:integer .` is saturated under `rdfRulesOver [integer, decimal]`
- **THEN** `"42"^^xsd:integer rdf:type xsd:integer` and `"42"^^xsd:integer rdf:type xsd:decimal` are derived

#### Scenario: Datatype rule sets are sound
- **WHEN** the axioms of `rdfRulesOver_sound` and `rdfsRulesOver_sound` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

### Requirement: Datatype typing in every position
`rdfsRulesOver ds` SHALL include, for every `ds` including `[]`, GrdfD1 for `xsd:string`, `rdf:langString` and `rdf:dirLangString` in subject position, and for a literal in subject or object position of a triple term typed `rdfs:Proposition`, each proven sound under `RDFSCore`. `rdfsRules` and `rdfRules`, their rule counts and their rules digests SHALL not change, and the statements of `rdfsRules_sound` and `Derives.sound` SHALL not change.

#### Scenario: A literal inside a triple term is typed under RDFS over D₀
- **WHEN** `ex:r rdf:reifies <<( ex:a ex:p "x"@en )>> .` is saturated under `rdfsRulesOver []`
- **THEN** `"x"@en rdf:type rdf:langString` is derived, through `Grdfs14-o` and `GrdfD1-langString-in-o`

#### Scenario: The base rule lists and their digests are unchanged
- **WHEN** `rulesDigest rdfsRules`, `rulesDigest rdfRules` and `rulesDigest owlRules` are computed after this change
- **THEN** each equals its value before this change, because no rule of these lists and no rendering of an existing guard changed, and every recorded `rdfs` and `owl` envelope is accepted without `--datatypes`
