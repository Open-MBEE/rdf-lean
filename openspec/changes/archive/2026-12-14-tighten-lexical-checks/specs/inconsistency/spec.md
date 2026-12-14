## MODIFIED Requirements

### Requirement: Datatype clash
`DInterp` SHALL state that `strVal s = none` whenever `s` is not in the lexical space of `xsd:string` (a code point outside XML 1.1 `Char`), and that `strVal s` is defined otherwise. `Xsd.isStringLexical` SHALL decide that lexical space, and the clash rule `dClashString` (`?s ?p ?o` with the guard `illTypedString ?o`) SHALL be proven sound under `RDFSClashCore`, which every RDFS interpretation satisfies.

#### Scenario: An ill-typed string literal clashes
- **WHEN** the graph `ex:a ex:p "a\u0000b"^^xsd:string .` is checked with a clash certificate using `dClashString`
- **THEN** the checker accepts it, and the graph is proven to have no RDFS interpretation

#### Scenario: A well-typed string does not clash
- **WHEN** `dClashString` is matched against `ex:a ex:p "ab"^^xsd:string .`
- **THEN** the guard fails and the clash certificate is rejected

#### Scenario: Every RDFS interpretation is a clash interpretation
- **WHEN** an RDFS interpretation is given
- **THEN** `RDFSClashCore` holds for it, from `IsRDFS.toCore` and `DInterp.isWellTyped`

### Requirement: Clash checker soundness
`checkClash_sound` SHALL prove, for any class `C` under which every rule and clash rule is sound, that an accepted clash certificate gives `¬ ∃ I, C I ∧ ∃ A, ∀ t ∈ g, I.Holds A t`. It SHALL be instantiated as `checkClash_sound_owl` (`¬ ∃ I : DInterp, I.IsOWL ∧ I.Satisfies g`) and `checkClash_sound_rdfs` (`¬ ∃ I : DInterp, I.IsRDFS ∧ I.Satisfies g`). `checkClash_explodes_owl` SHALL derive `g.OWLEntails q` for every `q`. All SHALL be axiom-clean.

#### Scenario: An accepted clash proves unsatisfiability
- **WHEN** the checker accepts the `cax-dw` clash certificate above
- **THEN** a Lean theorem `¬ ∃ I : DInterp, I.IsOWL ∧ I.Satisfies g` is obtained from it

#### Scenario: Explosion is a theorem
- **WHEN** the same certificate is accepted
- **THEN** `g.OWLEntails q` is obtained for the unrelated query `ex:moon rdf:type ex:Cheese`

#### Scenario: Clash theorems are axiom-clean
- **WHEN** the axioms of `checkClash_sound`, `checkClash_sound_owl`, `checkClash_sound_rdfs` and `checkClash_explodes_owl` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: The RDFS clash theorem has no extra assumption
- **WHEN** the clash certificate of `ex:a ex:p "a\u0000b"^^xsd:string .` is accepted
- **THEN** `¬ ∃ I : DInterp, I.IsRDFS ∧ I.Satisfies g` is obtained, with no `IsWellTyped` conjunct
