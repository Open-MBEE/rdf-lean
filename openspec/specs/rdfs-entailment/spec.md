# rdfs-entailment Specification

## Purpose
Horn rules over generalized triple patterns, the RDFS rule set proven so far, the derivation relation, and the soundness theorems that turn derivations into RDFS entailments, for single triples and for graph queries with existential blank nodes.

## Requirements

### Requirement: Rule format
A `Rule` SHALL have a name, a list of body triple patterns, a head triple pattern and a list of guards. A pattern position SHALL be a named variable, a term, or a triple-term pattern of three positions, in any position and nested to any depth. `Rule.RangeRestricted` (every head variable, including those inside triple-term patterns, occurs in the body) and `Rule.UniqueNames` SHALL be decidable. A rule without premises SHALL have a ground head.

#### Scenario: Rules are range-restricted
- **WHEN** the rules of `rdfsRules` are checked
- **THEN** `decide` proves each range-restricted

#### Scenario: Rule names are unique
- **WHEN** the names of `rdfsRules` are checked
- **THEN** `decide` proves them unique

#### Scenario: Triple-term patterns match inside triple terms
- **WHEN** the body pattern `?x ?a <<( ?s ?p ?o )>>` is matched against `ex:r rdf:reifies <<( ex:a ex:p ex:b )>>`
- **THEN** the match binds `?s ↦ ex:a`, `?p ↦ ex:p`, `?o ↦ ex:b`, and instantiating the pattern gives back the triple

#### Scenario: Triple-term patterns do not match other terms
- **WHEN** the same pattern is matched against `ex:r ex:q ex:b`
- **THEN** the match fails

### Requirement: RDFS rule set
`rdfsRules` SHALL be `rdfsBasicRules ++ rdfsExtraRules ++ axiomRules`, where:
- `rdfsBasicRules` are rdfs2, rdfs3, rdfs5, rdfs7, rdfs9 and rdfs11;
- `rdfsExtraRules` are rdfD2, rdfs4a, rdfs4b, rdfs6, rdfs8, rdfs10, rdfs12, rdfs13, GrdfD1 for `xsd:string`, for `rdf:langString` and for `rdf:dirLangString`, the three `rdf:_n` axioms for container membership properties used as predicates, and the proposition rules;
- `axiomRules` has one rule without premises per RDF and RDFS axiomatic triple without `rdf:_n`, and per rdfs1 triple for D (RDF 1.2 Semantics §8, §9).

Every rule SHALL be proven sound (`rdfsRules_sound`).

#### Scenario: The six proven rules
- **WHEN** the names of `rdfsBasicRules` are listed
- **THEN** they are `rdfs2`, `rdfs3`, `rdfs5`, `rdfs7`, `rdfs9`, `rdfs11` in that order

#### Scenario: The full rule set
- **WHEN** the rule lists are inspected
- **THEN** the extra rules have the names above in order, there are 53 axiom rules and 80 rules in all

#### Scenario: New rules check and derive
- **WHEN** a certificate using rdfD2, rdfs4a, rdfs4b, GrdfD1-string, an axiom, the container type axiom, rdfs12 and rdfs7 is checked
- **THEN** all ten nodes are accepted and `Derives rdfsRules g (ex:seq rdfs:member ex:a)` is obtained

#### Scenario: RDF 1.2 axioms are rules
- **WHEN** `axiomRules` is inspected
- **THEN** it contains the axioms `rdf:reifies rdf:type rdf:Property`, `rdf:reifies rdfs:domain rdfs:Resource`, `rdf:reifies rdfs:range rdfs:Proposition`, `rdfs:Proposition rdfs:subClassOf rdfs:Resource` and `rdf:dirLangString rdf:type rdfs:Datatype`

### Requirement: Derivation relation
`Derives rules g t` SHALL hold when `t ∈ g`, or when `t` is the head of a rule in `rules` instantiated by a substitution under which the guards hold and every body instance is derivable.

#### Scenario: A rule instance derives its head
- **WHEN** `g` is `ex:A rdfs:subClassOf ex:B . ex:x rdf:type ex:A .`
- **THEN** `Derives rdfsRules g` holds for `ex:x rdf:type ex:B .` by rdfs9

### Requirement: Soundness
`Derives.sound` SHALL prove that `Derives rdfsRules g t` implies that `g` RDFS-entails the graph `{t}`, and `Derives.sound_graph` SHALL prove that if every triple of `q`, with its blank nodes replaced by a mapping `μ`, is derivable from `g`, then `g` RDFS-entails `q`. Both SHALL use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

#### Scenario: Derived triples are entailed
- **WHEN** `ex:x rdf:type ex:B .` is derived from `ex:A rdfs:subClassOf ex:B . ex:x rdf:type ex:A .`
- **THEN** `Derives.sound` gives the RDFS entailment

#### Scenario: Graph queries with blank nodes are entailed
- **WHEN** the query `_:who rdf:type ex:B .` is instantiated with `_:who ↦ ex:x`
- **THEN** `Derives.sound_graph` gives the RDFS entailment of the query

#### Scenario: Soundness theorems are axiom-clean
- **WHEN** the axioms of `Derives.sound`, `Derives.sound_graph`, `rdfsRules_sound` and `RDFSConditions.toCore` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

### Requirement: Guards
`Guard` SHALL have the constructors:
- `containerMembership v`: the value of `v` is `rdf:_n` with `n ≥ 1`;
- `stringLiteral v`: a literal with datatype `xsd:string`;
- `langLiteral v`: a language-tagged literal without direction;
- `dirLangLiteral v`: a directional language-tagged literal.

Each SHALL have a meaning `Guard.Holds` and a decision `Guard.check`, and `Guard.check_sound` SHALL prove that a guard that checks holds.

#### Scenario: Container membership IRIs are recognized exactly
- **WHEN** `containerIndex?` is applied to `rdf:_3`, `rdf:_12`, `rdf:_0`, `rdf:_03`, `rdf:_x` and `rdfs:member`
- **THEN** it returns 3, 12 and nothing for the others

#### Scenario: Literal guards test the datatype
- **WHEN** the literal guards are checked on an `xsd:string`, an `xsd:integer` and a language-tagged literal
- **THEN** `stringLiteral` accepts only the first and `langLiteral` only the last

#### Scenario: A failing guard rejects the node
- **WHEN** a certificate applies GrdfD1-string to an IRI object, or the container rules to `rdf:_0`
- **THEN** the checker rejects it

#### Scenario: Directional literals have their own guard
- **WHEN** `langLiteral` and `dirLangLiteral` are checked on `"a"@en` and `"a"@en--rtl`
- **THEN** `langLiteral` accepts only the first and `dirLangLiteral` only the second

### Requirement: Proposition rules
`rdfsExtraRules` SHALL include generalized forms of the RDF 1.2 patterns rdfs14 and rdfs14a (RDF 1.2 Semantics §9.2.1), each proven sound for RDFS entailment:
- `Grdfs14-s`, `Grdfs14-p` and `Grdfs14-o`: a triple whose subject, predicate or object is a triple term `<<( a b c )>>` derives `<<( a b c )>> rdf:type rdfs:Proposition`;
- `Grdfs14-in-s`, `Grdfs14-in-p` and `Grdfs14-in-o`: a triple term typed `rdfs:Proposition` whose subject, predicate or object is itself a triple term derives that inner triple term typed `rdfs:Proposition`;
- `rdfs14a`: a rule without premises whose ground head is `<<( rdf:type rdf:type rdf:Property )>> rdf:type rdfs:Proposition`.

The existential forms of rdfs14 and rdfs14a SHALL be obtained as graph queries whose instance mapping sends their blank node to the triple term.

#### Scenario: A reified triple term is a proposition
- **WHEN** `g` is `ex:r rdf:reifies <<( ex:a ex:p ex:b )>> .`
- **THEN** `Derives rdfsRules g` holds for `<<( ex:a ex:p ex:b )>> rdf:type rdfs:Proposition` by `Grdfs14-o`

#### Scenario: Nested triple terms are propositions
- **WHEN** `g` is `ex:r rdf:reifies <<( ex:a ex:p <<( ex:c ex:q ex:d )>> )>> .`
- **THEN** `Derives rdfsRules g` holds for `<<( ex:c ex:q ex:d )>> rdf:type rdfs:Proposition` by `Grdfs14-o` and `Grdfs14-in-o`

#### Scenario: rdfs14 as a graph query
- **WHEN** the query `_:n rdf:type rdfs:Proposition . ex:r rdf:reifies _:n .` is instantiated with `_:n ↦ <<( ex:a ex:p ex:b )>>` over the graph above
- **THEN** `Derives.sound_graph` gives the RDFS entailment of the query

#### Scenario: rdfs14a holds for the empty graph
- **WHEN** the query `_:n rdf:type rdfs:Proposition .` is instantiated with `_:n ↦ <<( rdf:type rdf:type rdf:Property )>>`
- **THEN** the empty graph RDFS-entails it through `rdfs14a`

### Requirement: Regime rule sets
The library SHALL define `simpleRules`, the empty list, and `rdfRules`, which is rdfD2, GrdfD1 for the three datatypes of D, the RDF axioms as rules and the `rdf:_n rdf:type rdf:Property` rule for container membership properties used as predicates. It SHALL prove `Derives.sound_graph_simple`: a query whose instance under `μ` is in `g` is simply entailed by `g`. It SHALL prove `Derives.sound_graph_rdf`: a query whose instance under `μ` is derivable by `rdfRules` is RDF-entailed by `g`. Both proofs SHALL use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

#### Scenario: Simple entailment of an instance
- **WHEN** `g` is `ex:a ex:p ex:b .` and the query `_:x ex:p ex:b .` is instantiated with `_:x ↦ ex:a`
- **THEN** `Derives.sound_graph_simple` gives `g.SimpleEntails q`

#### Scenario: RDF entailment by rdfD2
- **WHEN** `g` is `ex:a ex:p ex:b .`
- **THEN** `Derives.sound_graph_rdf` gives the RDF entailment of `ex:p rdf:type rdf:Property .`

#### Scenario: RDF rules do not use RDFS conditions
- **WHEN** `rdfRules` is inspected
- **THEN** no rule mentions an `rdfs:` IRI, and `rdfRules_sound` is proven from the RDF conditions alone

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
