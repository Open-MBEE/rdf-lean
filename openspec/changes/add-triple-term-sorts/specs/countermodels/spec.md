## ADDED Requirements

### Requirement: Triple-term sort table
A presentation SHALL map keys of component sorts to triple sorts, with `tripleSort` as the default for unlisted keys. The sort of `tt x y z` SHALL be `ttSort` of the sorts of `x`, `y` and `z`, stated by `sortOf_tt`. `holds_iff` and the soundness theorems SHALL keep their statements.

#### Scenario: Different components give different sorts
- **WHEN** a presentation lists the key of `<<( ex:a ex:b ex:c )>>` and not that of `<<( ex:a ex:b ex:d )>>`, with `ex:c` and `ex:d` in different sorts
- **THEN** the two triple terms have different sorts, and the second has the default triple sort

#### Scenario: Nested triple terms are keyed recursively
- **WHEN** the sort of `<<( ex:r ex:q <<( ex:a ex:b ex:c )>> )>>` is computed
- **THEN** its key uses the sort of the inner triple term, and `sortOf_tt` gives it without unfolding the table

#### Scenario: The lemma about triple-term sorts is axiom-clean
- **WHEN** the axioms of `sortOf_tt` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

## MODIFIED Requirements

### Requirement: Model presentations
A `Presentation` SHALL describe an interpretation by finite data: sorts with a kind (`base`, `string`, `lang`, `dirLang`, `otherLit`, `triple`) and IR and IP flags; an IRI table with defaults for other IRIs and other `rdf:_n`; literal defaults by kind and overrides; a default triple sort and a triple-sort table; an `IEXT` table over sorts; a blank-node assignment. `Presentation.WellFormed` SHALL be decidable, with indices in range and kinds pure.

#### Scenario: A well-formed presentation is accepted
- **WHEN** a presentation with two base sorts, the four literal default sorts, a triple sort and an `IEXT` table is checked for well-formedness
- **THEN** `WellFormed` holds and is decided `true`

#### Scenario: Impure kinds are rejected
- **WHEN** an `xsd:string` literal is overridden to a sort of kind `base`, or a `lang` sort is the default for `xsd:string`, or an override sort has no literal
- **THEN** `WellFormed` is decided `false` with a located reason

#### Scenario: A bad triple-sort table is rejected
- **WHEN** a table entry has a key component out of range, a sort of kind `base`, a sort that is not a resource, or a key listed twice
- **THEN** `WellFormed` is decided `false` with a located reason

### Requirement: Lifting lemmas
For each regime, every condition SHALL have a decidable sort-level form and a lemma lifting it to `Presentation.interp` or `Presentation.dinterp`: the `SimpleInterp` fields, `RDFConditions` and `RDFSConditions`. Conditions over all `rdf:_n` SHALL be discharged by the listed IRIs and the default; over all literals by the overrides and kind defaults; over all triple terms by the default and every table triple sort.

#### Scenario: The rdf:_n axioms lift
- **WHEN** a presentation lists `rdf:_1` and `rdf:_2`, and its default `rdf:_n` sort is a property in the class `rdf:Property`
- **THEN** `axioms_member` holds for every `n` on `Presentation.dinterp`

#### Scenario: Datatype classes lift through kind purity
- **WHEN** the sort-level form of `string_class` holds (a sort is in the class of `xsd:string` iff its kind is `string`) on a well-formed presentation
- **THEN** `string_class` holds for every element of the carrier

#### Scenario: A violated sort-level condition is detected
- **WHEN** a presentation's `IEXT` table has `ex:A rdfs:subClassOf ex:B` and `ex:x rdf:type ex:A` but not `ex:x rdf:type ex:B`
- **THEN** the sort-level form of `subClass_ext` is decided `false` and names the condition

#### Scenario: Every triple sort must be a proposition
- **WHEN** a presentation types its default triple sort `rdfs:Proposition` but not one of its table sorts, and is checked under `rdfs`
- **THEN** the condition "triple terms are rdfs:Proposition" is decided `false`

### Requirement: Countermodel format
A countermodel SHALL have a JSON form with `"kind": "countermodel"`, the regime, the sorts, the IRI table with its defaults, the literal defaults and overrides in RDF 1.2 N-Triples syntax, the default triple sort, an optional `tripleSorts` table, the `IEXT` table and the blank-node assignment. A missing `tripleSorts` SHALL read as an empty table. Reading SHALL be untrusted, the form SHALL round-trip, and it SHALL be a version-2 envelope payload.

#### Scenario: Countermodel JSON round-trips
- **WHEN** a presentation with literal overrides, a directional literal and a blank-node assignment is rendered to JSON and parsed back
- **THEN** it parses to itself and the checker gives the same verdict on both

#### Scenario: A table of triple sorts round-trips
- **WHEN** a presentation with two `tripleSorts` entries is rendered to JSON and parsed back
- **THEN** it parses to itself and the checker gives the same verdict on both

#### Scenario: Recorded countermodels keep their verdict
- **WHEN** every countermodel recorded before this change is read and checked
- **THEN** each reads with an empty table and gets the same verdict as before

### Requirement: Countermodel finder
The Elpi bridge SHALL build a candidate presentation from the closure of `g` under the regime's rules: one sort per closure IRI, blank node and literal; every IRI of `q` as its own sort; default sorts for literal kinds, triple terms, other IRIs and other `rdf:_n`; one triple sort per key of a closure triple term; the closure as `IEXT`. The finder is untrusted: a rejected candidate SHALL give UNKNOWN with the failed condition, never REFUTED.

#### Scenario: The finder refutes a missing type
- **WHEN** the pet ontology and the query `ex:tom rdf:type ex:Dog` are given to the finder under `rdfs`
- **THEN** it builds a candidate that the checker accepts

#### Scenario: A rejected candidate gives UNKNOWN
- **WHEN** a graph needs a datatype typing that the rules do not derive (a literal inside a triple term) and the canonical candidate violates a condition
- **THEN** the finder's candidate is rejected, the failed condition is reported, and the verdict is UNKNOWN

#### Scenario: The finder separates triple terms
- **WHEN** the finder runs on `:a1 :p1 <<( :a :b :c )>>` with the query `:a1 :p1 <<( :a :b :d )>>` under `simple`
- **THEN** the two triple terms get different sorts and the checker accepts the candidate

### Requirement: Negative entailment conformance
The W3C RDF 1.2 semantics suite runner SHALL run every `NegativeEntailmentTest` whose datatypes are within `{xsd:string, rdf:langString, rdf:dirLangString}` under its regime, try the finder, and record each test as refuted, unknown (candidate rejected or budget exhausted) or not run (datatypes outside D, or OWL). The four negative triple-term tests SHALL be refuted. A positive test SHALL never be refuted.

#### Scenario: Negative tests are refuted or reported
- **WHEN** the RDF 1.2 semantics suite runs
- **THEN** every negative entailment test within D is listed as refuted or unknown with a reason, and the counts are printed

#### Scenario: Positive tests are never refuted
- **WHEN** the finder is run on every positive entailment test of the suite
- **THEN** the checker accepts no candidate for any of them

#### Scenario: All four negative triple-term tests are refuted
- **WHEN** `triple-term-not-asserted`, `triple-terms-no-spurious`, `bnodes-in-triple-term-subject-and-object-fail` and `constrained-bnodes-in-triple-term-fail` run
- **THEN** each is recorded as refuted, and none as unknown
