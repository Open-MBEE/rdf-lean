# countermodels Specification

## Purpose
TBD - created by archiving change add-countermodels. Update Purpose after archive.

## Requirements

### Requirement: Model presentations
A `Presentation` SHALL describe an interpretation by finite data: sorts with a kind (`base`, `string`, `integer`, `decimal`, `boolean`, `dateTime`, `lang`, `dirLang`, `otherLit`, `triple`) and IR/IP flags; an IRI table with defaults (other IRIs, other `rdf:_n`); literal defaults by kind and overrides; a default triple sort and triple-sort table; an `IEXT` table over sorts; a blank-node assignment. `WellFormedOver ds` SHALL decide ranges and kind purity over `ds`; `WellFormed` is its `[]` case.

#### Scenario: A well-formed presentation is accepted
- **WHEN** a presentation with two base sorts, the four literal default sorts, a triple sort and an `IEXT` table is checked for well-formedness
- **THEN** `WellFormed` holds and is decided `true`

#### Scenario: Impure kinds are rejected
- **WHEN** an `xsd:string` literal is overridden to a sort of kind `base`, or a `lang` sort is the default for `xsd:string`, or an override sort has no literal
- **THEN** `WellFormed` is decided `false` with a located reason

#### Scenario: A bad triple-sort table is rejected
- **WHEN** a table entry has a key component out of range, a sort of kind `base`, a sort that is not a resource, or a key listed twice
- **THEN** `WellFormed` is decided `false` with a located reason

#### Scenario: A non-canonical literal cannot be overridden over its datatype
- **WHEN** `"042"^^xsd:integer` is overridden to a sort of kind `integer`, and well-formedness is decided over `[integer]`
- **THEN** `WellFormedOver [integer]` is decided `false`, since only canonical literals are values

#### Scenario: Without its datatype a literal keeps its old kind
- **WHEN** `"042"^^xsd:integer` is overridden to a sort of kind `otherLit`, and well-formedness is decided over `[]`
- **THEN** `WellFormed` is decided `true`, as before this change

### Requirement: Presentation interpretations
`Presentation.interp` SHALL build a `SimpleInterp`, and `Presentation.dinterp` a `DInterp`, over the free carrier `CDom := base i | lit l | tt x y z`, with `IT := tt` and IR, IP and `IEXT` read from the sort tables through `sortOf`. `IL l` SHALL be `some (lit l)` with tags lowercased, except for an ill-typed `xsd:string`, which SHALL get `none` and sort 0. The fields SHALL be proven for every well-formed presentation whose triple sort and IRI sorts satisfy the IR ∪ IP conditions.

#### Scenario: IT is injective by construction
- **WHEN** `IT_inj` is proven for `Presentation.interp`
- **THEN** the proof uses only the injectivity of `tt` and no property of the tables

#### Scenario: Literal values are injective
- **WHEN** `strVal_inj`, `langVal_inj` and `dirLangVal_inj` are proven for `Presentation.dinterp`
- **THEN** they hold for every presentation, by the injectivity of `lit` and of `Literal`'s constructors

#### Scenario: Presentation string values follow the lexical space
- **WHEN** `strVal_lex` and `strVal_lex_some` are proven for `Presentation.dinterp`
- **THEN** `strVal "ab"` is `some (lit "ab"^^xsd:string)` and `strVal "a\u0000b"` is `none`, for every presentation

#### Scenario: A graph with an ill-typed string has no countermodel
- **WHEN** a presentation is checked as a countermodel for a graph that contains `"a\u0000b"^^xsd:string`
- **THEN** the checker rejects it, naming the triple of the graph that does not hold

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

### Requirement: Model checker
`checkCountermodel regime g q m` SHALL return `.ok ()` only when all of the following hold:
- `m` is well-formed;
- every sort-level condition of the regime holds;
- the assignment of `m`, extended to the blank nodes of `g`, makes every triple of `g` hold;
- no assignment of IR sorts to the blank nodes of `q` makes every triple of `q` hold, decided by an exhaustive backtracking search.

The regime is `simple`, `rdf` or `rdfs`. The search SHALL take a step budget, and exhausting the budget SHALL be an error, never an acceptance. Otherwise the checker SHALL return an error naming the first failed condition, the triple of `g` that does not hold, or the satisfying assignment of `q`.

#### Scenario: subClassOf is not symmetric
- **WHEN** a countermodel for `{ex:A rdfs:subClassOf ex:B} ⊭ {ex:B rdfs:subClassOf ex:A}` is checked under `rdfs`
- **THEN** the checker accepts it

#### Scenario: A model of q is rejected
- **WHEN** a presentation in which the query `_:x rdf:type ex:C` holds for some sort is checked as a countermodel to that query
- **THEN** the checker returns an error that gives the satisfying sort assignment

#### Scenario: A model that misses g is rejected
- **WHEN** a presentation's `IEXT` table lacks a triple of `g`
- **THEN** the checker returns an error naming that triple

#### Scenario: Budget exhaustion is not acceptance
- **WHEN** the query search exceeds its step budget
- **THEN** the checker returns an error and the verdict is not REFUTED

### Requirement: Countermodel soundness
`checkCountermodel_sound_simple`, `checkCountermodel_sound_rdf` and `checkCountermodel_sound_rdfs` SHALL prove that acceptance under the regime gives `¬ g.SimpleEntails q`, `¬ g.RDFEntails q` and `¬ g.RDFSEntails q`. `checkCountermodel_consistent` SHALL prove that acceptance gives an interpretation of the regime that satisfies `g`. The query-search completeness lemma SHALL prove that a search returning no assignment means no assignment `A : BlankNode → CDom` into IR satisfies `q`. Every theorem SHALL use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

#### Scenario: An accepted countermodel gives non-entailment
- **WHEN** the checker accepts a countermodel for `{ex:x rdf:type ex:C} ⊭ {ex:x rdf:type ex:D}` under `rdfs`
- **THEN** a Lean theorem `¬ g.RDFSEntails q` is obtained from it by `checkCountermodel_sound_rdfs`

#### Scenario: Refuting RDFS refutes the weaker regimes
- **WHEN** an `rdfs` countermodel is accepted
- **THEN** `¬ g.RDFEntails q` and `¬ g.SimpleEntails q` follow through `RDFEntails.toRDFS`, `DEntails.toRDF` and `SimpleEntails.toD`

#### Scenario: Countermodel theorems are axiom-clean
- **WHEN** the axioms of the three soundness theorems and of `checkCountermodel_consistent` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: The hand-built vacuity countermodels are reproduced
- **WHEN** the three non-entailments of `Tests/Semantics/Vacuity.lean` are restated as presentations and checked
- **THEN** each is accepted, and the resulting theorems match the hand proofs' statements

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
The W3C RDF 1.2 semantics suite runner SHALL run every `NegativeEntailmentTest` whose datatypes are within `{xsd:string, rdf:langString, rdf:dirLangString}` and the five recognized XSD datatypes under its regime, over the test's `ds` when non-empty, try the finder, and record each test as refuted, unknown (candidate rejected or budget exhausted) or not run (other datatypes, or OWL). The four negative triple-term tests SHALL be refuted. A positive test SHALL never be refuted.

#### Scenario: Negative tests are refuted or reported
- **WHEN** the RDF 1.2 semantics suite runs
- **THEN** every negative entailment test within D is listed as refuted or unknown with a reason, and the counts are printed

#### Scenario: Positive tests are never refuted
- **WHEN** the finder is run on every positive entailment test of the suite
- **THEN** the checker accepts no candidate for any of them

#### Scenario: All four negative triple-term tests are refuted
- **WHEN** `triple-term-not-asserted`, `triple-terms-no-spurious`, `bnodes-in-triple-term-subject-and-object-fail` and `constrained-bnodes-in-triple-term-fail` run
- **THEN** each is recorded as refuted, and none as unknown

#### Scenario: Positive datatype tests are never refuted
- **WHEN** the finder is run on `opaque-literal` over `[integer]`
- **THEN** `checkCountermodelOver` accepts no candidate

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

### Requirement: Countermodels over recognized datatypes
`Presentation.dinterpOver ds` SHALL build an `XsdInterp ds` that interprets a well-typed literal of `ds` as its canonical literal. `checkCountermodelOver ds` SHALL check `WellFormedOver ds`, the class condition of each `d ∈ ds` over sort kinds, and `rdfs:Datatype` under RDFS. `checkCountermodelOver_sound_simple`, `_rdf` and `_rdfs` SHALL give `¬ DEntailsOver`, `¬ RDFEntailsOver` and `¬ RDFSEntailsOver`; `checkCountermodelOver_consistent` a model.

#### Scenario: Different integer values are refuted
- **WHEN** the finder runs on `{ex:a ex:p "1"^^xsd:integer}` with the query `{ex:a ex:p "2"^^xsd:integer}` over `[integer]` under `rdf`
- **THEN** `checkCountermodelOver` accepts the candidate, giving `¬ g.RDFEntailsOver [integer] q` and `¬ g.RDFEntails q`

#### Scenario: Equal values are never refuted
- **WHEN** the finder runs on `{ex:a ex:p "042"^^xsd:integer}` with the query `{ex:a ex:p "42"^^xsd:integer}` over `[integer]`
- **THEN** the checker accepts no candidate

#### Scenario: The finder separates query literals
- **WHEN** the finder runs on `{ex:a ex:p "1"^^xsd:integer}` with the query `{ex:a ex:p "1.5"^^xsd:decimal}` over `[integer, decimal]`
- **THEN** the query literal has its own sort of kind `decimal`, and the checker accepts the candidate

#### Scenario: Datatype countermodel theorems are axiom-clean
- **WHEN** the axioms of the three `checkCountermodelOver_sound_*` theorems and `checkCountermodelOver_consistent` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

### Requirement: Countermodel format over recognized datatypes
The JSON form of a countermodel SHALL accept the kind names `integer`, `decimal`, `boolean` and `dateTime` and an optional `datatypes` field listing the recognized datatypes it is checked over; a missing field SHALL read as `[]`. The form SHALL round-trip.

#### Scenario: A countermodel over datatypes round-trips
- **WHEN** a presentation with an `integer` sort and `datatypes: ["xsd:integer"]` is rendered to JSON and parsed back
- **THEN** it parses to itself and `checkCountermodelOver` gives the same verdict on both

#### Scenario: Recorded countermodels read over D₀
- **WHEN** a countermodel recorded before this change is read
- **THEN** its `datatypes` is `[]`, and it gets the same verdict as before
