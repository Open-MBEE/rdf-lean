## ADDED Requirements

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

## MODIFIED Requirements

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
