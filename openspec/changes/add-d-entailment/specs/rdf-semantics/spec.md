## ADDED Requirements

### Requirement: XSD interpretations
`XsdInterp (ds : List DType)` SHALL extend `DInterp`. For literals whose datatypes are in `ds`, it SHALL require that an ill-typed one has no denotation, a well-typed one denotes, and two well-typed ones denote the same element exactly when their values are equal (RDF 1.2 Semantics §7.1). `DInterp` and its fields SHALL not change.

#### Scenario: Equal values denote the same element
- **WHEN** `"042"^^xsd:integer` and `"42"^^xsd:integer` are interpreted in an `XsdInterp [integer]`
- **THEN** `IL` gives the same element for both

#### Scenario: Ill-typed recognized literals denote nothing
- **WHEN** `"c"^^xsd:integer` is interpreted in an `XsdInterp [integer]`
- **THEN** `IL` is undefined on it

#### Scenario: Unrecognized datatypes are unconstrained
- **WHEN** `"c"^^xsd:integer` is interpreted in an `XsdInterp [decimal]`
- **THEN** no field constrains `IL` on it

### Requirement: XSD semantic conditions
`XsdInterp.IsRDF` SHALL add to `IsRDF`, for each `d ∈ ds`, that `ICEXT(I(d))` is the value space of `d`: the values of the well-typed literals whose values are in `d`'s space. `XsdInterp.IsRDFS` SHALL add to `IsRDFS` the same, and `I(d) ∈ ICEXT(I(rdfs:Datatype))` for each `d ∈ ds` (RDF 1.2 Semantics §8, §9).

#### Scenario: An integer is a decimal
- **WHEN** `"1"^^xsd:integer` is interpreted in an RDF `XsdInterp [integer, decimal]`
- **THEN** its value is in `ICEXT(I(xsd:integer))` and in `ICEXT(I(xsd:decimal))`

#### Scenario: Recognized datatypes are rdfs Datatypes
- **WHEN** any RDFS `XsdInterp [boolean]` is given
- **THEN** `xsd:boolean rdf:type rdfs:Datatype` is true in it

### Requirement: Entailment over recognized datatypes
The library SHALL define `DEntailsOver ds`, `RDFEntailsOver ds` and `RDFSEntailsOver ds` over `XsdInterp ds`. It SHALL prove that each existing relation implies its `Over` form, that each `Over` form is monotone in `ds`, and that RDF implies RDFS over the same `ds`. Every existing theorem SHALL keep its statement.

#### Scenario: Base entailment carries over
- **WHEN** `g.RDFSEntails h` is given
- **THEN** `RDFSEntails.over` gives `g.RDFSEntailsOver ds h` for every `ds`

#### Scenario: More datatypes entail more
- **WHEN** `g.RDFSEntailsOver [integer] h` is given
- **THEN** `RDFSEntailsOver.mono` gives `g.RDFSEntailsOver [integer, decimal] h`

### Requirement: Value normalization
`Graph.vnorm ds` SHALL replace every literal, inside triple terms at any depth, by `Literal.vcanon ds` of it. `XsdInterp.satisfies_vnorm` SHALL prove `I.Satisfies (g.vnorm ds) ↔ I.Satisfies g` for every `I : XsdInterp ds`, with no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

#### Scenario: Normalization reaches triple terms
- **WHEN** `:a1 :p1 <<( :a :b "042"^^xsd:integer )>>` is normalized over `[integer]`
- **THEN** it becomes `:a1 :p1 <<( :a :b "42"^^xsd:integer )>>`

#### Scenario: Unrecognized datatypes are not equated
- **WHEN** `{ex:a ex:p "1"^^xsd:int . ex:a ex:p "01"^^xsd:int}` is normalized over all five datatypes
- **THEN** both triples are kept as they are, and the graph still has two triples

#### Scenario: Normalization preserves satisfaction
- **WHEN** the axioms of `XsdInterp.satisfies_vnorm` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

### Requirement: XSD semantics is not vacuous
The test suite SHALL show with kernel proofs, without `native_decide`, that an RDFS `XsdInterp` over all five datatypes exists and satisfies a graph with literals of each, that `"1"^^xsd:integer` and `"2"^^xsd:integer` denote different elements in it, and that `{ex:a ex:p "1"^^xsd:integer}` does not RDFS-entail `{ex:a ex:p "2"^^xsd:integer}` over them.

#### Scenario: An XSD model exists
- **WHEN** the graph `ex:a ex:age "42"^^xsd:integer . ex:a ex:ok "true"^^xsd:boolean . ex:a ex:at "2026-01-01T00:00:00Z"^^xsd:dateTime .` is given
- **THEN** an RDFS `XsdInterp` over the five datatypes satisfies it

#### Scenario: Different values are not entailed
- **WHEN** `{ex:a ex:p "1"^^xsd:integer}` and `{ex:a ex:p "2"^^xsd:integer}` are given
- **THEN** a kernel proof shows the first does not `RDFSEntailsOver` the second over the five datatypes

#### Scenario: Ill-typed strings do not empty the class
- **WHEN** the RDFS `XsdInterp` over the five datatypes is applied to `"a\u0000b"^^xsd:string`
- **THEN** `IL` is undefined on it, and the model is still an `XsdInterp`, also with the `DInterp.strVal_lex` field of `tighten-lexical-checks`, so entailment over a `ds` containing `string` is not vacuous

#### Scenario: The base small model is unchanged
- **WHEN** the small-model family is instantiated with `ds = []`
- **THEN** it is definitionally the model of `Tests/Semantics/SmallModel.lean` before this change, and every existing model theorem keeps its statement
