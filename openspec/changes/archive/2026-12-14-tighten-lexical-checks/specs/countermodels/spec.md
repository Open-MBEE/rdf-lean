## MODIFIED Requirements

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
