## MODIFIED Requirements

### Requirement: D-interpretations
The library SHALL define D-interpretations for `D = {rdf:langString, rdf:dirLangString, xsd:string}` (RDF 1.2 Semantics §7.1): a language-tagged literal denotes the pair of its lexical form and lowercased tag; a directional one the triple of lexical form, lowercased tag and direction; an `xsd:string` literal the value of `strVal`, which SHALL be defined exactly on the lexical space (`strVal_lex`, `strVal_lex_some`). Values SHALL be abstract, injective fields.

#### Scenario: xsd string literals denote their string value
- **WHEN** two `xsd:string` literals denote the same value
- **THEN** their lexical forms are equal

#### Scenario: Language-tagged literals always denote
- **WHEN** any language-tagged literal is interpreted
- **THEN** `IL` is defined on it

#### Scenario: Directional literals always denote
- **WHEN** any directional language-tagged literal is interpreted
- **THEN** `IL` is defined on it

#### Scenario: Base direction distinguishes values
- **WHEN** `"a"@en--ltr` and `"a"@en--rtl` are interpreted
- **THEN** their values differ, and `"a"@EN--ltr` has the same value as `"a"@en--ltr`

#### Scenario: Ill-typed strings have no value
- **WHEN** `"a\u0000b"^^xsd:string` is interpreted in any D-interpretation
- **THEN** `IL` is undefined on it, and `DInterp.isWellTyped` proves `IsWellTyped` for every D-interpretation

#### Scenario: Well-typed strings always denote
- **WHEN** `"ab"^^xsd:string` or `""^^xsd:string` is interpreted in any D-interpretation
- **THEN** `IL` is defined on it, by `strVal_lex_some`, so no D-interpretation has `strVal ≡ none` and every RDF interpretation puts a value in the class `xsd:string`
