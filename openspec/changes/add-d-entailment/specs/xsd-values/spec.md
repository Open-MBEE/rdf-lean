## ADDED Requirements

### Requirement: Recognized datatypes and their values
`Xsd.DType` SHALL enumerate `string`, `integer`, `decimal`, `boolean` and `dateTime`, each with its IRI. `Literal.dvalue?` SHALL match the datatype IRI against these five first and only then apply the lexical mapping `Literal.value?` uses for that IRI, giving `str`, `num` (a `Rat`, shared by integers and decimals), `bool` or `dateTime`; every other datatype, derived integer types included, SHALL give `none`. `DValue.InSpace v d` SHALL hold when some lexical form of `d` maps to `v`.

#### Scenario: Integers and decimals share values
- **WHEN** `"1"^^xsd:integer`, `"01"^^xsd:integer` and `"1.0"^^xsd:decimal` are mapped by `dvalue?`
- **THEN** all three give `num 1`, and `num 1` is in the value spaces of `integer` and `decimal`

#### Scenario: Unrecognized and ill-typed literals have no value
- **WHEN** `"1.5E0"^^xsd:double`, `"c"^^xsd:integer`, `"a\u0000b"^^xsd:string` and `"x"@en` are mapped by `dvalue?`
- **THEN** each gives `none`

#### Scenario: Derived integer types are not recognized
- **WHEN** `"1"^^xsd:int` and `"01"^^xsd:long` are mapped by `dvalue?`, although `Literal.value?` gives both an integer value
- **THEN** both give `none`

#### Scenario: A non-integer is not in the integer space
- **WHEN** `InSpace (num (3/2)) integer` and `InSpace (num (3/2)) decimal` are decided
- **THEN** the first is false and the second true

### Requirement: Ill-typed strings have no value
`Literal.dvalue?` SHALL give `none` for an `xsd:string` literal whose lexical form fails `Xsd.isStringLexical`, although `Literal.value?` gives every string a value.

#### Scenario: A string with U+0000 has no value
- **WHEN** `"a\u0000b"^^xsd:string` is mapped by `dvalue?`
- **THEN** it gives `none`, while `"ab"^^xsd:string` gives `str "ab"`

### Requirement: Canonical literals of values
`Literal.vcanon ds l` SHALL be the canonical literal of the value of `l` when the datatype of `l` is in `ds` and `l` is well-typed, and `l` otherwise. `Literal.dvalue?_vcanon` and `Literal.vcanon_eq_iff` SHALL prove that `vcanon` keeps the value and identifies exactly the literals with equal values. `DateTime.parse_canonical` SHALL prove the `dateTime` round trip; the canonical `dateTime` keeps its timezone (XSD 1.1 `dateTimeCanonicalMap`).

#### Scenario: Non-canonical forms are normalized
- **WHEN** `vcanon [integer, decimal]` is applied to `"042"^^xsd:integer`, `"1.0"^^xsd:decimal` and `"2026-01-01T24:00:00Z"^^xsd:dateTime`
- **THEN** it gives `"42"^^xsd:integer`, `"1"^^xsd:integer` and the third literal unchanged, since `dateTime` is not in `ds`

#### Scenario: Equal values give equal canonical literals
- **WHEN** `vcanon [dateTime]` is applied to `"2026-01-01T24:00:00Z"^^xsd:dateTime` and `"2026-01-02T00:00:00Z"^^xsd:dateTime`
- **THEN** both give the same literal

#### Scenario: Unrecognized literals are left alone
- **WHEN** `vcanon [integer, decimal, string, boolean, dateTime]` is applied to `"01"^^xsd:int`
- **THEN** it gives `"01"^^xsd:int` unchanged

#### Scenario: Round-trip theorems are axiom-clean
- **WHEN** the axioms of `Literal.dvalue?_vcanon`, `Literal.vcanon_eq_iff` and `DateTime.parse_canonical` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`
