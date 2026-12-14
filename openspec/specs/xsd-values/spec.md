# xsd-values Specification

## Purpose
TBD - created by archiving change add-xsd-values. Update Purpose after archive.

## Requirements

### Requirement: Lexical-to-value mapping
`Literal.value?` SHALL map a literal of `xsd:string`, `xsd:boolean`, `xsd:integer` or one of its derived types, `xsd:decimal`, `xsd:double`, `xsd:float` or `xsd:dateTime` to its value by XML Schema 1.1 Part 2, and SHALL return `none` for a lexical form outside the datatype's lexical space, for a derived integer type out of range, and for any other datatype.

#### Scenario: Equal values from different lexical forms
- **WHEN** `"01"^^xsd:integer`, `"+1"^^xsd:integer` and `"1"^^xsd:integer` are mapped
- **THEN** all three give the integer value 1

#### Scenario: Ill-typed literals have no value
- **WHEN** `"abc"^^xsd:integer`, `"300"^^xsd:byte` and `"1.5"^^xsd:integer` are mapped
- **THEN** each gives `none`

#### Scenario: Special doubles
- **WHEN** `"INF"^^xsd:double`, `"-INF"^^xsd:double` and `"1.5e3"^^xsd:double` are mapped
- **THEN** they give positive infinity, negative infinity and 1500.0

### Requirement: Canonical forms
`XsdValue.canonical?` SHALL give the canonical lexical form of a value, and for integer, decimal and boolean values it SHALL be proven that parsing the canonical form gives back the same value.

#### Scenario: Canonical decimal
- **WHEN** `"01.50"^^xsd:decimal` is mapped and its canonical form taken
- **THEN** the form is `1.5`

#### Scenario: Round-trip theorems
- **WHEN** the `Xsd` modules are built
- **THEN** `parseInteger_canonical`, `parseDecimal_canonical` and `parseBoolean_canonical` are theorems with no `sorry`

### Requirement: Value comparison
`XsdValue.compare?` SHALL compare values with SPARQL numeric promotion (integer, decimal, float, double), compare strings and booleans within their type, and return `none` for incomparable pairs. On integers and on decimals it SHALL be proven to agree with the order of `Int` and `Rat`.

#### Scenario: Promotion
- **WHEN** `"2"^^xsd:integer` is compared with `"1.5"^^xsd:decimal` and with `"2.0E0"^^xsd:double`
- **THEN** the results are `greater` and `equal`

#### Scenario: Incomparable values
- **WHEN** a string is compared with an integer, or `NaN` with anything
- **THEN** the result is `none`

#### Scenario: Comparison theorems
- **WHEN** the `Xsd` modules are built
- **THEN** `compare_integer_iff` and `compare_decimal_iff` relate `compare?` to `<` and `=` on `Int` and `Rat`, with no `sorry`

### Requirement: dateTime comparison
`dateTime` values SHALL be compared on the UTC timeline. A pair where exactly one value has a timezone SHALL be compared by the XSD 1.1 rule and give `none` when the order depends on the missing timezone.

#### Scenario: Timezones normalize
- **WHEN** `2026-01-01T10:00:00+02:00` is compared with `2026-01-01T08:00:00Z`
- **THEN** the result is `equal`

#### Scenario: Indeterminate order
- **WHEN** `2026-01-01T10:00:00` is compared with `2026-01-01T10:00:00Z`
- **THEN** the result is `none`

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

### Requirement: Semantic value order
`DValue.Lt` SHALL order values within a kind: numbers as `Rat`, booleans with `false < true`, strings by code point, and `dateTime` values on the UTC timeline when their order is determinate. `DValue.compare?` SHALL decide it, and `DValue.compare?_spec` SHALL prove agreement, returning `none` for incomparable pairs.

#### Scenario: Numbers compare across integer and decimal
- **WHEN** `num 2` from `"2"^^xsd:integer` is compared with `num (3/2)` from `"1.5"^^xsd:decimal`
- **THEN** `compare?` gives `gt` and `DValue.Lt (num (3/2)) (num 2)` holds

#### Scenario: Indeterminate dateTime pairs are incomparable
- **WHEN** the values of `"2026-01-01T10:00:00"` and `"2026-01-01T10:00:00Z"` are compared
- **THEN** `compare?` gives `none`, and neither is `Lt` the other

#### Scenario: Values of different kinds are incomparable
- **WHEN** `num 1` is compared with `bool true`
- **THEN** `compare?` gives `none`

#### Scenario: Order theorems are axiom-clean
- **WHEN** the axioms of `DValue.compare?_spec` and `DateTime.compare?_spec` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`
