## ADDED Requirements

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
