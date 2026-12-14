## ADDED Requirements

### Requirement: IRI conformance
`Rfc3987.isAbsoluteIri : String → Bool` SHALL recognize the `IRI` production of RFC 3987 §2.2: a scheme, `:`, `ihier-part`, an optional `iquery` and an optional `ifragment`, with `pct-encoded` triplets and the `ucschar` and `iprivate` ranges. It SHALL be tested, not proven. The `IRI` type SHALL stay an unvalidated string.

#### Scenario: Valid IRIs are accepted
- **WHEN** `http://example.org/a?b#c`, `urn:isbn:0451450523`, `http://[::1]:80/`, `scheme:!$%25&'()*+,-./0123456789:/@~?#` and `http://例え.テスト/パス` are checked
- **THEN** each is accepted

#### Scenario: Invalid IRIs are rejected
- **WHEN** `http://example.org/a b`, `http://example.org/%zz`, `1http://x`, `http://[::1/` and `http://example.org/a#b#c` are checked
- **THEN** each is rejected

### Requirement: Language tag conformance
`Bcp47.WellFormed` SHALL transcribe the `Language-Tag` production of BCP 47 §2.1 (`langtag`, `privateuse`, `grandfathered`), compared case-insensitively. `Bcp47.isWellFormed` SHALL decide it, and `Bcp47.isWellFormed_iff` SHALL prove `Bcp47.isWellFormed s = true ↔ Bcp47.WellFormed s`, using no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

#### Scenario: Well-formed tags are accepted
- **WHEN** `en`, `en-US`, `zh-Hant-TW`, `sl-rozaj-biske`, `de-CH-1901`, `en-a-bbb-x-a-ccc`, `x-whatever` and `i-klingon` are checked
- **THEN** each is accepted

#### Scenario: Malformed tags are rejected
- **WHEN** `en-a-b`, `en--US`, `abcdefghi`, `en-x`, `123` and `en-US-` are checked
- **THEN** each is rejected

#### Scenario: The decider agrees with the grammar
- **WHEN** the axioms of `Bcp47.isWellFormed_iff` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`
