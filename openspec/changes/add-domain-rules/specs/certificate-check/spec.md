## MODIFIED Requirements

### Requirement: Envelope verification
With an envelope, `leanrdf-check` SHALL recompute the data and query digests and `Regime.digest` before checking, and require the envelope's `regime` to equal the regime in use. A mismatch SHALL be exit `2` with `envelope: graph digest mismatch`, `query digest mismatch`, `rules digest mismatch` or `regime mismatch`. Envelope `axioms` SHALL match the `--axioms` rules. `--emit-envelope OUT` SHALL write the accepted certificate as version 2. Version 1 SHALL be checked and reported unbound.

#### Scenario: A bound certificate is accepted
- **WHEN** a version-2 certificate written by `leanrdf-demo` is checked against the same data with the triples reordered and blank nodes renamed
- **THEN** it is accepted, and the JSON verdict carries the same `graph` digest as the envelope

#### Scenario: A certificate checked against other data is rejected
- **WHEN** the same certificate is checked against data with one unrelated triple added
- **THEN** it is rejected with `envelope: graph digest mismatch` and exit `2`, although the proof DAG alone would pass

#### Scenario: Version 1 is upgraded
- **WHEN** a version-1 certificate is checked with `--emit-envelope out.json`
- **THEN** the verdict says the input was unbound, and `out.json` is a version-2 certificate that passes envelope verification

#### Scenario: A 0.7.0 OWL certificate is re-bound
- **WHEN** a version-2 `owl` certificate written by 0.7.0 is checked
- **THEN** it is rejected with `envelope: rules digest mismatch`, its nodes alone are accepted, and `--emit-envelope` writes a certificate that passes

#### Scenario: Axioms must match
- **WHEN** a certificate whose envelope carries axioms is checked without `--axioms`, or with rules of another digest
- **THEN** it is rejected with exit `2`
