## ADDED Requirements

### Requirement: Decision explanations
`leanrdf-decide --explain` SHALL, for a `proven` or `inconsistent` verdict, check the certificate with the checker of `leanrdf-check` for the regime (and the domain rules), minimize it, check the minimization again, and add its explanation as `leanrdf-check --explain` does; for `refuted`, the ground query triples the countermodel makes false. If the checker rejected the certificate, the explanation SHALL be none. Without `--explain` the output SHALL be unchanged.

#### Scenario: Decide explains its certificate
- **WHEN** `ex:ada rdf:type ex:Agent` is decided over the subclass chain with `--explain`
- **THEN** the verdict is `proven` and the explanation shows the 9 steps of the derivation
