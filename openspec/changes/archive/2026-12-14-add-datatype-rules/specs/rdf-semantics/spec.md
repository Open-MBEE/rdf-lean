## MODIFIED Requirements

### Requirement: RDF 1.2 semantics conformance
`lake test` in `leanrdf-elpi` SHALL run the W3C RDF 1.2 `rdf-semantics` suite with each test's recognized datatypes `ds`. A positive test SHALL pass only on a certificate the checker accepts under its regime, over `ds` when non-empty. A test with result `false` SHALL pass only on an accepted clash certificate over `ds`. A negative test SHALL be reported "not derived", never "not entailed", without a countermodel. Tests needing `rdf:JSON` or `RDFS-Plus` SHALL be listed with reasons.

#### Scenario: Positive tests are certified
- **WHEN** the positive tests of the simple, RDF and RDFS regimes run
- **THEN** each produces a certificate that the checker accepts under its regime's rules

#### Scenario: Triple terms are not asserted
- **WHEN** `triple-term-not-asserted` runs
- **THEN** its result is not derived, and a kernel countermodel shows the non-entailment

#### Scenario: Propositions are certified
- **WHEN** `triple-terms-propositions` and `reifies-range` run
- **THEN** both are certified under RDFS

#### Scenario: Skipped tests are listed with reasons
- **WHEN** the suite runs
- **THEN** the only tests not run are those in the expected-not-run file, each with its reason

#### Scenario: Literals in triple terms are transparent
- **WHEN** `opaque-literal` runs
- **THEN** a certificate for `canonical-literal.ttl` from `non-canonical-literal.ttl` is accepted by `checkQueryOver [integer] simpleRules`, which proves D-entailment over `{xsd:integer}`

#### Scenario: A malformed literal is inconsistent
- **WHEN** `malformed-literal` runs
- **THEN** a clash certificate using `d-clash-o` is accepted under `rdfRulesOver [integer]`, which proves that no RDF `XsdInterp [integer]` satisfies the graph

#### Scenario: Only the rdf:JSON tests are skipped
- **WHEN** the expected-not-run file is read
- **THEN** it lists exactly the seven `json-*` tests, each with a reason that names a section of `tg.md/simplifications.md`
