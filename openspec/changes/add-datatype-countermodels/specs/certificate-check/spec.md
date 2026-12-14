## MODIFIED Requirements

### Requirement: Recognized datatypes option
`leanrdf-check --datatypes LIST` SHALL take a comma-separated list of the IRIs of the five `DType`s (`xsd:integer`, …) and, under `simple`, `rdf` or `rdfs`, check a certificate with `checkQueryOver`, a clash certificate with the regime's clash rules, and a countermodel with `checkCountermodelOver` over that list. The envelope SHALL bind the regime `<regime>+<ds>` and the digest of the `Over` rule list. The verdict SHALL name the `Over` theorem and the datatypes. Other names SHALL exit 3.

#### Scenario: A value certificate is proven over its datatypes
- **WHEN** `leanrdf-check --rules simple --datatypes xsd:integer` checks the `opaque-literal` data, query and certificate
- **THEN** it prints `Verdict: PROVEN`, names `checkQueryOver_sound_d` and `xsd:integer`, and with `--json` gives them in `theorem` and `datatypes`, and exits 0

#### Scenario: A malformed literal is inconsistent over its datatypes
- **WHEN** `leanrdf-check --rules rdf --datatypes xsd:integer` checks the `malformed-literal` data and its clash certificate
- **THEN** it prints `Verdict: INCONSISTENT`, names `checkClash_sound_over_rdf` and `xsd:integer`, and exits 4

#### Scenario: A countermodel is refuted over its datatypes
- **WHEN** `leanrdf-check --rules rdf --datatypes xsd:integer` checks a countermodel for `{ex:a ex:p "1"^^xsd:integer}` and the query `{ex:a ex:p "2"^^xsd:integer}`
- **THEN** it prints `Verdict: REFUTED`, names `checkCountermodelOver_sound_rdf`, and its note says the refutation is relative to D₀ and `xsd:integer`

#### Scenario: Without the option nothing changes
- **WHEN** the certificate corpus of `Certificate corpus` is checked without `--datatypes`
- **THEN** every verdict and exit code is the same as before this change

#### Scenario: Base and Over envelopes are not interchangeable
- **WHEN** a recorded `rdfs` certificate is checked with `--datatypes xsd:integer`, and a certificate written with `--rules rdf --datatypes xsd:integer --emit-envelope` is checked without `--datatypes`
- **THEN** both are rejected with `envelope: regime mismatch` and exit 2

#### Scenario: An unknown datatype or regime is an input error
- **WHEN** `--datatypes xsd:double` is given, or `--datatypes xsd:integer` with `--rules owl`
- **THEN** `leanrdf-check` exits 3 and names the datatype or the regime
