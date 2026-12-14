## ADDED Requirements

### Requirement: Datalog cross-check of the corpus
`check/CheckTests/data/datalog.tsv` SHALL list every certificate of the corpus and of `examples/certificate-check/` with an expected outcome: `agree`, `reject` or `not-exportable: <reason>`. A `datalog` CI job SHALL export each one with `leanrdf-datalog`, run CertifyingDatalog at the commit pinned in `crosscheck/datalog/REV`, and fail on any outcome other than the expected one.

#### Scenario: An accepted certificate is accepted by CertifyingDatalog
- **WHEN** the `datalog` job runs on `pets-mammal-owner.json` with `pets.nt`
- **THEN** CertifyingDatalog accepts the export, and the row's expected outcome `agree` holds

#### Scenario: A fake fact is rejected by both checkers
- **WHEN** the `datalog` job runs on `owl-fake-fact.json` with `owl.nt`
- **THEN** CertifyingDatalog rejects the export, and the row's expected outcome `reject` holds

#### Scenario: Clash certificates are listed as not exportable
- **WHEN** `datalog.tsv` is read
- **THEN** `cats-clash.json` and `bad-string-clash.json` have the outcome `not-exportable: clash`, and the job does not run them

#### Scenario: A disagreement fails the job
- **WHEN** CertifyingDatalog rejects a certificate whose expected outcome is `agree`
- **THEN** the job fails and prints the certificate, the export and CertifyingDatalog's output
