## ADDED Requirements

### Requirement: Minimize option
`leanrdf-check --minimize` SHALL, after the checker accepts a certificate, minimize it for the query the checker reads, check the result again and report the sizes before and after (`minimized` in JSON). `--out FILE` SHALL write it; `--emit-envelope OUT` SHALL write it with a fresh envelope. `--out` without `--minimize`, and `--minimize` with `--statements` or a countermodel, SHALL exit 3. Without these options the output SHALL be unchanged.

#### Scenario: Padded nodes are removed
- **WHEN** a certificate with 12 nodes, 3 of them used by no goal, is checked with `--minimize`
- **THEN** the verdict is `proven` and the report gives 12 → 9 nodes

#### Scenario: A large certificate is cut to one answer
- **WHEN** a version-1 copy of the 84-node certificate `leanrdf-decide` wrote for 24 query triples is checked against one of them with `--minimize --emit-envelope OUT`
- **THEN** the report gives 84 → 9 nodes, and `OUT` is accepted for that query with a verified envelope

#### Scenario: A clash certificate is minimized
- **WHEN** a clash certificate of the corpus is checked with `--minimize --json`
- **THEN** the verdict is `inconsistent` and `minimized.after` is at most `minimized.before`

#### Scenario: Out needs minimize
- **WHEN** `--out` is given without `--minimize`
- **THEN** the command exits 3

### Requirement: Explain option
`leanrdf-check --explain` SHALL, for an accepted certificate, minimize and re-check it as `--minimize` does and print the explanation of the result: per goal or clash premise a tree of steps (fact, rule with premises, or assumed domain rule), shared steps named once, and the domain rules used; with `--json`, the field `explanation`. For a countermodel it SHALL list the ground query triples false in the model; for a rejected certificate, none.

#### Scenario: A subclass chain is explained
- **WHEN** the certificate of `ex:ada rdf:type ex:Agent` over a four-step subclass chain is checked with `--explain`
- **THEN** the output is the verdict followed by a tree of 9 steps under the goal, facts as facts of the data and `rdfs9`/`rdfs11` steps with their premises

#### Scenario: Domain rules are named as assumptions
- **WHEN** the NDA certificate is checked with `--axioms rules.n3 --explain`
- **THEN** the steps by `nda-holder` and `nda-holder-reads-design-docs` are marked as assumed domain rules, and the assumptions list both

#### Scenario: A refutation is explained by its model
- **WHEN** Dave's countermodel is checked with `--axioms rules.n3 --explain`
- **THEN** the explanation lists `ex:dave ex:mayRead ex:spec42` as false in the model

#### Scenario: A rejected certificate explains nothing
- **WHEN** a tampered certificate is checked with `--explain`
- **THEN** it exits 2 and the explanation is none (`null` in JSON)

### Requirement: Explanation example
`examples/explanations/` SHALL hold a subclass-chain certificate with padded and tampered copies, an 84-node certificate from `leanrdf-decide`, and a README. `scripts/examples.sh explanations` SHALL run the explanations (text, JSON, domain rules, refutation), the minimizations, the tampered check and `leanrdf-decide --explain`, and compare each output with its recorded copy.

#### Scenario: The example is checked in CI
- **WHEN** `scripts/examples.sh explanations` runs in the `decide` CI job
- **THEN** every output matches its recorded copy
