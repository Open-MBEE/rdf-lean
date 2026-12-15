# certificate-check Specification

## Purpose
TBD - created by archiving change add-certificate-check. Update Purpose after archive.

## Requirements

### Requirement: Regimes
The `leanrdf-check` package SHALL define the regimes `simple`, `rdf`, `rdfs`, `owl` and `el`, each with a name, a static rule list, a rule list for data `g` (`Regime.rulesFor`: `owlRulesFor g` for `owl`, `owlELRulesFor g` for `el`, the static list otherwise), an entailment and a theorem name. Names SHALL be read case-sensitively; an unknown name SHALL be an input error.

#### Scenario: Regime names round-trip
- **WHEN** each of the five regimes is printed by name and read back
- **THEN** it reads back to itself, and `RDFS` and `owl2` are rejected

#### Scenario: Each regime names its theorem
- **WHEN** the theorem name of each regime is asked for
- **THEN** `simple`, `rdf` and `rdfs` name `checkQuery_sound_simple`, `checkQuery_sound_rdf` and `checkQuery_sound`, and `owl` and `el` name `Derives.owlFor_sound_graph` and `Derives.elFor_sound_graph`

#### Scenario: Only OWL rule lists depend on the data
- **WHEN** `Regime.rulesFor r g` is computed for a graph with an intersection of four classes
- **THEN** it equals `r.rules` for `simple`, `rdf` and `rdfs`, and contains `cls-int1-4` for `owl` and `el-int-i-4` for `el`

### Requirement: Regime checker soundness
`checkRegime r g q c` SHALL run the verified checker for `r.rulesFor g`, and for `simple` SHALL also require every query triple to be well-formed. `checkRegime_sound` SHALL prove that `checkRegime r g q c = .ok ()` implies `r.Entails g q`. The theorem SHALL use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

#### Scenario: An accepted RDFS certificate gives RDFS entailment
- **WHEN** `checkRegime .rdfs` accepts the recorded certificate of `_:pet rdf:type ex:Mammal`
- **THEN** a Lean theorem `g.RDFSEntails q` is obtained from `checkRegime_sound`

#### Scenario: An accepted OWL certificate gives OWL entailment
- **WHEN** `checkRegime .owl` accepts a certificate that uses `prp-trp`
- **THEN** a Lean theorem `g.OWLEntails q` is obtained from `checkRegime_sound`

#### Scenario: An accepted list-rule certificate gives OWL entailment
- **WHEN** `checkRegime .owl` accepts a certificate that uses `cls-uni-3-2`
- **THEN** a Lean theorem `g.OWLEntails q` is obtained from `checkRegime_sound`

#### Scenario: The regime theorem is axiom-clean
- **WHEN** the axioms of `checkRegime_sound` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: A certificate is checked only under its regime
- **WHEN** a certificate that uses `rdfs9` is checked under `simple`
- **THEN** it is rejected with the reason `unknown rule rdfs9`

### Requirement: Certificate check command
`leanrdf-check --data DATA --query QUERY --cert CERT [--rules REGIME] [--json]` SHALL read data and query as N-Triples, or as Turtle when the file name ends in `.ttl`, and the certificate as certificate JSON. It SHALL check the certificate under the regime, `rdfs` by default, with `checkRegime`, and SHALL NOT search for derivations. On acceptance it SHALL print `Verdict: PROVEN`, the regime, the theorem name and the query instance, and exit `0`. On rejection it SHALL print `Verdict: CERTIFICATE REJECTED` with the checker's reason and exit `2`. Unreadable, unparsable or missing input, or bad arguments, SHALL exit `3` with a message naming the file.

#### Scenario: A demo certificate is accepted
- **WHEN** `leanrdf-check` checks the certificate `leanrdf-demo` wrote for `examples/pets.nt` and `examples/query-mammal-owner.nt`
- **THEN** it prints `Verdict: PROVEN`, names `checkQuery_sound` and exits `0`

#### Scenario: A tampered certificate is rejected
- **WHEN** the same certificate is checked with one premise id changed, with a fact not in the data, or against a data file without one of its facts
- **THEN** it prints `Verdict: CERTIFICATE REJECTED` with the reason and exits `2`

#### Scenario: Bad input exits 3
- **WHEN** the certificate file is missing, is not JSON, or has version 7, or `--rules` names no regime
- **THEN** the command exits `3` and names the problem

### Requirement: JSON verdict
With `--json`, `leanrdf-check` SHALL write exactly one JSON object to standard output: `verdict` (one of `proven`, `refuted`, `unknown`, `inconsistent`, `rejected`, `input-error`), `exit` (the exit code), `regime`, `theorem` (on `proven`), `nodes` and `goals` (when a certificate was read), `mapping` (blank node to term, in N-Triples syntax) and `reason` (on `rejected` and `input-error`). The exit code SHALL be the same as without `--json`.

#### Scenario: A proven verdict as JSON
- **WHEN** the demo certificate is checked with `--json`
- **THEN** the output parses as JSON with `verdict` `proven`, `exit` 0, `regime` `rdfs`, `theorem` `checkQuery_sound` and the mapping of `_:owner` and `_:pet`

#### Scenario: A rejected verdict as JSON
- **WHEN** a tampered certificate is checked with `--json`
- **THEN** the output has `verdict` `rejected`, `exit` 2 and a non-empty `reason`

### Requirement: Certificate corpus
`check/CheckTests/data/` SHALL hold, for each regime, at least one accepted certificate with its data and query and at least one tampered variant, and the test driver SHALL check every one through the command line and expect the recorded exit code. The RDFS certificates SHALL be the ones `leanrdf-demo` writes for its examples.

#### Scenario: The corpus passes
- **WHEN** the `leanrdf-check` test driver runs
- **THEN** every corpus entry gives its recorded exit code, and the count of entries per regime is printed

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

### Requirement: Clash certificate checking
With `--rules owl`, `el` or `rdfs` and a certificate with a `clash` member, `leanrdf-check` SHALL run `checkClash` with `r.rulesFor g` and the regime's clash rules for `g`, verify the envelope, and name `checkClash_sound_owlFor`, `checkClash_sound_elFor` or `checkClash_sound_rdfs`. Accepted SHALL exit 4 (`inconsistent`), rejected exit 2 (`rejected`). A clash certificate with `--query` SHALL exit 3.

#### Scenario: A clash certificate is verified
- **WHEN** `leanrdf-check --data cats.nt --rules owl --cert clash.json` runs on the cat-and-dog graph and the certificate written by `leanrdf-demo --profile owl --cert clash.json`
- **THEN** it prints `INCONSISTENT`, names `checkClash_sound_owlFor`, and exits 4

#### Scenario: A tampered clash certificate is rejected
- **WHEN** the same certificate is checked after its `clash` premises are reordered
- **THEN** `leanrdf-check` exits 2 with verdict `rejected`

#### Scenario: JSON verdict for a clash
- **WHEN** the verified clash certificate is checked with `--json`
- **THEN** the output has `"verdict": "inconsistent"`, `"exit": 4` and `"theorem": "checkClash_sound_owlFor"`

#### Scenario: A list clash is verified
- **WHEN** `leanrdf-check --rules owl` checks a clash certificate that uses `prp-adp-2-1-2` on `owl:AllDisjointProperties` with members `(ex:p ex:q)` and `ex:a ex:p ex:b . ex:a ex:q ex:b`
- **THEN** it exits 4 and names `checkClash_sound_owlFor`

### Requirement: Countermodel input
`leanrdf-check` SHALL accept a countermodel with `--countermodel FILE` (or a version-2 envelope whose payload kind is `countermodel`), together with the data, the query and the regime (`simple`, `rdf` or `rdfs`). It SHALL check the countermodel with `checkCountermodel`. When the checker accepts, it SHALL print "REFUTED", the regime, the recognized datatypes and the theorem name (`checkCountermodel_sound_simple`, `_rdf` or `_rdfs`), and exit `5`. When the checker rejects or the step budget is exhausted, it SHALL exit `2`. With `--json` the verdict SHALL be `refuted`, with `"datatypes"` and `"theorem"` fields. `--rules owl` and `--rules el` SHALL be input errors (exit `3`) for countermodels.

#### Scenario: An accepted countermodel exits 5
- **WHEN** `leanrdf-check` is given the pet ontology, the query `ex:tom rdf:type ex:Dog`, `--rules rdfs` and the countermodel the finder wrote
- **THEN** it prints "REFUTED" with the regime, the datatypes and `checkCountermodel_sound_rdfs`, and exits `5`

#### Scenario: A forged countermodel exits 2
- **WHEN** the same countermodel is edited so that its `IEXT` table makes the query true
- **THEN** `leanrdf-check` exits `2` and reports the satisfying assignment

#### Scenario: OWL countermodels are an input error
- **WHEN** a countermodel is given with `--rules owl`
- **THEN** `leanrdf-check` exits `3`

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

### Requirement: Full OWL entailment from OWL verdicts
`checkRegime_owl_full` SHALL prove that an accepted certificate under `owl` or `el` gives `g.OWLFullEntails q`, and `checkRegimeClash_owl_full` that an accepted clash certificate under `owl` or `el` gives that no `DInterp` satisfying `IsOWLFull` satisfies `g`. Both SHALL be axiom-clean. Verdicts, exit codes and theorem names SHALL NOT change.

#### Scenario: An OWL certificate gives full-condition entailment
- **WHEN** `checkRegime .owl` accepts a certificate that uses `prp-trp`
- **THEN** a Lean theorem `g.OWLFullEntails q` is obtained from `checkRegime_owl_full`

#### Scenario: An OWL clash gives full-condition inconsistency
- **WHEN** `checkRegimeClash .owl` accepts the cat-and-dog clash certificate
- **THEN** `¬ ∃ I : DInterp, I.IsOWLFull ∧ I.Satisfies g` is obtained from `checkRegimeClash_owl_full`

#### Scenario: The lifted theorems are axiom-clean
- **WHEN** the axioms of `checkRegime_owl_full` and `checkRegimeClash_owl_full` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

### Requirement: Rules digest of a rule system
`rulesDigestWith rs ts caps` SHALL hash the rendering of the static rules `rs`, then one line per list template of `ts`, then the caps; with no template it SHALL equal `rulesDigest rs`. `Regime.digest r` SHALL be `rulesDigestWith` of the regime's static rules, templates and caps, and SHALL NOT depend on the data graph.

#### Scenario: RDFS digests do not change
- **WHEN** `Regime.digest` is computed for `simple`, `rdf` and `rdfs`
- **THEN** each equals `rulesDigest` of the regime's rule list, as before this change

#### Scenario: The OWL digest is the same for every graph
- **WHEN** two certificates under `owl` are written for graphs with different list lengths
- **THEN** their envelopes carry the same `rules.digest`

#### Scenario: A template change changes the digest
- **WHEN** one pattern of one template, or a cap, is changed in a test copy of the `owl` rule system
- **THEN** its digest differs from `Regime.digest .owl`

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
