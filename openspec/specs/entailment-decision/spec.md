# entailment-decision Specification

## Purpose

A decision procedure for simple, RDF and RDFS entailment in the fragment: saturation in Lean, then a certificate the verified checker accepts or a countermodel the verified model checker accepts, so every answer is a theorem.

## Requirements

### Requirement: Lean saturation
`saturate rules g` SHALL compute, in Lean and without Elpi, the closure of `g` under a rule list, with each triple's rule and premises, premises first. It SHALL be total, by fuel bounded by the cube of the size of the term universe. `saturate_sound` SHALL prove every triple derivable, `saturate_closed` that the closure is closed under every rule instance whose guards check, and `saturate_fixpoint` that the fuel suffices.

#### Scenario: The pet ontology saturates
- **WHEN** `saturate RDFS.rdfsRules` runs on the pet ontology of `elpi/examples/`
- **THEN** it returns a closure that contains `ex:tom rdf:type ex:Animal` and every triple of the Elpi closure of the same graph

#### Scenario: A cycle terminates
- **WHEN** `saturate RDFS.rdfsRules` runs on a 50-triple `rdfs:subClassOf` cycle
- **THEN** it returns, and the closure has all 2500 `rdfs:subClassOf` pairs of the cycle's classes

#### Scenario: Saturation theorems are axiom-clean
- **WHEN** the axioms of `saturate_sound`, `saturate_closed` and `saturate_fixpoint` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

### Requirement: Certificates from the closure
`findInstance q C` SHALL find an instance of `q` in a closure whenever one exists (`findInstance_none`). `certifyQuery` and `certifyClash` SHALL build certificates from the saturation trace. `certifyQuery_accepted` SHALL prove that `checkQuery` accepts the certificate of an instance, and `certifyClash_accepted` that `checkClash` accepts the certificate of a clash instance.

#### Scenario: A built certificate is accepted
- **WHEN** the query `_:x rdf:type ex:Animal` is certified from the closure of the pet ontology
- **THEN** `checkQuery RDFS.rdfsRules` accepts the certificate, with `_:x` mapped to an animal

#### Scenario: No instance means none exists
- **WHEN** `findInstance` returns nothing for a query over a closure
- **THEN** `findInstance_none` gives that no mapping of the query's blank nodes puts every query triple in the closure

### Requirement: Decision function
`decideEntailment r g q` for `r` in `simple`, `rdf` and `rdfs` SHALL return, in this order: `inconsistent` with a clash certificate (rdf and rdfs), `proven` with a query certificate, `refuted` with a presentation built from the closure of `g` and `seeds r q`, or `unknown` with a reason. Each piece of evidence SHALL be accepted by the existing checker before it is returned. `decideRDFS` SHALL be `decideEntailment .rdfs`.

#### Scenario: A missing type is refuted
- **WHEN** `decideRDFS` runs on the pet ontology and the query `ex:tom rdf:type ex:Dog`
- **THEN** it returns `refuted` with a presentation that `checkCountermodel .rdfs` accepts

#### Scenario: A derived type is proven
- **WHEN** `decideRDFS` runs on the pet ontology and the query `ex:tom rdf:type ex:Animal`
- **THEN** it returns `proven` with a certificate that `checkQuery RDFS.rdfsRules` accepts

#### Scenario: An ill-typed string is inconsistent
- **WHEN** `decideRDFS` runs on a graph with `ex:a ex:p "￿"^^xsd:string` and any query
- **THEN** it returns `inconsistent` with a certificate for `d-clash-string`

#### Scenario: An ill-typed string is inconsistent under RDF
- **WHEN** `decideEntailment .rdf` runs on a graph with `ex:a ex:p "a\u0000b"^^xsd:string` and any query
- **THEN** it returns `inconsistent` with a certificate for `d-clash-string` that `checkClash RDFS.rdfRules rdfsClashRules` accepts

#### Scenario: Seeds keep the container sort empty
- **WHEN** `decideRDFS` runs on `rdfs:member rdfs:subPropertyOf ex:p .` and the query `_:a ex:p _:b`
- **THEN** it returns `refuted`, and no triple of the presentation's table has the default `rdf:_n` sort as its property

### Requirement: Decision soundness
`decideEntailment_proven` SHALL prove `proven` implies `Entails r g q`, `decideEntailment_refuted` `refuted` implies `¬ Entails r g q`, and `decideEntailment_inconsistent` `inconsistent` implies `g` has no RDF or RDFS model, through `checkClash_sound_rdfs` and the new `checkClash_sound_rdf`; then `g` entails every query. The checkers' theorems SHALL keep their statements. All SHALL be axiom-clean.

#### Scenario: Soundness theorems are axiom-clean
- **WHEN** the axioms of `decideEntailment_proven`, `decideEntailment_refuted`, `decideEntailment_inconsistent`, `decideEntailment_inconsistent_entails` and `checkClash_sound_rdf` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: A refutation is a theorem about the example
- **WHEN** the pet ontology and `ex:tom rdf:type ex:Dog` are decided in a Lean test with `native_decide`
- **THEN** a theorem `¬ g.RDFSEntails q` is obtained through `decideEntailment_refuted`

### Requirement: Decidable fragment
`Fragment r g q` SHALL be the conjunction of the named conditions D1 to D11 of the design's fragment table, each decidable and each traced to the simplification or model feature that needs it. `fragment? r g q` SHALL decide it, with `fragment?_iff`, and report the first condition that fails.

#### Scenario: A triple term leaves the fragment
- **WHEN** `fragment? .rdfs` runs on a graph with `ex:r rdf:reifies <<( ex:s ex:p ex:o )>>`
- **THEN** it is `false` and the report names D2

#### Scenario: An unanchored blank node leaves the fragment
- **WHEN** `fragment? .rdfs` runs on the empty graph and the query `_:b rdf:type rdf:langString`
- **THEN** it is `false` and the report names D9, although the query is entailed (as is `_:b rdf:type xsd:string`, through `strVal_lex_some`)

#### Scenario: An ill-typed string leaves the simple fragment
- **WHEN** `fragment? .simple` runs on a graph with the literal `"a\u0000b"` (an ill-typed `xsd:string`)
- **THEN** it is `false` and the report names D10, while `fragment? .rdf` on the same input does not fail on D10

#### Scenario: The pet ontology is in the fragment
- **WHEN** `fragment? .rdfs` runs on the pet ontology and the query `ex:bob ex:hasPet _:x . _:x rdf:type ex:Animal .`
- **THEN** it is `true`

#### Scenario: Outside the fragment the procedure still runs
- **WHEN** `decideRDFS` runs on the pet ontology and the query `_:x rdf:type ex:Animal`, which fails D9
- **THEN** it returns `proven`, and the report says that the input is outside the fragment

### Requirement: Decision completeness
`decideEntailment_complete` SHALL prove that on the fragment `decideEntailment r g q` is never `unknown`. `entails_iff_proven` SHALL prove, for each of `simple`, `rdf` and `rdfs` on the fragment, that entailment holds exactly when the outcome is `proven` or `inconsistent`. The theorems SHALL use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

#### Scenario: Completeness theorems are axiom-clean
- **WHEN** the axioms of `decideEntailment_complete`, `entails_iff_proven`, `candidate_accepted` and `queryFails` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: Generated inputs in the fragment are decided
- **WHEN** 1000 generated pairs of a graph and a query, each with `fragment?` true, are decided under each of the three regimes
- **THEN** none gives `unknown`

### Requirement: Decision command line
`leanrdf-decide --data D --query Q [--rules simple|rdf|rdfs] [--json] [--evidence OUT.json] [--max-triples N] [--max-assignments N] [--axioms R]` SHALL run `decideEntailment` and exit with the existing verdict codes: 0 proven, 1 unknown, 3 input error, 4 inconsistent, 5 refuted. The report SHALL name the theorem, say whether the input is in the fragment, and tell `resource limit` from `outside the fragment` for `unknown`. Evidence files SHALL be checkable by `leanrdf-check`.

#### Scenario: JSON for a refutation
- **WHEN** the pet ontology and `ex:tom rdf:type ex:Dog` are decided with `--json`
- **THEN** the output has `"verdict": "refuted"`, `"exit": 5`, `"theorem": "checkCountermodel_sound_rdfs"` and `"fragment": true`

#### Scenario: Evidence is checked independently
- **WHEN** `leanrdf-decide --evidence M.json` refutes a query and `leanrdf-check --countermodel M.json` runs on the same data and query
- **THEN** `leanrdf-check` exits 5

#### Scenario: A limit is not a verdict
- **WHEN** a query whose search needs more assignments than `--max-assignments` is decided
- **THEN** it exits 1 with the reason `resource limit`, and the report says whether the input is in the fragment

#### Scenario: Axioms change the theorem
- **WHEN** a query is proven with `--axioms rules.n3 --json`
- **THEN** the output names `checkQuery_sound_under` and lists the axioms, and the fragment is not claimed

### Requirement: Decision conformance
The W3C RDF 1.2 semantics tests of the simple, RDF and RDFS regimes SHALL be decided from the vendored suite. Tests listed in the suite's `expected-not-run.txt`, which need a recognized datatype outside `D`, SHALL not be run. Every test in the fragment SHALL give `proven` for a positive test and `refuted` for a negative one. No test SHALL give `proven` for a negative test or `refuted` for a positive one. The driver SHALL print the number of tests in the fragment.

#### Scenario: Tests in the fragment are decided
- **WHEN** the conformance driver runs
- **THEN** every test in the fragment has its expected verdict, and the count of tests in the fragment equals the recorded one

#### Scenario: Tests outside the fragment are never wrong
- **WHEN** a test outside the fragment is decided
- **THEN** its outcome is its expected verdict or `unknown`

### Requirement: Decision explanations
`leanrdf-decide --explain` SHALL, for a `proven` or `inconsistent` verdict, check the certificate with the checker of `leanrdf-check` for the regime (and the domain rules), minimize it, check the minimization again, and add its explanation as `leanrdf-check --explain` does; for `refuted`, the ground query triples the countermodel makes false. If the checker rejected the certificate, the explanation SHALL be none. Without `--explain` the output SHALL be unchanged.

#### Scenario: Decide explains its certificate
- **WHEN** `ex:ada rdf:type ex:Agent` is decided over the subclass chain with `--explain`
- **THEN** the verdict is `proven` and the explanation shows the 9 steps of the derivation
