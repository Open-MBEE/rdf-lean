# sparql-entailment Specification

## Purpose

SPARQL under entailment regimes: the proven evaluator run over the certified closure of the data under the RDF or RDFS regime, optionally extended by domain rules. Every answer row is entailed; where a completeness theorem applies, the verdict says the answer is complete, so absence-sensitive operators are correct for the regime.

## Requirements

### Requirement: Certified closure
Under a regime `r` (simple, rdf or rdfs) and domain rules `R`, the graph a SPARQL query reads SHALL be the saturation of `leanrdf-decide` under `rulesUnder r R` (`closure r R g`), less its triples with a triple term when the data has none (`regimeGraph`). Every graph with an instance in the closure SHALL be entailed by the data under `r` and `R` (`closure_entails`, `closure_entails_triple`), when the rules can be saturated (`RulesOK`).

#### Scenario: The closure theorems are axiom-clean
- **WHEN** the axioms of `closure_entails` and `closure_entails_triple` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: The regime graph drops only the axiomatic propositions
- **WHEN** the campus data, which has no triple term, is saturated under RDFS
- **THEN** the regime graph is the closure less its two RDF 1.2 axiomatic triple-term triples

### Requirement: Regime soundness
The rows of a query under a regime SHALL be a correct answer of the algebra over the query dataset whose default graph is the regime graph (`regimeRows_answer`). Every solution of a basic graph pattern over a graph inside the closure SHALL instantiate the pattern to a graph the data entails under `r` and `R` (`bgp_entailed`), and every solution of a join, union and filter of basic graph patterns SHALL be backed by such instances (`positive_entailed`).

#### Scenario: The soundness theorems are axiom-clean
- **WHEN** the axioms of `bgp_entailed`, `positive_entailed` and `regimeRows_answer` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

### Requirement: Completeness on the fragment
`VocabComplete r g` SHALL state V1's conditions for the closure's vocabulary, decided by `vocabComplete?` (`vocabComplete?_iff`). Under it, a basic triple over the vocabulary SHALL be entailed (rdf, rdfs) iff in the closure (`closure_complete`), and entailed instances of a basic graph pattern SHALL give a solution (`bgp_complete`). `complete` SHALL be true only for rdf or rdfs without rules, query terms in the regime graph, no path or `GRAPH`, and `vocabComplete?`; or for simple without rules.

#### Scenario: The completeness theorems are axiom-clean
- **WHEN** the axioms of `closure_complete`, `bgp_complete`, `fragment_of_vocab` and `vocabComplete?_iff` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: MINUS is computed on the regime's solutions
- **WHEN** `SELECT ?x WHERE { ?x a ex:Person MINUS { ?x a ex:Staff } }` runs on the campus data under rdfs
- **THEN** the answer is `ex:emmy` alone and `complete` is true, while plain matching gives no row

#### Scenario: A term outside the vocabulary is not complete
- **WHEN** `ASK { ex:nobody a rdfs:Resource }` runs on the campus data under rdfs
- **THEN** the answer is `false` and `complete` is false, with the reason that a query term is not in the vocabulary

#### Scenario: A property path is not complete
- **WHEN** a query with a property path runs under rdfs
- **THEN** `complete` is false

### Requirement: Domain rules in a regime query
`--axioms RULES.n3` SHALL add the domain rules to the closure; the verdict SHALL list them as in `leanrdf-check` (`rules`, `count`, `digest`, trusted input) and SHALL say `complete: false` with the reason that there is no completeness theorem under domain rules, so an absent row is never claimed absent. Rules that cannot be saturated SHALL be an input error.

#### Scenario: Rows under domain rules are relative to the closure
- **WHEN** `SELECT ?x ?d WHERE { ?x ex:mayRead ?d }` runs on the NDA data under rdfs with `rules.n3`
- **THEN** the answer is Alice and `ex:spec42`, the axioms are listed, and `complete` is false

#### Scenario: An unsafe rule is an input error
- **WHEN** a rules file with a head variable that is not in the body is given
- **THEN** the verdict is `input-error` (exit 3) and names the rule

### Requirement: Regime command line
`leanrdf-sparql query --regime simple|rdf|rdfs [--axioms RULES.n3]` SHALL run the query over the regime graph. Its `--json` verdict SHALL have the theorem `regimeRows_answer`, `regime`, `closureTriples`, `complete`, and `completeness` or `incomplete` (the reason), and `axioms` when given. `--axioms` alone SHALL mean the simple regime; another regime SHALL be an input error. Without both flags the output SHALL be unchanged.

#### Scenario: Plain matching misses what RDFS entails
- **WHEN** `SELECT ?x WHERE { ?x a ex:Person }` runs on the campus data without a regime, and then with `--regime rdfs`
- **THEN** plain matching gives no row, and RDFS gives Emmy, Kurt and Marie with `complete` true

#### Scenario: An unknown regime is an input error
- **WHEN** `--regime owl` is given
- **THEN** the verdict is `input-error` (exit 3)

#### Scenario: The MCP tool and the wrappers take a regime
- **WHEN** the `query` tool, or the Python or TypeScript `query`, is given `regime` `"rdfs"` and `axioms` `"r.n3"`
- **THEN** the command line has `--regime rdfs --axioms r.n3` before `--json`, and the result is the command line's

### Requirement: Entailment example
`examples/sparql-entailment/` SHALL have campus data with a class and property hierarchy, queries run plain and under rdfs (a class query, `MINUS`, `NOT EXISTS`, `COUNT`, an unknown IRI) and queries over the NDA data of `examples/domain-rules/` with and without its rules, with recorded outputs.

#### Scenario: The example is checked in CI
- **WHEN** `scripts/examples.sh sparql-entailment` runs, in the `sparql` CI job
- **THEN** every output matches its recorded file
