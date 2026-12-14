# domain-rules Specification

## Purpose

Domain rules: user Horn rules, written in an N3 subset and named, taken as axioms. Certificates, clash certificates, countermodels and policy decisions are checked under them, and every envelope and verdict lists them, because the verdict rests on rules that are assumed, not proven.

## Requirements

### Requirement: Entailment under domain rules
A rule SHALL hold in an interpretation (`SatisfiesRule`) when, for every assignment, its guards and body holding imply its head holding; a rule set holds when each rule does (`SatisfiesRules`). `SimpleEntailsUnder R`, `RDFEntailsUnder R`, `RDFSEntailsUnder R` and `OWLEntailsUnder R` SHALL be the regime's entailment restricted to interpretations that satisfy `R`.

#### Scenario: A domain rule is sound in the class it defines
- **WHEN** `rulesUnder_sound` is applied to rules sound in a class `C`
- **THEN** every rule of `rules ++ R` is sound in the class of `C`-interpretations that satisfy `R`

### Requirement: No axioms is the regime
With `R = []`, entailment under `R` SHALL be the regime's entailment, the checks under `R` SHALL be the regime's checks, and the rules digest under `R` SHALL be the regime's digest.

#### Scenario: The empty rule set changes nothing
- **WHEN** `rdfsEntailsUnder_nil`, `checkQuery_under_nil` and `checkRegimeUnder_nil` are stated
- **THEN** each is an equivalence or equality with the regime's version, proven without new axioms

### Requirement: Checking under domain rules
A query certificate accepted by `checkQuery` under the regime's rules followed by `R` SHALL prove entailment under `R`: `checkQuery_sound_under` (rdfs), `checkQuery_sound_rdf_under`, `checkQuery_sound_simple_under` (a well-formed query), `Derives.owlFor_sound_graph_under` and `Derives.elFor_sound_graph_under`, combined in `checkRegimeUnder_sound`. A certificate node MAY name a rule of `R`.

#### Scenario: A certificate under domain rules is accepted
- **WHEN** `leanrdf-check --axioms rules.n3 --json` checks a certificate whose node names the rule `nda-holder`
- **THEN** it exits 0 with `"theorem": "checkQuery_sound_under"`

### Requirement: Clash certificates under domain rules
A clash certificate accepted under the regime's rules followed by `R` and the clash rules SHALL prove that no interpretation of the regime that satisfies `R` satisfies the data: `checkClash_sound_rdfs_under` and the `owlFor` and `elFor` variants.

#### Scenario: A clash under domain rules is inconsistent
- **WHEN** `leanrdf-decide --axioms` derives a clash with the help of a domain rule
- **THEN** the clash certificate is accepted under `R`, by `checkClash_sound_rdfs_under` or `checkClash_sound_rdf_under`

### Requirement: Countermodels under domain rules
`checkCountermodelUnder` SHALL accept a countermodel only when `checkCountermodel` accepts it and every rule of `R` holds in it, checked over its sorts for every assignment within a budget, ignoring guards. `checkCountermodelUnder_sound_simple`, `_rdf` and `_rdfs` SHALL prove non-entailment under `R`, and `checkCountermodelUnder_consistent` that the model satisfies `R`.

#### Scenario: A countermodel that satisfies the rules is accepted
- **WHEN** the countermodel for Dave's read, whose NDA has expired, is checked with `--axioms rules.n3`
- **THEN** it exits 5 with `"theorem": "checkCountermodelUnder_sound_rdfs"`

#### Scenario: A countermodel that violates a rule is rejected
- **WHEN** a countermodel found without the rules, in which Alice is not an NDA holder, is checked with `--axioms rules.n3`
- **THEN** it exits 2 with "the countermodel does not satisfy the domain rule nda-holder"

#### Scenario: A guard the model check cannot see gives unknown
- **WHEN** `leanrdf-decide --axioms` decides a query whose only countermodel satisfies a rule because its comparison fails
- **THEN** the verdict is unknown with the reason kind `incomplete under domain rules`, not refuted

### Requirement: Axioms in the envelope
An envelope SHALL carry `axioms` (`rules`: the names; `digest`: the digest of the canonical rule text) when its certificate rests on domain rules, and its `rules` digest SHALL be that of the regime followed by `R`. `Envelope.verifyUnder` SHALL reject an envelope with axioms checked without rules, an envelope without axioms checked with rules, and axioms whose names or digest differ. Verdicts SHALL list the rules, their digest and that they are trusted input.

#### Scenario: The verdict lists the axioms
- **WHEN** a certificate is checked with `--axioms rules.n3 --json`
- **THEN** `axioms` has `rules` `["nda-holder", "nda-holder-reads-design-docs"]`, `count` 2, the digest and `trust`

#### Scenario: A certificate under domain rules needs them
- **WHEN** the same certificate is checked without `--axioms`
- **THEN** it exits 2: the certificate rests on domain rules

#### Scenario: Other rules are rejected
- **WHEN** the same certificate is checked with a rules file that keeps the names and changes a body
- **THEN** it exits 2 with `envelope: axioms digest mismatch`

#### Scenario: No axioms is the regime digest
- **WHEN** `rulesDigestUnder` is computed with no domain rules
- **THEN** it equals `rulesDigestWith` of the regime, so every recorded certificate keeps its digest

### Requirement: Rule syntax
Domain rules SHALL be read from an N3 subset: prefixes, the terms of Turtle, a `# name: NAME` comment before each `{ body } => { head } .`, `?v` variables, one head triple, and six `math:` comparisons as value guards. Unsafe rules, blank nodes, missing or duplicate names, malformed blocks and input over the bounds SHALL be errors with a line and a column.

#### Scenario: Named rules parse
- **WHEN** a file with the rules `nda-holder` and `senior` (with `math:notLessThan 60`) is parsed
- **THEN** it gives two rules with those names, and `senior` has one `valueCompare .ge` guard

#### Scenario: Unsafe rules are rejected
- **WHEN** a rule's head uses a variable that no body pattern binds
- **THEN** the parser fails with `unsafe rule NAME: the head variable ?v does not occur in a body pattern`, at the rule's position, and the tools exit 3

#### Scenario: Parse errors have positions
- **WHEN** a rule uses an undeclared prefix at line 2, column 8
- **THEN** the error is at 2:8

### Requirement: Domain rules option
`leanrdf-check`, `leanrdf-decide`, `leanrdf-policy decide` and `leanrdf-datalog` SHALL take `--axioms RULES.n3`; the MCP tools `check`, `check_countermodel`, `entail` and `policy_decide` and the Python and TypeScript functions SHALL take `axioms`. A rule named like a rule of the regime or `fact`, and `--axioms` with `--datatypes`, `--statements` or `--emit-lean`, SHALL be input errors. Without the option nothing SHALL change.

#### Scenario: Rule names do not shadow the regime
- **WHEN** a domain rule is named `rdfs9` or `fact`
- **THEN** `checkNames` rejects it

#### Scenario: Unsupported combinations are input errors
- **WHEN** `leanrdf-check` is given `--axioms` with `--datatypes`, or an unsafe or blank-node rule
- **THEN** it exits 3 with the reason

#### Scenario: The MCP tools take axioms
- **WHEN** `entail`, `check` and `policy_decide` are called with `axioms`
- **THEN** the result is the command line's JSON with `--axioms`, naming the `_under` theorem

#### Scenario: The wrappers take axioms
- **WHEN** the Python and TypeScript functions are called with `axioms`
- **THEN** the command line has `--axioms` before `--json`, and the verdicts match the command line's

### Requirement: Deciding under domain rules
`decideUnderWithin lim r R g q` SHALL saturate under the regime's rules followed by `R` and return evidence its checker accepted: PROVEN by `decideUnderWithin_proven` (entailment under `R`), REFUTED by `decideUnderWithin_refuted` (with `checkCountermodelUnder`), INCONSISTENT by `decideUnderWithin_inconsistent`. Evidence SHALL carry the axioms in its envelope.

#### Scenario: Decide under domain rules
- **WHEN** Alice's and Dave's reads are decided with `--axioms rules.n3`
- **THEN** Alice's is proven (`checkQuery_sound_under`), Dave's refuted (`checkCountermodelUnder_sound_rdfs`), and the evidence passes `leanrdf-check --axioms`

#### Scenario: Decision theorems under domain rules are axiom-clean
- **WHEN** the axioms of `decideUnderWithin_proven`, `_refuted` and `_inconsistent` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

### Requirement: Policy decisions under domain rules
`decideOnUnder Ax G R ev` SHALL decide as `decideOn` with every checker under `rdfsRules ++ Ax` and countermodels checked by `checkCountermodelUnder`. `decide_permit_sound_under`, `decide_deny_sound_under`, `permit_consistent_under` and `decide_inconsistent_sound_under` SHALL state the decisions relative to `Ax` (`AppliesUnder`, `AllowedUnder`).

#### Scenario: A domain rule grants a permission
- **WHEN** Alice, an NDA holder by `nda-holder`, asks to read `ex:spec42` with `--axioms rules.n3` and evidence found under them
- **THEN** the decision is PERMIT with `"theorem": "decide_permit_sound_under"` and the axioms listed

#### Scenario: Evidence under domain rules needs them
- **WHEN** the same evidence is given without `--axioms`, or with other rules
- **THEN** it is rejected (exit 2)

#### Scenario: Decision theorems under domain rules are axiom-clean
- **WHEN** the axioms of the four `_under` decision theorems are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

### Requirement: Datalog export of domain rules
`leanrdf-datalog --axioms RULES.n3` SHALL export the regime's rules followed by the domain rules, and `check/CheckTests/data/datalog.tsv` MAY name the rules of a row in a fifth column.

#### Scenario: CertifyingDatalog accepts a certificate under domain rules
- **WHEN** the Datalog cross-check runs on Alice's certificate with `rules.n3`
- **THEN** CertifyingDatalog accepts it, as `leanrdf-check --axioms` does

### Requirement: Domain rules example
`examples/domain-rules/` SHALL have the NDA rules, data, a policy base, recorded evidence and a guard script, run by `scripts/examples.sh domain-rules` against recorded outputs.

#### Scenario: The NDA rule grants a check and a guard
- **WHEN** the example runs
- **THEN** Alice's read is PROVEN by `leanrdf-check --axioms` and PERMIT by the guard, and Dave's read is REFUTED and NOT DECIDED

#### Scenario: Other rules are rejected
- **WHEN** Alice's certificate is checked without the rules or with `rules-any-nda.n3`
- **THEN** it is rejected, and an unsafe rules file is an input error
