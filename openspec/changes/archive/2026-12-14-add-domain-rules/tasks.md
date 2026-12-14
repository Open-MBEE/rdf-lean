## 1. Semantics and theorems

- [x] 1.1 `LeanRDF/Entailment/DomainRules.lean`: `SatisfiesRule`, `SatisfiesRules`, `rulesUnder_sound`, `SimpleEntailsUnder`, `RDFEntailsUnder`, `RDFSEntailsUnder` and the `_nil` equivalences
- [x] 1.2 `LeanRDF/Entailment/Soundness.lean`: `Derives.satisfies_graph_wf` for the simple regime
- [x] 1.3 `LeanRDF/Cert/DomainRules.lean`: `checkQuery_sound_under` (simple, rdf, rdfs), `checkClash_sound_rdfs_under`, `checkQuery_under_nil`, `checkClash_under_nil`
- [x] 1.4 `LeanRDF/Model/DomainRules.lean`: `checkRulesModel`, `ruleOK_sound`, `checkCountermodelUnder` and its soundness, consistency and `_nil` theorems
- [x] 1.5 `check/LeanRDFCheck/DomainRules.lean`: `OWLEntailsUnder`, the `owlFor`/`elFor` theorems, `checkRegimeUnder_sound`, `checkRegimeUnder_nil`, `Regime.digestUnder`

## 2. Syntax

- [x] 2.1 `LeanRDF/Parse/Rules/N3.lean`: the N3 subset with positioned errors, safety, names, bounds and `checkNames`

## 3. Envelope

- [x] 3.1 `LeanRDF/Cert/Envelope.lean`, `Json.lean`: `axioms`, `axiomsDigest`, `rulesDigestUnder`, `Envelope.verifyUnder`; certificates without axioms unchanged

## 4. Tools

- [x] 4.1 `leanrdf-check --axioms`: verdicts with the `_under` theorems and the axioms
- [x] 4.2 `leanrdf-decide --axioms`: `decideUnderWithin` and its theorems
- [x] 4.3 `leanrdf-policy decide --axioms`: `decideOnUnder` and its theorems
- [x] 4.4 `leanrdf-datalog --axioms` and the `datalog.tsv` axioms column
- [x] 4.5 MCP `axioms` argument; Python and TypeScript `axioms`

## 5. Tests, example and trust

- [x] 5.1 `Tests/Cert/DomainRules.lean`, check, decide, policy and MCP tests, wrapper tests
- [x] 5.2 `examples/domain-rules/` with recorded outputs, `scripts/examples.sh domain-rules`, CI step
- [x] 5.3 `#print axioms` pins; the new theorems in `trust/theorems.json`; `trust/manifest.lock.json` regenerated

## 6. Docs and tg.md

- [x] 6.1 `site/content/docs/domain-rules.md`; `cli.md`, `mcp.md`, `decide.md`
- [x] 6.2 CHANGELOG, ROADMAP status line
- [x] 6.3 tg.md: change entry, decisions, simplifications
