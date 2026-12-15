---
title: Deciding entailment
order: 6
summary: leanrdf-decide decides simple, RDF and RDFS entailment with evidence the trusted checkers accept, and is complete on a stated, decidable fragment.
---
# Deciding entailment

`decideEntailment r g q` answers whether the data `g` entails the query `q` under simple, RDF or RDFS entailment. Every answer comes with evidence that a trusted checker has already accepted. The package `decide/` needs no Elpi.

```lean
inductive Outcome
  | inconsistent (c : Certificate)   -- the data has no model; it entails every query
  | proven (c : Certificate)         -- a query certificate
  | refuted (P : Presentation)       -- a countermodel
  | unknown (reason : String) (limit : Bool := false)
```

## Outcomes and their theorems

| Outcome | Evidence | Checked by | Theorem |
|---|---|---|---|
| `inconsistent` | a clash certificate for `d-clash-string` (rdf, rdfs) | `checkClash` | `decideEntailment_inconsistent`, `decideEntailment_inconsistent_entails` |
| `proven` | a query certificate from the closure | `checkQuery` | `decideEntailment_proven : Entails r g q` |
| `refuted` | the canonical presentation of the closure | `checkCountermodel` | `decideEntailment_refuted : ¬ Entails r g q` |
| `unknown` | the checkers' reasons | — | none |

The procedure runs in four steps:
1. It saturates `g` in Lean (`saturate`, with `saturate_sound`, `saturate_closed` and `saturate_fixpoint`).
2. Under `rdf` and `rdfs`, it looks for an ill-typed `xsd:string` in the closure.
3. It looks for an instance of `q` in the closure.
4. It builds the canonical presentation of the closure of `g` and the seeds.

Each piece of evidence goes through its checker before it is returned. So the soundness theorems are corollaries of the checkers' own theorems, and they use only `propext`, `Classical.choice` and `Quot.sound`. A bug in the search can only produce UNKNOWN.

A refutation becomes a theorem about the example. The `native_decide` is in the test only:

```lean
theorem pets_not_tomDog : ¬ pets.RDFSEntails tomDog := by
  have h : isRefuted (decideEntailment .rdfs pets tomDog) = true := by native_decide
  revert h
  cases hd : decideEntailment .rdfs pets tomDog <;> simp [isRefuted]
  exact decideEntailment_refuted hd
```

## The fragment

`Fragment r g q` is the conjunction of ten decidable conditions. On it, the procedure never returns UNKNOWN. `fragment? r g q` decides the fragment (`fragment?_iff`), and `fragmentFailure` names the first condition that fails.

| | Condition | Regimes | Example outside it |
|---|---|---|---|
| D1 | every query triple is well-formed | simple | `"a" ex:p ex:o .` as a query |
| D2 | no triple term in the data or the query | all | `ex:r rdf:reifies <<( ex:s ex:p ex:o )>>` |
| D3 | every language tag is lowercase | all | `"x"@EN` |
| D4 | no representative IRI or lexical form (`urn:leanrdf:model:…`) | all | `<urn:leanrdf:model:iri>` in the data |
| D5 | every `rdf:_n` is a container IRI used as a predicate of the data | rdf, rdfs | `ex:a rdf:type rdf:_3` with no `rdf:_3` predicate |
| D6 | every literal is the object of a triple of the data | rdf, rdfs | a query literal the data never asserts |
| D7 | every query IRI occurs in the data or in an axiomatic triple | rdfs | a query about `ex:Unknown` |
| D8 | in the closure with the representatives, `xsd:string`, `rdf:langString` and `rdf:dirLangString` hold only their own literals | rdf, rdfs | `ex:a rdf:type xsd:string` |
| D9 | every query blank node is anchored by a non-vocabulary property | all | `_:x rdf:type ex:Animal` alone |
| D10 | no ill-typed `xsd:string` in the data | simple | `ex:a ex:p "a\u0000b"` |
| D11 | the representatives add no fact free of them, and none beside a query's anchoring property | all | not met by any tested input inside D1 to D10 |

Each condition names what the completeness proof needs. D9, for example, excludes `_:b rdf:type rdf:langString`. That query follows from the empty graph, because every interpretation has a language string, but no triple of the closure witnesses it. Outside the fragment the procedure still runs and often decides: `_:x rdf:type ex:Animal` on the pet ontology is PROVEN. The departure is recorded as the simplification *Entailment decided only on a fragment*.

In the test suite:
- 1000 generated pairs in the fragment of each regime are all decided.
- Of the W3C RDF 1.2 semantics tests, 20 are decided, each with its expected verdict. The nine tests that need a datatype outside D are not run.

## The command line

```text
leanrdf-decide --data DATA --query QUERY [--rules simple|rdf|rdfs] [--axioms RULES.n3] [--json]
               [--evidence OUT.json] [--max-triples N] [--max-assignments N] [--explain]
```

With `--explain`, a PROVEN or INCONSISTENT verdict adds the explanation of its certificate, checked first with the checker of `leanrdf-check` and minimized (see [Explanations](/docs/explanations/)), and a REFUTED one the query triples false in its countermodel.

With `--axioms RULES.n3` it decides `g ∪ R ⊨ q` for the domain rules `R` (see [Domain rules](/docs/domain-rules/)): it saturates under the regime's rules followed by `R` (`decideUnderWithin`), and a countermodel must also satisfy every rule of `R`, or the answer is UNKNOWN with the reason kind `incomplete under domain rules`. There is no fragment and no completeness theorem under domain rules; PROVEN, REFUTED and INCONSISTENT keep their soundness theorems (`decideUnderWithin_proven`, `_refuted`, `_inconsistent`), relative to `R`.

The exit codes are those of `leanrdf-check`: 0 proven, 1 unknown, 3 input error, 4 inconsistent, 5 refuted. The report names the theorem and says whether the input is in the fragment. When the input is outside the fragment, it also names the first condition that fails.

An UNKNOWN has one of two reason kinds:
- **`resource limit`**: the closure exceeds `--max-triples` (default 2²²), or the model check needs more than `--max-assignments` query assignments (default 10⁶). The pure `decideEntailment` has no limits; `decideWithin` adds them.
- **`outside the fragment`**: the input fails a condition of the fragment.

```sh
cd decide
lake exe leanrdf-decide --data ../examples/countermodels/pets.nt \
  --query ../examples/countermodels/query-tom-dog.nt --json --evidence /tmp/m.json
# {"verdict":"refuted","exit":5,"theorem":"checkCountermodel_sound_rdfs","fragment":true,...}
```

## Re-checking the evidence

`--evidence` writes the certificate or countermodel as a version-2 document, with an envelope that binds it to the data, the query, the rules and the regime. `leanrdf-check` checks it on its own, with no search:

```sh
cd ../check
lake exe leanrdf-check --data ../examples/countermodels/pets.nt \
  --query ../examples/countermodels/query-tom-dog.nt --countermodel /tmp/m.json   # exit 5
```

A clash certificate is checked without `--query`, and a query certificate with `--cert`.
