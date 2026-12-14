---
title: SPARQL under entailment regimes
order: 8
summary: Running SPARQL queries over a certified closure under RDF, RDFS and domain rules: the closure, the soundness and completeness theorems, what "complete" covers, the --regime flag and its JSON verdict.
---
# SPARQL under entailment regimes

Plain SPARQL matching sees only the asserted triples: a query for every `ex:Person` misses a professor whose class is a subclass of `ex:Person`. Under an entailment regime ([SPARQL 1.1 Entailment Regimes](https://www.w3.org/TR/sparql11-entailment/), §2 to §4) the query is matched against what the data entails. `leanrdf-sparql query --regime rdfs` does this with proofs: the proven evaluator of [SPARQL](/docs/sparql/) runs, unchanged, over the closure that the [decision procedure](/docs/decide/) computes, whose every triple is certified. The modules are in `sparql/LeanRDFSparql/Entail/`, the tests and scenarios in `sparql/SparqlTests/Entail.lean`.

## The closure

```lean
def closure (r : CRegime) (R : List Rule) (g : Graph) : Array Triple :=
  (saturate (rulesUnder r R) g).concl
```

`r` is `simple`, `rdf` or `rdfs`, `R` the [domain rules](/docs/domain-rules/) (none by default). `rulesUnder r R` is the regime's rules followed by `R`, the rule list `leanrdf-decide --axioms` saturates. The query's default graph becomes the **regime graph** `regimeGraph r R g`: the closure, less its triples with a triple term when the data has none. RDFS adds two RDF 1.2 axiomatic triples about the proposition `<<( rdf:type rdf:type rdf:Property )>>`; a query over basic data cannot match them, and keeping them would take the data outside the fragment on which completeness is proven. Named graphs are not saturated.

## Soundness

| Theorem | Statement |
|---|---|
| `closure_entails` | `RulesOK (rulesUnder r R) = true → (∀ t ∈ q, t.instantiate μ ∈ closure r R g) → (r = .simple → ∀ t ∈ q, t.WellFormed) → EntailsUnder r R g q` |
| `bgp_entailed` | over a graph `G ⊆ closure r R g`, every `μ ∈ Spec.bgp G tps` is `ν.restrict (visibleVars tps)` for a `ν` that maps every pattern to a closure triple, and `EntailsUnder r R g (Graph.ofList (tps.filterMap (·.inst ν)))` |
| `positive_entailed` | every solution over `G ⊆ closure r R g` of a join, union and filter of basic graph patterns is `Entailed`: built from entailed instances of its basic graph patterns |
| `regimeRows_answer` | the rows are `Spec.Answer` of the algebra over the query dataset whose default graph is `regimeGraph r R …` |

`EntailsUnder r [] g q` is `Entails r g q` (`entailsUnder_nil`): without domain rules, entailment is the regime's. Every row of a basic graph pattern is entailed. The operators above it (`OPTIONAL`, `MINUS`, `NOT EXISTS`, aggregates) are computed exactly by the algebra on the regime graph, but whether that matches the regime depends on what the closure might miss, which is completeness.

## Completeness on the fragment

The decision procedure is complete on a fragment (V1: `Fragment r g q`, conditions D1 to D11). For a query whose variables range over the closure's vocabulary, the fragment has to hold for every instance at once. `VocabComplete r g` states it for the vocabulary: the regime is `rdf` or `rdfs`, the data has no triple term, the closure has no blank node and no clash, and D3 to D8 and D11 hold for a probe graph with one triple `⟨i, i, i⟩` per IRI of the closure. `vocabComplete?` decides it (`vocabComplete?_iff`).

| Theorem | Statement |
|---|---|
| `closure_complete` | `VocabComplete r g → OverVocab r g t → (Entails r g (Graph.singleton t) ↔ t ∈ closureOf r g)` |
| `bgp_complete` | `VocabComplete r g`, a graph `G` holding every basic closure triple, a mapping `ν` of exactly the pattern's variables whose every instance is over the vocabulary and entailed: then `ν.restrict (visibleVars tps) ∈ Spec.bgp G tps` |

Together with `bgp_entailed`, a basic graph pattern then has exactly the regime's solutions over the vocabulary, so `MINUS`, `NOT EXISTS`, `OPTIONAL` and aggregates computed on them are the regime's too. The verdict's `complete` is **true** only when:

- the regime is `rdf` or `rdfs`, no domain rules are given, every IRI and literal of the query is in the regime graph, the query has no property path and no `GRAPH`, and `vocabComplete?` holds (`"completeness": "bgp_complete"`); or
- the regime is `simple` without domain rules: plain matching is the simple regime (`executeRows_answer`).

Otherwise `complete` is **false** and `incomplete` gives the reason. The rows are still entailed, but a missing row is not a refutation: the answer is relative to the closure. Under domain rules there is no completeness theorem, so `complete` is always false.

## The command line

```
leanrdf-sparql query --location FILE --query QUERY [--regime simple|rdf|rdfs] [--axioms RULES.n3] [--results-format FORMAT] [--json]
```

Without `--regime` and `--axioms` nothing changes. `--axioms` alone means the simple regime. Rules that cannot be saturated (a head variable no body pattern binds) are an input error, as is another regime. With `--json`:

```json
{"closureTriples":224,"complete":true,"completeness":"bgp_complete","exit":0,"form":"solutions",
 "regime":"rdfs","results":{…},"theorem":"regimeRows_answer","verdict":"proven"}
```

| Field | Meaning |
|---|---|
| `theorem` | `regimeRows_answer` (with `--regime simple` and no rules: `executeRows_answer`) |
| `regime` | `simple`, `rdf` or `rdfs` |
| `closureTriples` | the size of the regime graph the query read |
| `complete` | see above; `completeness` names `bgp_complete` when it applies, `incomplete` the reason when not |
| `axioms` | with `--axioms`: the rule names, their count and digest, and "trusted input" |

The MCP tool `query` and the Python and TypeScript `query` functions take `regime` and `axioms`.

## Example

[`examples/sparql-entailment/`](https://github.com/Volland/rdf-lean/tree/main/examples/sparql-entailment) has a campus: professors are staff, staff and students are people, `ex:leads` is a subproperty of `ex:teaches`, whose domain is staff.

| Query | Plain | `--regime rdfs` |
|---|---|---|
| `SELECT ?x WHERE { ?x a ex:Person }` | no row | Emmy, Kurt, Marie; complete |
| `… MINUS { ?x a ex:Staff }` | no row | Emmy; complete |
| `… FILTER NOT EXISTS { ?x ex:teaches ?c }` | no row | Emmy, Kurt; complete |
| `SELECT (COUNT(?x) AS ?n) …` | 0 | 3; complete |
| `ASK { ex:nobody a rdfs:Resource }` | false | false; not complete, `ex:nobody` is not in the vocabulary |

On the NDA data of [Domain rules](/docs/domain-rules/), `SELECT ?x ?d WHERE { ?x ex:mayRead ?d }` gives nothing plain and Alice and `ex:spec42` with `--regime rdfs --axioms rules.n3`, marked not complete. Run them all with `scripts/examples.sh sparql-entailment`.

## Not covered

OWL 2 RL is not a regime here: its certified closure (`leanrdf-owl`, `leanrdf-check`) is not a saturation trace of `leanrdf-decide`. Named graphs are not saturated, property paths and `GRAPH` make an answer not complete, and so does a blank node in the closure. See `tg.md/simplifications.md`.
