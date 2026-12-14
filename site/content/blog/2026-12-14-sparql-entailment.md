---
title: "SPARQL that knows what it doesn't know"
date: 2026-12-14
summary: LeanRDF 0.12.0 runs the proven SPARQL evaluator over the certified RDFS closure of the data. Every answer is entailed, and when a completeness theorem applies the verdict says the answer is complete, so MINUS, NOT EXISTS and COUNT mean what they say.
---
# SPARQL that knows what it doesn't know

Ask a SPARQL engine "which people are not staff?" and it answers from the triples that are written down. If your data says Kurt is a professor and your schema says professors are staff and staff are people, a plain engine still finds no people at all, because nobody is literally typed `ex:Person`. The engine isn't wrong by its own rules. It just answers a different question from the one you meant.

Engines with "reasoning" fix the first half: they add inferred triples. The second half is harder and usually goes unsaid. `MINUS`, `NOT EXISTS` and `COUNT` depend on what is *missing*, and an answer built on absence is only right if the inferred data is complete. LeanRDF 0.12.0 gives each answer a verdict that states both halves.

## One schema, four queries

The example in `examples/sparql-entailment/` is a small campus:

```turtle
ex:Professor rdfs:subClassOf ex:Staff .
ex:Staff     rdfs:subClassOf ex:Person .
ex:Student   rdfs:subClassOf ex:Person .
ex:teaches   rdfs:domain     ex:Staff ;
             rdfs:range      ex:Course .
ex:leads     rdfs:subPropertyOf ex:teaches .

ex:kurt  a ex:Professor .
ex:marie ex:leads ex:logic101 .
ex:emmy  a ex:Student .
```

The same queries, run plain and with `--regime rdfs`:

| Query | Plain | `--regime rdfs` |
|---|---|---|
| every person | none | Emmy, Kurt, Marie |
| who teaches what | none | Marie teaches `logic101` |
| people `MINUS` staff | none | Emmy |
| people who teach nothing (`NOT EXISTS`) | none | Emmy, Kurt |
| `COUNT` of people | 0 | 3 |

Marie is the interesting one. Nothing says she is staff. She *leads* a course, leading is a kind of teaching, and whoever teaches is staff by the domain of `ex:teaches`. So she is a person, she is staff, and she is correctly left out of "people who are not staff". A `MINUS` answer is only right if the engine found *every* way someone could be staff.

## What the verdict says

```text
$ leanrdf-sparql query --location campus.ttl --regime rdfs --json \
    --query 'SELECT ?x WHERE { ?x a ex:Person MINUS { ?x a ex:Staff } }'
{"closureTriples":224, "complete":true, "completeness":"bgp_complete",
 "regime":"rdfs", "results":{… "emmy" …}, "theorem":"regimeRows_answer", "verdict":"proven"}
```

Two separate claims are in there.

**Every row is entailed.** The evaluator runs over the closure that `leanrdf-decide` computes by saturation, and every triple of it is proven to follow from the data. `bgp_entailed` and `positive_entailed` lift that to answers: a row of a basic graph pattern, or of joins, unions and filters of them, is entailed under RDFS. `regimeRows_answer` connects the printed rows to the proven algebra.

**`complete: true` means a missing row is really absent.** That is the stronger claim and the rarer one. It needs a completeness theorem:

```lean
theorem closure_complete (hv : VocabComplete r g) (ht : OverVocab r g t) :
    Entails r g (Graph.singleton t) ↔ t ∈ closureOf r g
```

When the data satisfies `VocabComplete`, a triple over the data's vocabulary is entailed exactly when it is in the closure. `bgp_complete` turns that into "a basic graph pattern has every solution the regime has". The tool decides `VocabComplete` with a check proven equivalent to it (`vocabComplete?_iff`): no triple terms in the data, and no blank nodes or clashes in the closure, among other conditions. Only then does a verdict claim completeness, and only then are `MINUS`, `NOT EXISTS`, `OPTIONAL` and `COUNT` correct for the regime.

## When it says no

The verdict says `complete: false` and gives a reason whenever the conditions fail:

```text
ASK { ex:nobody a rdfs:Resource }
{"complete":false, "incomplete":"the query term <http://example.org/campus#nobody> is not in the
 vocabulary of the closure", "results":{"boolean":false}, …}
```

Under RDFS every IRI denotes a resource, so the "right" answer to that `ASK` is arguably true. The closure is computed over the data's vocabulary, and `ex:nobody` is not in it. Instead of silently answering `false`, the verdict says the answer claims no absence.

The same goes for domain rules. The [NDA rules of 0.11.0]({{BASE}}/blog/2026-12-14-domain-rules/) work in queries (`--axioms rules.n3`), and every row is entailed by the data together with the rules. But there is no completeness theorem under rules yet, so those answers are always marked `complete: false`, with the reason given.

Two of the conditions are checked by code rather than by a theorem: that the query has no property paths and no `GRAPH`, and that every query term is in the closure's vocabulary. Above basic graph patterns, the operators rest on the evaluator's existing algebra theorem. The [docs page]({{BASE}}/docs/sparql-entailment/) lists exactly what each theorem covers.

## Agents and wrappers

The [MCP tool]({{BASE}}/blog/2026-12-14-mcp-server/) `query` takes `regime` and `axioms`, and so do the Python and TypeScript clients:

```python
from leanrdf import query
v = query(location="campus.ttl", query=Q, regime="rdfs")
if v.raw["complete"]:
    ...  # an empty result is a real absence under RDFS
```

For an agent this matters. "Nobody is unassigned" is a fine thing to act on when it is `complete: true`, and a question to ask a human when it is not.

## Not yet

There is no OWL 2 RL regime: its closure is certified in `leanrdf-owl` by a different mechanism and is not yet connected. There are no regime semantics for named graphs or property paths, and no completeness under domain rules or with blank nodes in the closure; each of these comes out as `complete: false`.

Everything here ships in [LeanRDF 0.12.0](https://github.com/Volland/rdf-lean/releases/tag/v0.12.0), and `examples/sparql-entailment/` has every run above with its recorded output.
