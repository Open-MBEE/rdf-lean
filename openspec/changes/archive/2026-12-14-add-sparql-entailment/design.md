## Context

- `leanrdf-decide` saturates a graph under a rule list (`saturate rules g`), with `saturate_sound`: every triple of the closure is derivable, and so entailed when the rules are sound (`RulesOK`). `rulesUnder r R` is the regime's rules followed by the domain rules of F14.
- Its completeness theorem (V1) holds on a fragment: `Fragment r g q` (conditions D1 to D11) gives `Entails r g q ↔ q ⊆ modelClosure r g q`. The model closure is the saturation of `g` with seeds for the IRIs of `q`.
- The SPARQL evaluator is proven against the algebra (`runQuery_answer`, `executeRows_answer`); it never looked at entailment.
- SPARQL 1.1 Entailment Regimes (§2 to §4) define answers under RDF and RDFS as matches against the entailed graph, restricted to a finite vocabulary so that answers are finite.

## Goals / Non-Goals

**Goals:**
- Answers under RDF, RDFS and domain rules whose every row is backed by entailed triples, with a theorem.
- Absence-sensitive operators correct for the regime where V1 completeness applies, and an honest `complete: false` elsewhere.
- No change for a query without `--regime` or `--axioms`.

**Non-Goals:**
- OWL 2 RL. Its certified closure lives in `leanrdf-owl` and `leanrdf-check`, whose checker path needs no lean-elpi but whose closure is not a `saturate` trace; wiring it in is a later change.
- Completeness under domain rules: V1 has no theorem for them.
- Saturating named graphs (`GRAPH`) or property paths under the regime.
- A proof that the whole query (beyond basic graph patterns) is complete; the flag covers the patterns, and the algebra theorem covers the operators on top.

## Decisions

### SPARQL under a regime runs over the decide closure

The evaluator runs, unchanged, over a dataset whose default graph is the closure `saturate (rulesUnder r R) g`, restricted to its basic triples when the data has no triple term (the RDF 1.2 axiomatic propositions of RDFS mention `rdf:type` as a triple term). The rows are the algebra's answer over that dataset (`regimeRows_answer`), and every basic graph pattern solution is entailed (`bgp_entailed`).

- **Alternative rejected:** rewrite the query (for example `?x a ex:Person` into a path over `rdfs:subClassOf*`). The rewriting would need its own proof for every operator, and domain rules are not paths.
- **Alternative rejected:** a new evaluator that calls the decision procedure per triple pattern. It would duplicate the algebra proofs.
- **Alternative rejected:** keep the triple-term triples. They break D2 of the fragment on basic data, so every RDFS answer would be marked incomplete for two axioms no basic query can match.

### Completeness of a regime query is decided per answer

`complete` is true when the regime is rdf or rdfs, no domain rules are given, every IRI and literal of the query is in the regime graph, the query has no property path and no `GRAPH`, and `VocabComplete r g` holds: the V1 conditions D2 to D8 and D11 for the closure's own vocabulary, with a probe graph of one triple `⟨i, i, i⟩` per IRI standing in for a query (`vocabComplete?_iff`). Under it, `closure_complete` gives `Entails r g {t} ↔ t ∈ closure` for every basic triple over the vocabulary, and `bgp_complete` turns entailed instances into solutions. Under the simple regime without rules the answer is plain matching, which is complete by `executeRows_answer`.

- **Alternative rejected:** decide `Fragment` for the query alone. The variables of a pattern range over the whole vocabulary, so the fragment must hold for every instance; the probe covers them all at once.
- **Alternative rejected:** always claim completeness under RDFS. V1 does not hold for every graph (literals, blank nodes in the closure, ill-typed literals), and a wrong `complete: true` would make a `MINUS` answer a false absence claim.

### Regime queries live in a second library of leanrdf-sparql

`leanrdf-sparql` requires `leanrdf-decide`, and the new modules form a second library, `LeanRDFSparqlEntail` (roots under `LeanRDFSparql.Entail`). `import LeanRDFSparql` builds nothing of `leanrdf-decide`; the executable stays `sparql:leanrdf-sparql`, so the release script, the container, the trust manifest's executable map and the docs keep their names.

- **Alternative rejected:** a new package `sparql-entail` with its own executable. A second SPARQL executable, or moving `leanrdf-sparql` into it, would change `scripts/dist.sh`, the CI jobs, the MCP server's requires and the docs for no gain in trust.
- **Alternative rejected:** put the glue into `leanrdf-decide`. The decision package would then require the SPARQL evaluator, which it never needs.

## Constraints

- **SPARQL 1.1 Entailment Regimes** (W3C Recommendation, 2013): answers under RDF and RDFS are matches against the entailed graph over a finite vocabulary; the regime is named per query. Binds the closure, the vocabulary condition and the `regime` field.
- **Lake requires per package**: a `require` resolves a package; Lake builds only the modules imported. Binds the package decision.

## Risks / Trade-offs

- The closure of a large graph under RDFS is quadratic in the worst case; `leanrdf-decide`'s own limits apply. → The regime is opt-in.
- `complete: false` on a query that is in fact complete (for example one IRI outside the vocabulary of a graph where nothing could be entailed about it). → The reason names the condition, and rows stay sound.
