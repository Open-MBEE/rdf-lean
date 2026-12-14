## Why

`leanrdf-sparql` answers a query by plain matching: a query for every `ex:Person` misses a professor whose class is a subclass of `ex:Person`. The decision procedure of `leanrdf-decide` already saturates a graph under RDF and RDFS with every derived triple certified. Roadmap feature F10 runs the proven evaluator over that closure, so answers are sound under RDF or RDFS (and the domain rules of F14), and says, per answer, whether the V1 completeness theorem makes absence-sensitive operators (`MINUS`, `NOT EXISTS`, aggregates) correct for the regime.

## What Changes

- **Closure.** `closure r R g`: the saturation of `leanrdf-decide` under the rules of regime `r` (simple, rdf, rdfs) followed by the domain rules `R`. `closure_entails`: every graph with an instance in the closure is entailed under `r` and `R`.
- **Soundness.** `bgp_entailed` and `positive_entailed`: every solution of a basic graph pattern, and of a join, union and filter of them, over a graph inside the closure is backed by entailed instances. `regimeRows_answer`: the rows are the algebra's answer over the query dataset whose default graph is the regime graph (`regimeGraph`, the closure less its triple-term triples when the data has none).
- **Completeness on the fragment.** `VocabComplete r g` (decided by `vocabComplete?`, `vocabComplete?_iff`) states the V1 fragment conditions for the closure's vocabulary; under it `closure_complete` and `bgp_complete` say the closure holds every entailed basic triple over the vocabulary, so a missing row is a real absence.
- **Command line.** `leanrdf-sparql query --regime simple|rdf|rdfs [--axioms RULES.n3]`. The JSON verdict gains `regime`, `closureTriples`, `complete` (with `completeness: bgp_complete` or an `incomplete` reason) and `axioms`; the theorem is `regimeRows_answer`. Without the flags nothing changes.
- **MCP and wrappers.** The `query` tool and the Python and TypeScript `query` take `regime` and `axioms`.
- **Example.** `examples/sparql-entailment/`: plain matching against RDFS, `MINUS` and `NOT EXISTS` marked complete, a `COUNT`, an unknown IRI marked incomplete, and the NDA domain rules.
- **Package.** `leanrdf-sparql` requires `leanrdf-decide`; a second library `LeanRDFSparqlEntail` holds the new modules, so `import LeanRDFSparql` builds nothing more than before.

## Capabilities

### New Capabilities

- `sparql-entailment`: SPARQL over a certified closure under RDF, RDFS and domain rules, its soundness and completeness theorems, the command line and the example.

### Modified Capabilities

- `sparql-syntax`: the `--regime` and `--axioms` flags of the command line and the regime fields of the JSON verdict.
- `mcp-server`: the `regime` and `axioms` arguments of `query`.
- `distribution`: the wrappers' `regime` and `axioms` arguments of `query`.

## Impact

**Roadmap:** F10, "SPARQL under entailment regimes".

**Code:** `sparql/LeanRDFSparql/Entail/{Closure,Complete,Run}.lean`, `sparql/LeanRDFSparql/Run.lean` (`answerOf`), `sparql/SparqlMain.lean`, `sparql/lakefile.lean`; `mcp/LeanRDFMcp/Tools.lean`; `wrappers/`; `trust/`; `scripts/examples.sh`, `.github/workflows/ci.yaml`.

**tg.md sections touched:** [[decisions#SPARQL under a regime runs over the decide closure]], [[decisions#Completeness of a regime query is decided per answer]], [[decisions#Regime queries live in a second library of leanrdf-sparql]], [[constraints#SPARQL 1.1 Entailment Regimes]], the simplifications of `add-sparql-entailment`, and [[changes#add-sparql-entailment]].

**Requirements:** [[openspec:sparql-entailment#Certified closure]], [[openspec:sparql-entailment#Regime soundness]], [[openspec:sparql-entailment#Completeness on the fragment]], [[openspec:sparql-entailment#Domain rules in a regime query]], [[openspec:sparql-entailment#Regime command line]], [[openspec:sparql-entailment#Entailment example]]; modified [[openspec:sparql-syntax#SPARQL command line]], [[openspec:sparql-syntax#SPARQL JSON verdict]], [[openspec:mcp-server#Argument mapping]], [[openspec:distribution#Language wrappers]].
