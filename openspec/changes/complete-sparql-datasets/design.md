## Context

- `SQuery.dataset : List (Bool × IRI)` holds the parsed dataset clauses, with `true` for `FROM NAMED`. `datasetClauses` in `Parser.lean` reads them.
- `execute D sq load` in `sparql/LeanRDFSparql/Run.lean` replaces `D` when `sq.dataset` is not empty. It loads each IRI, renames the blank nodes of the `k`-th graph with the prefix `g{k}_` (`renameBNodes`), and adds the triples as quads, in the default graph for `FROM` and in graph `i` for `FROM NAMED`. It then runs `Eval.runQuery` on the result. The loop has no specification. A repeated `FROM NAMED` IRI gives a named graph that holds two renamed copies.
- `runQuery_answer D q : Spec.Answer D q (Eval.runQuery D q)` holds for every dataset `D`. `Spec.evalN` reads the default graph through `D.defaultGraph`, and `GRAPH` through `D.graphNames` and `D.namedGraph`, defined in `LeanRDF/Core/Dataset.lean`.
- `runCommand` calls `execute D sq` with the default loader, which fails with `no loader`.
- `SparqlTests/W3C.lean` already runs the `FROM` tests through a loader: graphs from the test's own data first, then local files. Their data is Turtle.
- `scripts/SparqlDiff.lean` returns "not compared" for any query with dataset clauses. Tests with RDF/XML data are handled by `add-rdf-xml`.
- `LeanRDF.Turtle.resolve` implements RFC 3986 §5.2; it resolves relative `FROM` IRIs.

## Goals / Non-Goals

**Goals:**
- §13.2 is a definition, and the evaluator theorem covers the dataset that a query's clauses name.
- The command line answers `FROM` and `FROM NAMED` queries.
- The four W3C `FROM` tests are compared with oxilite; with `add-rdf-xml`, every evaluation test is.

**Non-Goals:**
- Fetching graphs over the network. The command line reads the store and local files only.
- RDF/XML; see `add-rdf-xml`, which this change is archived after.
- Proofs about the loader. It is IO and stays untrusted, like every parser.

## Decisions

### The dataset of a query is a pure function

Loading and building are split. `loadGraphs : (IRI → IO (Except String Graph)) → List (Bool × IRI) → IO (Except String (List (IRI × Graph)))` reads each distinct IRI once. Then a pure function builds the dataset:

```lean
-- new, sparql/LeanRDFSparql/Dataset.lean
def renameApart (k : Nat) (b : BlankNode) : BlankNode := ⟨s!"g{k}_" ++ b.label⟩
def queryDataset (D : Dataset) (cl : List (Bool × IRI)) (gs : List (IRI × Graph)) : Dataset
theorem queryDataset_nil : queryDataset D [] gs = D
theorem renameApart_injective : renameApart k b = renameApart k' b' → k = k' ∧ b = b'
-- default graph: the merge of the FROM graphs, the k-th distinct FROM IRI renamed with k
theorem mem_defaultGraph_queryDataset (h : cl ≠ []) :
    t ∈ (queryDataset D cl gs).defaultGraph ↔
      ∃ k i g, (fromIris cl)[k]? = some i ∧ gs.lookup i = some g ∧
        ∃ u ∈ g, t = u.renameBNodes (renameApart k)
theorem mem_graphNames_queryDataset (h : cl ≠ []) :
    n ∈ (queryDataset D cl gs).graphNames ↔
      ∃ i g, n = .iri i ∧ i ∈ namedIris cl ∧ gs.lookup i = some g ∧ ∃ u, u ∈ g
theorem mem_namedGraph_queryDataset (h : cl ≠ []) (hi : i ∈ namedIris cl) (hg : gs.lookup i = some g) :
    t ∈ (queryDataset D cl gs).namedGraph (.iri i) ↔ ∃ u ∈ g, t = u.renameBNodes (renameApart (named index of i))
theorem namedGraph_queryDataset_iso (h : cl ≠ []) (hi : i ∈ namedIris cl) (hg : gs.lookup i = some g) :
    Graph.Iso ((queryDataset D cl gs).namedGraph (.iri i)) g
```

`fromIris cl` and `namedIris cl` (new) are the distinct `FROM` and `FROM NAMED` IRIs, in order. Named graphs are renamed with indices after the `FROM` ones, so no two graphs share a blank node. The named index of `i` is `namedIndex cl i := (fromIris cl).length + (namedIris cl).idxOf i`.

`mem_graphNames_queryDataset` requires the loaded graph to be non-empty: a `Dataset` is a set of quads, so a named graph exists only while it holds a triple (`LeanRDF/Core/Dataset.lean`). An earlier draft stated `gs.lookup i ≠ none`, which is false for an empty file.

Then `executeRows` (new) is the pure part of `execute`, and its theorem covers the query's own dataset:

```lean
def executeRows (D : Dataset) (sq : SQuery) (gs : List (IRI × Graph)) (q : Query) : List Mapping :=
  Eval.runQuery (queryDataset D sq.dataset gs) q
theorem executeRows_answer (h : sq.toAlgebra = .ok q) :
    Spec.Answer (queryDataset D sq.dataset gs) q (executeRows D sq gs q)
```

`executeWith D sq gs : Except String Answer` (new) is the pure rest of the old `execute`: it runs `executeRows` and builds the query form (DESCRIBE reads the default graph of the query dataset). `execute D sq load : IO (Except String Answer)` is `loadGraphs` then `executeWith`; callers with no dataset clause, such as the tests, use `executeWith` directly.

`executeRows_answer` is `runQuery_answer` at the dataset `queryDataset D sq.dataset gs`. Its value is that the dataset is now a definition with membership theorems that match §13.2 line by line, instead of a loop.

- **Alternative rejected:** state the theorem over `execute` with an IO loader. Lean theorems cannot speak about `IO` results. The loader stays untrusted, like every parser.
- **Alternative rejected:** keep renaming by clause position `k` over all clauses. A repeated IRI then gives two copies. For `FROM NAMED` this breaks "one graph per name" (§13.2.2), and `namedGraph_queryDataset_iso` would be false.
- **Reason:** what the evaluator answers over is then a definition checked against §13.2, and the answer is a theorem about it. Motivated by [[decisions#A proven reference evaluator for SPARQL]] and [[constraints#SPARQL algebra]], and by the new constraint *SPARQL datasets*.

### FROM resolves in the store first, then in files

The command line's loader, for an IRI `i` of a dataset clause:
1. if the `--location` dataset has a named graph `i`, it uses it;
2. otherwise, if `i` is a `file:` IRI, it reads that file by extension through `loadDataset` (`.nt`, `.ttl`, `.rdf` from `add-rdf-xml`; the default graph of `.nq` and `.trig`);
3. otherwise, it is an input error, exit 3, naming the IRI.

Relative IRIs in `FROM` are resolved against the query's base, which is `file://` plus the `--location` path. That is how `construct/constructwhere04` (`FROM <data.ttl>`) finds its file.

- **Alternative rejected:** dereference `http:` IRIs. It adds network access, and so non-determinism, to a reference tool, and the core has no HTTP client.
- **Alternative rejected:** files only. oxilite (Oxigraph) resolves `FROM` against the graphs of its store. The differential run needs both engines to read the same graphs.
- **Reason:** step 1 matches oxilite, step 2 matches the W3C harness, and step 3 keeps the tool offline. Motivated by [[decisions#LeanRDF is the proof layer for oxilite]].

The differential run loads each `FROM` and `FROM NAMED` file into the oxilite store as a named graph with its IRI, beside the test's data. Both engines then see the same store. The report's note column says when a test's graphs were loaded this way, since an oxilite difference may come from that setup.

## Constraints

- New Constraint *SPARQL datasets*: SPARQL 1.1 Query §13 and §13.2. The default graph is the RDF merge of the `FROM` graphs, or empty when only `FROM NAMED` is given. The named graphs are the `FROM NAMED` graphs, one per IRI. Dataset clauses replace the service's dataset. It constrains [[openspec:sparql-algebra#Query datasets]] `{strength: must}`.
- [[constraints#RFC 3986 reference resolution]] binds relative `FROM` IRIs.
- [[constraints#SPARQL algebra]] binds the evaluator, which is unchanged.

## Risks / Trade-offs

- **oxilite differences from the setup.** Loading `FROM` files as named graphs is our choice for the run, not a W3C rule. → The report says how each such test was loaded, and a difference is a lead, as [[decisions#SPARQL syntax, extensions and the W3C suite]] already states.
- **A theorem that is close to its definition.** `executeRows_answer` is short, because the proof is in `runQuery_answer`. → The membership theorems carry the new content, and the scenarios test them on the W3C `FROM` cases.

## Open Questions

- Whether the four `FROM` tests show oxilite differences once compared. If they do, the differences are leads for oxilite, not changes to this design.
