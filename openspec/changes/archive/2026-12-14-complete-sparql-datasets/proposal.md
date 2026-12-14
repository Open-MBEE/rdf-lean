## Why

The proven SPARQL evaluator answers a query over a given `Dataset`. `runQuery_answer D q` holds for every `D`. A query's own dataset clauses, `FROM` and `FROM NAMED` (SPARQL 1.1 §13.2), are handled outside the proof today:
- `execute` builds the dataset in a loop over a loader. No definition says which dataset §13.2 asks for, and no theorem says that `execute` builds it.
- `leanrdf-sparql query` passes no loader, so any query with `FROM` fails with `no loader`.
- `scripts/sparql-diff.sh` skips every query with a dataset clause. `sparql/diff-report.md` lists 4 tests as "not compared" for a `FROM` clause: `bindings/graph-from-named-1`, `-2`, `-3` and `construct/constructwhere04`. (It lists 10 more, the subqueries whose data is RDF/XML; `add-rdf-xml` closes those.)

This change defines the dataset of a query by §13.2 and proves that the evaluator answers over it. It loads `FROM` graphs from the command line, and the differential run compares the `FROM` tests. After it and `add-rdf-xml`, every W3C SPARQL 1.1 evaluation test is compared with oxilite.

## What Changes

- `queryDataset D clauses graphs` (new): a pure function, apart from loading, that builds the dataset of §13.2:
  - with no clauses, it is `D`;
  - otherwise, the default graph is the RDF merge of the `FROM` graphs, each renamed apart with `renameApart k`;
  - the named graphs are the `FROM NAMED` graphs, by IRI, each once;
  - with only `FROM NAMED`, the default graph is empty.
- Theorems about it: `queryDataset_nil`, `mem_defaultGraph_queryDataset`, `mem_namedGraph_queryDataset`, `mem_graphNames_queryDataset`, `namedGraph_queryDataset_iso` and `renameApart_injective`.
- `execute` is split into an IO step, which loads the clauses' graphs, and a pure step, `executeRows`, which builds `queryDataset` and runs `Eval.runQuery` on it. New theorem `executeRows_answer`: the rows satisfy `Spec.Answer (queryDataset D sq.dataset graphs) q`.
- `leanrdf-sparql query` resolves a `FROM` or `FROM NAMED` IRI first as a named graph of the `--location` dataset, as oxilite does, and then as a `file:` IRI read by extension. Any other IRI is an input error, exit 3. There is no network access.
- The differential run compares `FROM` queries by loading their graphs into the oxilite store as named graphs. `sparql/diff-report.md` is regenerated.
- The RDF/XML reader, the `rdfxml` skip reason and the 10 RDF/XML subqueries are not part of this change; they moved to `add-rdf-xml`.

## Capabilities

### New Capabilities

None.

### Modified Capabilities

- `sparql-algebra`: the dataset of a query and the evaluator theorem over it.
- `sparql-syntax`: the command line loads `FROM` graphs, and the differential run compares every evaluation test.

## Impact

**Roadmap:** Ontology/verification track, item V6b (the `FROM` part; the RDF/XML part is `add-rdf-xml`). No code dependency on other changes. Archive after `add-rdf-xml`: both modify [[openspec:sparql-syntax#SPARQL command line]] and [[openspec:sparql-syntax#Differential run against oxilite]], and this change's MODIFIED text is written over `add-rdf-xml`'s (RDF/XML data, the subqueries compared). `add-differential-testing` (V5) can add `FROM` clauses to its generators once this lands.

**Code:**
- sparql: `LeanRDFSparql/Dataset.lean` (new: `renameApart`, `queryDataset` and its theorems), `Run.lean` (`loadGraphs`, `executeRows`, `execute`, the loader of `runCommand`), `SparqlTests/Algebra.lean` (pinned axioms), `SparqlTests/Datasets.lean` (new);
- `scripts/SparqlDiff.lean`, `sparql/diff-report.md`;
- docs: `site/content/docs/sparql.md` (no longer "not supported: loading `FROM` graphs from the command line"), the V6b row of `docs/ROADMAP.md`.

**tg.md sections touched:**
- binding decisions: [[decisions#A proven reference evaluator for SPARQL]], [[decisions#SPARQL syntax, extensions and the W3C suite]], [[decisions#LeanRDF is the proof layer for oxilite]], [[decisions#Axiom-clean library]];
- binding constraints: [[constraints#SPARQL algebra]], [[constraints#SPARQL grammar]], [[constraints#RFC 3986 reference resolution]];
- amended decision: [[decisions#SPARQL syntax, extensions and the W3C suite]] (every test compared);
- new decisions: *The dataset of a query is a pure function*, *FROM resolves in the store first, then in files*;
- new constraint: *SPARQL datasets* (SPARQL 1.1 §13).

**Requirements:**
- added: [[openspec:sparql-algebra#Query datasets]], [[openspec:sparql-algebra#Evaluator over the query dataset]];
- modified: [[openspec:sparql-syntax#SPARQL command line]], [[openspec:sparql-syntax#Differential run against oxilite]] (both as they read after `add-rdf-xml`);
- unchanged and relied on: [[openspec:sparql-algebra#Proven evaluator]] (`runQuery_answer`), [[openspec:turtle#IRI resolution]].
