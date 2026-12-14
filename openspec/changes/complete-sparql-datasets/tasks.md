## 1. Query datasets

- [x] 1.1 `sparql/LeanRDFSparql/Dataset.lean` (new): `renameApart`, `fromIris`, `namedIris`, `queryDataset`; annotate `[[openspec:sparql-algebra#Query datasets]]`
- [x] 1.2 `queryDataset_nil`, `renameApart_injective`, `mem_defaultGraph_queryDataset`, `mem_graphNames_queryDataset`, `mem_namedGraph_queryDataset`, `namedGraph_queryDataset_iso` (through `Graph.Iso` with the injective renaming); annotate `[[openspec:sparql-algebra#Query datasets]]`
- [x] 1.3 `Run.lean`: `loadGraphs`, `executeRows`, `execute` as load-then-`executeRows`; `executeRows_answer` from `runQuery_answer`; annotate `[[openspec:sparql-algebra#Evaluator over the query dataset]]`

## 2. Command line and differential run

- [x] 2.1 `Run.lean`: the loader of `runCommand` resolves a clause IRI against the store's named graphs, then `file:` IRIs by extension, and otherwise fails with exit 3; annotate `[[openspec:sparql-syntax#SPARQL command line]]`
- [x] 2.2 `scripts/SparqlDiff.lean`: load dataset-clause graphs into the oxilite store as named graphs, drop the "FROM clause" "not compared" exit; regenerate `sparql/diff-report.md` with oxilite; annotate `[[openspec:sparql-syntax#Differential run against oxilite]]`

## 3. Tests

- [x] 3.1 `sparql/SparqlTests/Datasets.lean` (new): one test per scenario of `Query datasets` and `Evaluator over the query dataset`, with `@tg: verifies:: [[openspec:sparql-algebra#<Requirement>#<Scenario>]]`
- [x] 3.2 `SparqlTests/Algebra.lean`: pin with `#guard_msgs` the axioms of `queryDataset_nil`, `renameApart_injective`, `mem_defaultGraph_queryDataset`, `mem_graphNames_queryDataset`, `mem_namedGraph_queryDataset`, `namedGraph_queryDataset_iso` and `executeRows_answer`, beside `runQuery_answer`; annotate the two axiom scenarios
- [x] 3.3 Command-line tests for `FROM` a file, `FROM` a store graph and a remote `FROM` (exit 3); the report scenarios; each with `@tg: verifies:: [[openspec:sparql-syntax#<Requirement>#<Scenario>]]`

## 4. tg.md and docs

- [x] 4.1 Record the decisions *The dataset of a query is a pure function* and *FROM resolves in the store first, then in files* in `tg.md/decisions.md`, with `- motivated_by::` edges to [[decisions#A proven reference evaluator for SPARQL]], [[decisions#LeanRDF is the proof layer for oxilite]], [[constraints#SPARQL algebra]] and the new *SPARQL datasets* constraint, and `- introduced_by::` the change
- [x] 4.2 Add the Constraint *SPARQL datasets* to `tg.md/constraints.md`, with `source:` SPARQL 1.1 Query §13 and `- constrains:: [[openspec:sparql-algebra#Query datasets]] {strength: must}`
- [x] 4.3 Update [[decisions#SPARQL syntax, extensions and the W3C suite]] (every test compared, new counts) with `- changed_by::` the change
- [x] 4.4 `tg.md/simplifications.md`: no section is removed or added, since none records `FROM`
- [x] 4.5 Add `complete-sparql-datasets` to `tg.md/changes.md`; update `site/content/docs/sparql.md` and the V6 row of `docs/ROADMAP.md`
- [x] 4.6 Run `tg check`, `tg ontology check`, `tg trace sparql-algebra --gaps` and `tg trace sparql-syntax --gaps`, and close every gap
