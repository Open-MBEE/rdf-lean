## ADDED Requirements

### Requirement: Query datasets
`Sparql.queryDataset D clauses graphs` SHALL build the dataset of SPARQL 1.1 §13.2: `D` when there is no clause; otherwise a default graph that is the merge of the `FROM` graphs, each renamed apart by `renameApart`, and one named graph per distinct `FROM NAMED` IRI. It SHALL be proven by `queryDataset_nil`, `renameApart_injective`, `mem_defaultGraph_queryDataset`, `mem_graphNames_queryDataset`, `mem_namedGraph_queryDataset` and `namedGraph_queryDataset_iso`.

#### Scenario: FROM replaces the default graph
- **WHEN** `SELECT * FROM <a.ttl> WHERE { ?s ?p ?o }` is built over a dataset whose default graph is non-empty
- **THEN** the query dataset's default graph has exactly the triples of `a.ttl`, and no named graph

#### Scenario: Blank nodes of two FROM graphs stay apart
- **WHEN** `FROM <a.ttl> FROM <b.ttl>` is built and both files use the label `_:x`
- **THEN** the default graph has two distinct blank nodes in their place

#### Scenario: FROM NAMED only gives an empty default graph
- **WHEN** `SELECT ?g ?x FROM NAMED ex:g1 WHERE { GRAPH ?g { ?x ?p ?o } }` is built
- **THEN** the default graph is empty and `graphNames` is `[ex:g1]`

#### Scenario: A repeated FROM NAMED IRI gives one graph
- **WHEN** `FROM NAMED <g.ttl> FROM NAMED <g.ttl>` is built
- **THEN** the named graph `<g.ttl>` is isomorphic to the graph of `g.ttl`

#### Scenario: Dataset theorems are axiom-clean
- **WHEN** the axioms of the six theorems are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

### Requirement: Evaluator over the query dataset
`execute` SHALL load the graphs of a query's dataset clauses and then run the pure `executeRows`, which evaluates the query with `Eval.runQuery` over `queryDataset`. `executeRows_answer` SHALL prove that its rows satisfy `Spec.Answer (queryDataset D sq.dataset graphs) q`, with no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

#### Scenario: The answer theorem covers FROM
- **WHEN** the axioms of `executeRows_answer` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: A CONSTRUCT over FROM
- **WHEN** `construct/constructwhere04` (`CONSTRUCT FROM <data.ttl> WHERE { ?s ?p ?o }`) runs with its files
- **THEN** the result is isomorphic to the W3C expected graph
