# sparql-algebra Specification

## Purpose
TBD - created by archiving change add-sparql-algebra. Update Purpose after archive.

## Requirements

### Requirement: Algebra
`leanrdf-sparql` SHALL define the SPARQL 1.1 algebra of §18.2 for BGP, Join, LeftJoin, Filter, Union, Graph, Extend, Minus, Table, ToList, OrderBy, Project, Distinct, Reduced and Slice, over the `Dataset` of the core package, with solution mappings as sorted association lists.

#### Scenario: Mapping operations
- **WHEN** `{x ↦ a}` and `{x ↦ a, y ↦ b}` are tested for compatibility and merged
- **THEN** they are compatible and the merge is `{x ↦ a, y ↦ b}`, and `{x ↦ a}` is incompatible with `{x ↦ c}`

### Requirement: Algebra semantics
`Spec.eval` SHALL transcribe the evaluation semantics of §18.5 operator by operator, on solution multisets represented as lists up to permutation, with the BGP semantics given declaratively over the active graph's terms and blank nodes treated as hidden variables.

#### Scenario: OPTIONAL keeps unmatched mappings
- **WHEN** `LeftJoin(BGP(?x a :P), BGP(?x :name ?n), true)` is evaluated on a graph where `:a` and `:b` are persons and only `:a` has a name
- **THEN** the result is `{x ↦ a, n ↦ "A"}` and `{x ↦ b}`

#### Scenario: MINUS without shared variables removes nothing
- **WHEN** `Minus(BGP(?x a :P), BGP(?y a :Q))` is evaluated
- **THEN** the result equals the left side

#### Scenario: Blank nodes in a BGP are hidden variables
- **WHEN** `BGP(?x :knows _:b)` is evaluated on a graph where `:a` knows two people
- **THEN** the result holds `{x ↦ a}` twice

### Requirement: Proven evaluator
`Eval.evalN` SHALL evaluate BGPs by matching triple patterns one at a time, and `Eval.runQuery` SHALL order solutions by a stable sort. It SHALL be proven that `Eval.evalN n D G P` is a permutation of `Spec.evalN n D G P` for every fuel, dataset, active graph and pattern (`EXISTS` included), that ORDER BY returns a sorted list, and that every answer of `Eval.runQuery` satisfies `Spec.Answer`, with no `sorry` and no axiom beyond Lean's standard three.

#### Scenario: Correctness theorem
- **WHEN** the package is built
- **THEN** `eval_perm_spec`, `orderBy_sorted` and `runQuery_answer` are theorems, and `#print axioms` shows only `propext`, `Quot.sound` and `Classical.choice`

#### Scenario: Evaluator and specification agree on small graphs
- **WHEN** both are run on every pattern of the scenario tests
- **THEN** their results are permutations of each other

### Requirement: Expressions
`Expr.eval` SHALL implement SPARQL 1.1 §17 expressions with errors: the logical connectives by the §17.2 tables, `=`, `!=`, `<`, `<=`, `>`, `>=` by RDF term equality and `XsdValue.compare?`, `+`, `-`, `*`, `/` with numeric promotion, `BOUND`, `IF`, `COALESCE`, `IN`, `NOT IN`, `sameTerm`, `isIRI`, `isBlank`, `isLiteral`, `isNumeric`, `STR`, `LANG`, `DATATYPE`, `IRI`, `BNODE`, `STRDT`, `STRLANG`, `langMatches`, `STRLEN`, `SUBSTR`, `UCASE`, `LCASE`, `STRSTARTS`, `STRENDS`, `CONTAINS`, `STRBEFORE`, `STRAFTER`, `CONCAT`, `ENCODE_FOR_URI`, `REGEX`, `REPLACE`, `ABS`, `ROUND`, `CEIL`, `FLOOR`, the XSD casts, and `EXISTS`/`NOT EXISTS`.

#### Scenario: Errors in OR
- **WHEN** `(?unbound = 1) || true` is evaluated
- **THEN** the result is `true`

#### Scenario: Numeric promotion in FILTER
- **WHEN** `FILTER(?v > 1.5)` is applied to `"2"^^xsd:integer` and `"1"^^xsd:integer`
- **THEN** only the first passes

### Requirement: Regular expressions
`LeanRDF.Text.Regex` SHALL match the XPath regular expressions used by `REGEX`, `REPLACE` and `sh:pattern`: character classes and escapes, quantifiers with bounds, groups, alternation, anchors, and the flags `i`, `s`, `m` and `x`.

#### Scenario: Case-insensitive match
- **WHEN** `REGEX("Alice", "^ali", "i")` is evaluated
- **THEN** the result is `true`

#### Scenario: Bounded quantifiers
- **WHEN** `[0-9]{3}-[0-9]{2}` is matched against `123-45` and `12-345`
- **THEN** the first matches and the second does not

### Requirement: Triple terms in evaluation
The algebra and the proven evaluator SHALL treat a triple term as an opaque RDF term: a BGP variable SHALL bind to it, a constant triple term in a pattern SHALL match by term equality, `sameTerm` and `=` SHALL compare it by term equality, `isIRI`, `isBlank`, `isLiteral` and `isNumeric` SHALL be false on it, and `STR`, `LANG` and `DATATYPE` SHALL be errors on it. The correctness theorem of the evaluator SHALL keep its statement. SPARQL 1.2 syntax and functions (`TRIPLE`, `isTRIPLE`, `SUBJECT`, `PREDICATE`, `OBJECT`, reifier patterns) are out of scope.

#### Scenario: A variable binds a triple term
- **WHEN** `SELECT ?t WHERE { ?r rdf:reifies ?t }` is evaluated over `{ex:r rdf:reifies <<( ex:a ex:p ex:b )>>}`
- **THEN** the one solution binds `?t` to the triple term

#### Scenario: Term tests on a triple term
- **WHEN** `isIRI(?t)`, `isLiteral(?t)` and `STR(?t)` are evaluated with `?t` bound to a triple term
- **THEN** the first two are `false` and the third is an error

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
