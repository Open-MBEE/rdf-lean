---
title: SHACL
order: 10
summary: Reading shapes, validating, the report, the theorems that turn a report into a fact about the data, and the supported constraint components.
---
# SHACL

`leanrdf-shacl` implements SHACL Core: a shapes reader, the semantics as Lean propositions, a validator, and proofs that the validator computes the semantics in both directions. Recursive shapes are validated by a second proven validator under a well-founded fixpoint semantics ([Recursive shapes](#recursive-shapes)). Book chapter [14](/book/shacl/) explains the proofs. The snippets are compiled from `shacl/ShaclTests/Examples.lean`.

## Validate from Lean

```lean
private def shapes : List Shape := (readShapes (ttl "
  :PersonShape a sh:NodeShape ; sh:targetClass :Person ;
    sh:property [ sh:path :name ; sh:minCount 1 ; sh:maxCount 1 ; sh:datatype xsd:string ] ;
    sh:property [ sh:path :knows ; sh:class :Person ] .")).toOption.getD []

private def good : Graph := ttl ":ada a :Person ; :name \"Ada\" ; :knows :alan .
  :alan a :Person ; :name \"Alan\" ."

private def bad : Graph := ttl ":ada a :Person ; :name \"Ada\", \"A. Lovelace\" ; :knows :rex .
  :rex a :Dog ."

#guard (validate good shapes).conforms
#guard (validate bad shapes).results.map (·.component.val) ==
  ["http://www.w3.org/ns/shacl#MaxCountConstraintComponent",
   "http://www.w3.org/ns/shacl#ClassConstraintComponent"]

theorem good_conforms : DataConforms good shapes :=
  (validate_conforms good shapes).1 (by native_decide)

theorem bad_does_not_conform : ¬ DataConforms bad shapes := fun h =>
  absurd ((validate_conforms bad shapes).2 h) (by native_decide)

example : ∀ r ∈ (validate bad shapes).results, Violation bad r := fun _ h => validate_sound _ _ h
```

## The API

| Definition | Meaning |
|---|---|
| `readShapes sg : Except String (List Shape)` | the shapes of a shapes graph that have targets, with the shapes they refer to |
| `validate G S : Report` | `conforms : Bool` and `results : List Result` |
| `Result` | `focus`, `path`, `value`, `source` (the shape), `component`, `severity`, `messages` |
| `Report.toTurtle`, `readReport` | write a report in Turtle (§3.6); read one back, as the W3C tests do |
| `Conforms G s x` | focus node `x` conforms to shape `s` (the semantics) |
| `DataConforms G S` | every focus node of every shape conforms |
| `Violation G r` | the result names a shape and a component that fail at its focus node |
| `ValueNode G p x y`, `valueNodes` | the value nodes of a path, as a relation and computed |

| Theorem | Statement |
|---|---|
| `valueNodes_iff` | `y ∈ valueNodes G p x ↔ ValueNode G p x y` |
| `results_nil` | a focus node has no results exactly when it conforms |
| `validate_conforms` | `(validate G S).conforms = true ↔ DataConforms G S` |
| `validate_sound` | every result of the report is a `Violation` |

## Recursive shapes

A shape may refer to itself, directly or through other shapes. `readShapes` rejects such a shapes graph; `readSchema` reads it into a `Schema`, whose shapes refer to each other by index, and `validateSchema` validates against it. The command line uses `readSchema` and `validateSchema` for every shapes graph.

The semantics (SHACL §3.4 leaves it to implementations) is the well-founded fixpoint of the violation operator, from approximation fixpoint theory: `Typing G Σ x i` is `conforms`, `violates` or `undetermined`. Least violations make a positive cycle conform: two people who know each other and both have a name conform to a shape that requires a name and that everyone known conforms too. A shape that depends negatively on itself, such as `ex:S sh:not ex:S`, can leave a focus node `undetermined`. On shapes without recursion the typing is two-valued and agrees with `Conforms`; when no cycle passes `sh:not`, `sh:xone` or a qualified count's negative side (`stratify?` decides it), nothing is undetermined.

| Definition | Meaning |
|---|---|
| `readSchema sg : Except String Schema` | every shape node reachable from the shapes with targets, once, with references as indices |
| `Schema.ofShapes S` | the schema of a list of tree shapes |
| `Schema.stratify?` | a stratification when no cycle passes a negative or mixed reference |
| `Typing G Σ x i` | `conforms`, `violates` or `undetermined` |
| `SchemaConforms G Σ` | every focus node of every shape conforms |
| `validateSchema G Σ : SchemaReport` | `conforms`, `results`, and `undetermined : List (Term × Nat)` |
| `ViolationR G Σ r` | the result's focus node violates its shape, and the component fails under the typing |

| Theorem | Statement |
|---|---|
| `validateSchema_conforms` | `(validateSchema G Σ).conforms = true ↔ SchemaConforms G Σ` |
| `validateSchema_sound` | every result of the report is a `ViolationR` |
| `validateSchema_undetermined` | a pair is listed exactly when it is a focus pair whose typing is `undetermined` |
| `typingB_eq` | the computed typing equals `Typing` |
| `schemaConforms_ofShapes` | `SchemaConforms G (Schema.ofShapes S) ↔ DataConforms G S` |
| `typing_total_of_stratified` | a stratified schema leaves nothing undetermined |

An undetermined focus node is not a `sh:ValidationResult`, since no component is known to fail. The Turtle report lists it as `[] a lrsh:UndeterminedResult ; sh:focusNode x ; sh:sourceShape s`, with `lrsh:` = `https://volland.github.io/rdf-lean/ns/shacl#`, and a report that does not conform says why on the report node: `lrsh:reason "violation"` when there is a result, `"undetermined"` otherwise.

`leanrdf-shacl validate --data DATA --shapes SHAPES` exits with 0 when the data conforms, 1 when it does not (a violation or an undetermined focus node), and 3 on an input error.

When the shapes and the data come from different files, rename the shapes graph's blank nodes apart first (`renameShapes`, as the command line does), so that the two graphs' blank nodes do not collide.

## Supported

- **Targets:** `sh:targetNode`, `sh:targetClass`, implicit class targets (a shape that is also an `rdfs:Class`), `sh:targetSubjectsOf`, `sh:targetObjectsOf`.
- **Paths:** predicate, sequence, `sh:alternativePath`, `sh:inversePath`, `sh:zeroOrMorePath`, `sh:oneOrMorePath`, `sh:zeroOrOnePath`.
- **Value type:** `sh:class`, `sh:datatype`, `sh:nodeKind`.
- **Cardinality:** `sh:minCount`, `sh:maxCount`.
- **Value range:** `sh:minExclusive`, `sh:minInclusive`, `sh:maxExclusive`, `sh:maxInclusive`, compared as XSD values.
- **String:** `sh:minLength`, `sh:maxLength`, `sh:pattern` with `sh:flags`, `sh:languageIn`, `sh:uniqueLang`.
- **Property pairs:** `sh:equals`, `sh:disjoint`, `sh:lessThan`, `sh:lessThanOrEquals`.
- **Logic:** `sh:not`, `sh:and`, `sh:or`, `sh:xone`.
- **Shapes:** `sh:node`, `sh:property`, `sh:qualifiedValueShape` with `sh:qualifiedMinCount`, `sh:qualifiedMaxCount` and `sh:qualifiedValueShapesDisjoint`.
- **Other:** `sh:closed` with `sh:ignoredProperties`, `sh:hasValue`, `sh:in`, `sh:deactivated`, `sh:severity`, `sh:message`.

All 98 W3C SHACL Core tests pass, and the skip list is empty.

## Not supported

- **Recursive shapes in `readShapes` and `validate`**: the tree reader still rejects them; use `readSchema` and `validateSchema`.
- **SHACL-SPARQL** (`sh:sparql`, SPARQL-based constraint components) and SHACL Advanced Features.
- **Boolean parameters** are on only for the literal `"true"^^xsd:boolean`, as the W3C test `uniqueLang-002` requires. `"1"^^xsd:boolean` does not count.

## Comparing with oxilite

oxilite validates with rudof. `scripts/shacl-oxilite-fixtures.sh` records oxilite's reports on the samples in `shacl/ShaclTests/data/oxilite/`, and `ShaclTests/Oxilite.lean` checks that both engines report the same results: focus node, path and component, result by result. On the recursive sample, oxilite reports a node that knows only itself as violating, where LeanRDF's typing conforms; the test names that one difference.
