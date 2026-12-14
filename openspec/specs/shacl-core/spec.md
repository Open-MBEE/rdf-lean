# shacl-core Specification

## Purpose
TBD - created by archiving change add-shacl-core. Update Purpose after archive.

## Requirements

### Requirement: Shapes
`Shacl.readShapes` SHALL read a shapes graph into node and property shapes with their targets (`sh:targetNode`, `sh:targetClass`, implicit class targets, `sh:targetSubjectsOf`, `sh:targetObjectsOf`), paths, Core constraint components, `sh:deactivated`, severities and messages, and SHALL report an error for a recursive shape or an ill-formed shape.

#### Scenario: Property shape with a path
- **WHEN** a node shape targeting `ex:Person` with a property shape on `ex:knows/ex:name` and `sh:minCount 1` is read
- **THEN** the shape has the class target, a sequence path and the `minCount` component

#### Scenario: Recursion is rejected
- **WHEN** a shape refers to itself through `sh:node`
- **THEN** reading returns an error

### Requirement: SHACL Core semantics
`Shacl.Conforms` SHALL define, for every SHACL Core component (`class`, `datatype`, `nodeKind`, `minCount`, `maxCount`, `minExclusive`, `minInclusive`, `maxExclusive`, `maxInclusive`, `minLength`, `maxLength`, `pattern`, `languageIn`, `uniqueLang`, `equals`, `disjoint`, `lessThan`, `lessThanOrEquals`, `not`, `and`, `or`, `xone`, `node`, `property`, `qualifiedValueShape` with its min, max and disjointness, `closed` with `ignoredProperties`, `hasValue` and `in`), when a focus node conforms, following SHACL §4, with value nodes given by the inductive path relation `ValueNode`.

#### Scenario: Class membership follows subClassOf
- **WHEN** `ex:a a ex:Student`, `ex:Student rdfs:subClassOf ex:Person` and `sh:class ex:Person` is checked on `ex:a`
- **THEN** `ex:a` conforms

#### Scenario: Qualified shapes disjointness
- **WHEN** a hand with `sh:qualifiedValueShapesDisjoint true` has a finger that conforms to both the thumb and the finger sibling shapes
- **THEN** that finger counts for neither, and the hand does not conform

### Requirement: Proven validator
`Shacl.validate` SHALL compute a validation report, and it SHALL be proven that the report conforms exactly when every target focus node conforms to its shape (`validate_conforms`), that every reported result is a real violation (`validate_sound`), and that computed value nodes are exactly those of `ValueNode` (`valueNodes_iff`), with no `sorry` and only Lean's standard axioms.

#### Scenario: Correctness theorems
- **WHEN** the package is built
- **THEN** the three theorems hold, and `#print axioms` shows only `propext`, `Quot.sound` and `Classical.choice`

#### Scenario: A minCount violation
- **WHEN** a person without `ex:name` is validated against `sh:minCount 1` on `ex:name`
- **THEN** the report does not conform and holds one result with that focus node, path and `sh:MinCountConstraintComponent`

### Requirement: SHACL W3C conformance
`lake test` in `shacl/` SHALL run the W3C SHACL Core tests with both `validate` and `validateSchema`, and compare each report with the expected one up to blank-node renaming. Every test SHALL pass unless the skip list names it with a reason from `sparql` or `rdfs-entailment`, and a listed test that passes SHALL fail the run.

#### Scenario: Core tests
- **WHEN** the core manifests run
- **THEN** every test not on the skip list passes with both validators, and the skip list has no passing test

#### Scenario: Recursion is no longer a skip reason
- **WHEN** a skip-list line gives the reason `recursive`
- **THEN** the run fails, naming the reason as not allowed

### Requirement: SHACL command line and oxilite comparison
`lake exe leanrdf-shacl validate --data DATA --shapes SHAPES` SHALL read the shapes with `readSchema`, validate with `validateSchema`, print the report in Turtle with each undetermined focus node as an `lrsh:UndeterminedResult`, and exit with 0 when the data conforms, 1 on a violation or an undetermined node, with `lrsh:reason` saying which, and 3 on an input error. Recorded oxilite results SHALL agree with LeanRDF's, or each difference SHALL be recorded in `tg.md`.

#### Scenario: Validate from the command line
- **WHEN** the sample data with one missing name is validated
- **THEN** the report has one result and the exit code is 1

#### Scenario: Undetermined from the command line
- **WHEN** data with `ex:a` is validated against `ex:S sh:targetNode ex:a ; sh:not ex:S`
- **THEN** the report has `sh:conforms false`, `lrsh:reason "undetermined"`, no `sh:ValidationResult`, one `lrsh:UndeterminedResult` for `ex:a`, and the exit code is 1

#### Scenario: Agreement with oxilite
- **WHEN** the recorded oxilite results are compared with LeanRDF's reports
- **THEN** they agree on every sample, or the test names a documented difference

### Requirement: Triple terms in validation
`Shacl.Conforms` and the proven validator SHALL treat a triple term as a value node of no node kind: `sh:nodeKind` SHALL never be satisfied by it, `sh:datatype`, the range components, `sh:minLength`, `sh:maxLength`, `sh:pattern` and `sh:languageIn` SHALL be violated by it, and `sh:hasValue`, `sh:in`, `sh:equals` and `sh:disjoint` SHALL compare it by term equality. The correctness theorems SHALL keep their statements. SHACL 1.2 features for triple terms are out of scope.

#### Scenario: nodeKind rejects a triple term
- **WHEN** a shape `sh:property [ sh:path rdf:reifies ; sh:nodeKind sh:BlankNodeOrIRI ]` is checked on `ex:r rdf:reifies <<( ex:a ex:p ex:b )>>`
- **THEN** the report has one `sh:NodeKindConstraintComponent` result with the triple term as value

#### Scenario: hasValue matches a triple term
- **WHEN** `sh:hasValue <<( ex:a ex:p ex:b )>>` is checked on the same data
- **THEN** `ex:r` conforms

### Requirement: Shape schemas
`Shacl.readSchema` SHALL read every shapes graph, recursive or not, into a `Schema`: one `RShape` per shape node, with shape references held as indices into the schema. It SHALL report an ill-formed shape as `readShapes` does. `Schema.ofShapes` SHALL build the schema of a list of tree shapes. `readShapes` SHALL keep rejecting recursive shapes.

#### Scenario: A self-referencing shape is read
- **WHEN** `ex:S a sh:NodeShape ; sh:targetNode ex:a ; sh:node ex:T . ex:T sh:node ex:S .` is read with `readSchema`
- **THEN** the schema has two shapes, each with one `node` reference to the other's index

#### Scenario: An ill-formed shape is still an error
- **WHEN** a shape with `sh:minCount "two"` is read with `readSchema`
- **THEN** reading returns an error naming the literal

### Requirement: Shape reference polarity
Each occurrence of a shape reference SHALL have a polarity: positive in `sh:node`, `sh:property`, `sh:and`, `sh:or`, the shape under `sh:qualifiedMinCount` and the siblings under `sh:qualifiedMaxCount`; negative in `sh:not`, the shape under `sh:qualifiedMaxCount` and the siblings under `sh:qualifiedMinCount`; mixed in `sh:xone`. `Schema.Stratified` SHALL hold when no cycle passes a negative or mixed edge; `stratify?` SHALL decide it (`stratify?_sound`, `stratify?_complete`).

#### Scenario: Positive recursion is stratified
- **WHEN** `ex:PersonShape sh:property [ sh:path ex:knows ; sh:node ex:PersonShape ]` is read
- **THEN** `stratify?` returns a stratification

#### Scenario: Recursion through negation is not stratified
- **WHEN** `ex:S sh:not ex:S` is read
- **THEN** `stratify?` returns `none`

#### Scenario: Siblings under a qualified maximum are positive
- **WHEN** `ex:S` has two property shapes on `ex:p` with `sh:qualifiedValueShapesDisjoint true`, one with `sh:qualifiedValueShape ex:Q ; sh:qualifiedMaxCount 1`, the other with `sh:qualifiedValueShape ex:S ; sh:qualifiedMinCount 0`
- **THEN** both references to `ex:S` are positive, the references to `ex:Q` are negative, and `stratify?` returns a stratification

#### Scenario: Recursion through xone is not stratified
- **WHEN** `ex:S sh:xone ( ex:S ex:T )` is read
- **THEN** the reference to `ex:S` gets a positive and a negative edge, and `stratify?` returns `none`

### Requirement: Recursive shape semantics
`Shacl.Typing G Σ x i` SHALL give `conforms`, `violates` or `undetermined`: the well-founded fixpoint, by approximation fixpoint theory, of the schema's violation operator `violOp`, which SHALL be proven monotone in positive and antitone in negative references (`violOp_mono`, `violOp_anti`). `SchemaConforms G Σ` SHALL hold when every focus node of every shape conforms.

#### Scenario: Positive cycles conform
- **WHEN** `ex:a ex:knows ex:b . ex:b ex:knows ex:a . ex:a ex:name "A" . ex:b ex:name "B" .` is checked against a `PersonShape` targeting `ex:a` that requires `sh:minCount 1` on `ex:name` and `sh:node ex:PersonShape` on `ex:knows`
- **THEN** `Typing` gives `conforms` for `ex:a` and `ex:b`

#### Scenario: A violation propagates along a cycle
- **WHEN** the same data lacks `ex:b ex:name "B"`
- **THEN** `Typing` gives `violates` for both `ex:b` and `ex:a`

#### Scenario: Self-negation is undetermined
- **WHEN** `ex:S sh:targetNode ex:a ; sh:not ex:S` is checked
- **THEN** `Typing` gives `undetermined` for `ex:a`

#### Scenario: Maximal typing under stratified negation
- **WHEN** `ex:S1 sh:node ex:S1`, `ex:S2 sh:not ex:S1` and `ex:S2 sh:targetNode ex:x` are checked
- **THEN** `Typing` gives `conforms` for `ex:x` and `ex:S1`, and `violates` for `ex:x` and `ex:S2`

### Requirement: Agreement with the tree semantics
It SHALL be proven that on `Schema.ofShapes S` the typing is two-valued and equals `Conforms` (`typing_ofShapes`, `schemaConforms_ofShapes : SchemaConforms G (Schema.ofShapes S) ↔ DataConforms G S`); that a stratified schema has no undetermined pair (`typing_total_of_stratified`) and gets the stratum-wise greatest fixpoint (`typing_stratified_greatest`); and that a total typing is a supported model (`typing_supported`).

#### Scenario: Agreement theorems are axiom-clean
- **WHEN** the axioms of `typing_ofShapes`, `schemaConforms_ofShapes`, `typing_total_of_stratified`, `typing_stratified_greatest` and `typing_supported` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: Both validators agree on tree shapes
- **WHEN** every W3C SHACL Core test is validated with `validate` on `readShapes` and with `validateSchema` on `readSchema`
- **THEN** the two reports have the same results, and no undetermined focus node

### Requirement: Proven schema validator
`Shacl.validateSchema G Σ` SHALL return results and undetermined focus nodes, computed over the graph's terms and the target nodes. It SHALL be proven that the report conforms exactly when `SchemaConforms G Σ` (`validateSchema_conforms`), that every result is a `ViolationR` (`validateSchema_sound`), and that the undetermined list is exact (`validateSchema_undetermined`).

#### Scenario: Schema validator theorems are axiom-clean
- **WHEN** the axioms of `validateSchema_conforms`, `validateSchema_sound`, `validateSchema_undetermined` and `typingB_eq` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: A recursive violation is reported at the focus node
- **WHEN** the cycle without `ex:b ex:name` is validated with `validateSchema`
- **THEN** the report does not conform, has one `sh:NodeConstraintComponent` result with focus node `ex:a`, path `ex:knows` and value `ex:b`, and no undetermined node

#### Scenario: The theorem is obtained for a recursive example
- **WHEN** the positive-cycle example is checked in a Lean test with `native_decide`
- **THEN** a theorem `SchemaConforms G Σ` is obtained for it

### Requirement: SHACL JSON verdict
`leanrdf-shacl validate … --json` SHALL print the report as one JSON object in the verdict vocabulary of `leanrdf-check`, with the same exit codes: `proven` (0) when the data conforms, `rejected` (1) otherwise, with its results, its undetermined focus nodes and the theorems they stand for; an input error SHALL be the `input-error` verdict (3). Without `--json` the output SHALL be unchanged.

#### Scenario: JSON verdict of a violation
- **WHEN** the sample data with one missing name is validated with `--json`
- **THEN** the output is a JSON object with `verdict` `rejected`, `exit` 1, `conforms` false, one result for `ex:bob`, and `validateSchema_sound` among its theorems, and the exit code is 1

#### Scenario: JSON input error
- **WHEN** a missing file is validated with `--json`
- **THEN** the output is a JSON object with `verdict` `input-error` and the exit code is 3
