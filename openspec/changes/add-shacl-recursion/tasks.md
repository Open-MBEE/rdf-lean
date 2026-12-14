## 1. Schemas and polarity

- [x] 1.1 `shacl/LeanRDFShacl/Schema.lean` (new): `RShape`, `RComponent` (the components of `Component` with `Nat` references), `Schema`, `Schema.subshapes`, `Schema.idx`, `Schema.ofShapes`; annotate with `@tg: implements:: [[openspec:shacl-core#Shape schemas]]`
- [x] 1.2 `readSchema` in `Read.lean`: read every shape node reachable from the targets once, sharing the component reading with `readShape`; keep `readShapes` and its recursion error unchanged; annotate `[[openspec:shacl-core#Shape schemas]]`
- [x] 1.3 `Polarity` (`pos`, `neg`, `mixed`), `Schema.refs` with one edge per occurrence (qualified shape and siblings with opposite polarities, `sh:xone` operands mixed), `Schema.Stratified`, `stratify?`, `stratify?_sound` and `stratify?_complete`; annotate `[[openspec:shacl-core#Shape reference polarity]]`

## 2. Semantics

- [x] 2.1 `shacl/LeanRDFShacl/Fixpoint.lean` (new): `Assign`, `lfp` by Knaster–Tarski, `CompHoldsR` and its list companions, `violOp`, `violOp_mono`, `violOp_anti`, `stable`, `certain`, `possible`, `Truth3`, `Typing`, `IsFocusR`, `SchemaConforms`, `ViolationR`; annotate `[[openspec:shacl-core#Recursive shape semantics]]`
- [x] 2.2 `typing_ofShapes`, `schemaConforms_ofShapes`, `typing_total_of_stratified`, `typing_stratified_greatest`, `typing_supported` (with `IsSupported`, Corman et al.'s supported model); annotate `[[openspec:shacl-core#Agreement with the tree semantics]]`

## 3. Schema validator

- [x] 3.1 `shacl/LeanRDFShacl/ValidateSchema.lean` (new): the domain `D`, the finite `lfp` iteration, `typingB`, `resultsR`, `validateSchema` returning `results` and `undetermined`, with `GIdx` built once; annotate `[[openspec:shacl-core#Proven schema validator]]`
- [x] 3.2 `shacl/LeanRDFShacl/CorrectSchema.lean` (new): `violOp_local`, the iteration lemmas, `typingB_eq`, `validateSchema_conforms`, `validateSchema_sound`, `validateSchema_undetermined`; annotate `[[openspec:shacl-core#Proven schema validator]]`
- [x] 3.3 Leave `Conforms`, `validate`, `results_nil`, `validate_conforms`, `validate_sound` and `valueNodes_iff` and their statements untouched; check that their pinned axioms in `ShaclTests/Axioms.lean` do not change

## 4. Report and command line

- [x] 4.1 `Report.lean`: write undetermined pairs as `lrsh:UndeterminedResult` with `sh:focusNode` and `sh:sourceShape`; `lrsh:reason` on the report node; `Run.lean`: `readSchema`, `validateSchema`, exit 1 for an undetermined focus node (no new exit code); annotate `[[openspec:shacl-core#SHACL command line and oxilite comparison]]`
- [x] 4.2 Record oxilite results for a recursive sample in `ShaclTests/data/oxilite/`, or record each difference in `tg.md`

## 5. Write gate

- [x] 5.1 `gate/LeanRDFGate/Admit.lean`: `Input.schema : Schema`, `Checks.report` from `validateSchema`, undetermined focus nodes in the rejection; restate `admit_conforms` and `reject_sound`; add `admit_conforms_shapes` and `violationR_ofShapes`; annotate `[[openspec:write-gate#Admission decision]]` and `[[openspec:write-gate#Admission soundness]]`
- [x] 5.2 `gate/LeanRDFGate/Cli.lean`: read the shapes with `readSchema`, print undetermined focus nodes among the reasons and in `--json`; annotate `[[openspec:write-gate#Rejection reports]]`
- [x] 5.3 `GateTests/Scenarios.lean`: move `shapesOf` to `readSchema`; check that `examples/write-gate/` outputs are unchanged

## 6. Tests

- [x] 6.1 `shacl/ShaclTests/Recursion.lean` (new): one test per scenario of `Shape schemas`, `Shape reference polarity` and `Recursive shape semantics`, each with `@tg: verifies:: [[openspec:shacl-core#<Requirement>#<Scenario>]]` directly above it
- [x] 6.2 `ShaclTests/Axioms.lean`: pin with `#guard_msgs` the axioms of `violOp_mono`, `violOp_anti`, `typing_ofShapes`, `schemaConforms_ofShapes`, `typing_total_of_stratified`, `typing_stratified_greatest`, `typing_supported`, `typingB_eq`, `validateSchema_conforms`, `validateSchema_sound` and `validateSchema_undetermined`; annotate `[[openspec:shacl-core#Agreement with the tree semantics#Agreement theorems are axiom-clean]]` and `[[openspec:shacl-core#Proven schema validator#Schema validator theorems are axiom-clean]]`
- [x] 6.3 Obtain `SchemaConforms G Σ` for the positive-cycle example with `native_decide` (in tests only), and test the recursive violation report; annotate the two other scenarios of `[[openspec:shacl-core#Proven schema validator]]`
- [x] 6.4 `ShaclTests/W3C.lean`: run both validators and compare their reports; drop `recursive` from `allowedReasons` and from `data/skip.txt`'s header; annotate the scenarios of `[[openspec:shacl-core#SHACL W3C conformance]]` and `[[openspec:shacl-core#Agreement with the tree semantics#Both validators agree on tree shapes]]`
- [x] 6.5 Command-line tests for exit 1 on a violation and exit 1 with `lrsh:reason "undetermined"`; annotate the scenarios of `[[openspec:shacl-core#SHACL command line and oxilite comparison]]`
- [x] 6.6 `GateTests/`: one test per scenario of `Admission decision` and `Rejection reports`, and the pinned axioms of `admit_conforms`, `admit_conforms_shapes`, `reject_sound` and `violationR_ofShapes`, each with `@tg: verifies:: [[openspec:write-gate#<Requirement>#<Scenario>]]`

## 7. tg.md and docs

- [x] 7.1 Record the decisions *Recursive shapes by the well-founded violation fixpoint*, *Schemas beside trees*, *A finite domain for the computation*, *Undetermined is a third outcome, not a violation* and *The gate rejects undetermined focus nodes* in `tg.md/decisions.md`, with `- motivated_by::` edges to [[constraints#SHACL Core]], [[decisions#SHACL Core with a validator proven against its semantics]], [[decisions#Fast trusted code proven equal to its specification]], [[decisions#Axiom-clean library]] and [[decisions#Admission is a pure function with theorems]], and `- introduced_by::` the change; add `- amends::` from the first to [[decisions#SHACL Core with a validator proven against its semantics]], whose "a recursive shape is a read error" no longer holds for `readSchema`
- [x] 7.2 Add the Constraint *Approximation fixpoint theory for recursive SHACL* to `tg.md/constraints.md` (`source:` Bogaerts and Jakubowski 2021) with `- constrains:: [[openspec:shacl-core#Recursive shape semantics]] {strength: must}`; add `- constrains:: [[openspec:shacl-core#Agreement with the tree semantics]] {strength: must}` to [[constraints#SHACL Core]]
- [x] 7.3 Remove [[simplifications#Recursive shapes are rejected]] from `tg.md/simplifications.md`, keeping its second paragraph's notes on term checks in a narrowed section if they are not recorded elsewhere; add *Recursive shapes by a chosen fixpoint semantics* (`source:: SHACL §3.4`, `impact:: scope`, `- deviates_from:: [[constraints#SHACL Core]]`, `- explained_by::` the first new decision); fix every link to the removed section
- [x] 7.4 Add `add-shacl-recursion` to `tg.md/changes.md`; update `site/content/docs/shacl.md` (semantics, exit codes, `lrsh:`) and the O4 and F18 rows of `docs/ROADMAP.md`
- [x] 7.5 Run `tg check`, `tg ontology check`, `tg trace shacl-core --gaps` and `tg trace write-gate --gaps`, and close every gap
