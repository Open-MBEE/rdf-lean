## 1. Presentations

- [x] 1.1 `LeanRDF/Model/Presentation.lean`: the kinds `integer`, `decimal`, `boolean`, `dateTime` with their names; `kindOfLitOver ds` and `litNormalOver ds` with `kindOfLitOver_nil` and `litNormalOver_nil` (both by `rfl`); `WellFormedOver ds` and `WellFormed := WellFormedOver []`; update the doc comment and the `@tg: implements:: [[openspec:countermodels#Model presentations]]` annotation
- [x] 1.2 `LeanRDF/Model/Interp.lean`: `Presentation.dinterpOver ds`, with the three `IL_xsd_*` fields proven; `LeanRDF/Model/Index.lean`: the indexed forms and their `_eq` lemmas

## 2. Checking

- [x] 2.1 `LeanRDF/Model/Lift.lean`: the class condition for each `d ∈ ds` and `rdfs:Datatype`, with lifting lemmas through kind purity
- [x] 2.2 `LeanRDF/Model/Check.lean`: `checkCountermodelOver`, `checkCountermodelOver_sound_simple`, `_rdf`, `_rdfs`, `checkCountermodelOver_consistent`; annotate with `@tg: implements:: [[openspec:countermodels#Countermodels over recognized datatypes]]`; leave `checkCountermodel` and its theorems unchanged
- [x] 2.3 `LeanRDF/Model/Canonical.lean`: the finder works on `g.vnorm ds` and `q.vnorm ds` and gives every literal of the normalized query its own sort
- [x] 2.4 `LeanRDF/Model/Json.lean`: the new kind names and the optional `datatypes` field, a missing field read as `[]`; annotate with `@tg: implements:: [[openspec:countermodels#Countermodel format over recognized datatypes]]`
- [x] 2.5 Check that every recorded countermodel reads with `datatypes = []` and is still accepted by `checkCountermodel`, without regenerating it

## 3. Command line and suite

- [x] 3.1 `check/`: `--datatypes` for countermodels through `checkCountermodelOver`; `datatypesNote` names D₀ and `ds`; update the `@tg: implements:: [[openspec:certificate-check#Recognized datatypes option]]` annotation's scope
- [x] 3.2 `elpi/BridgeTests/Countermodel.lean`: run negative tests over their `ds`; keep the annotations for `countermodels#Negative entailment conformance`

## 4. Tests

- [x] 4.1 `Tests/Model/Countermodels.lean`: one test per scenario of `Countermodels over recognized datatypes`, `Countermodel format over recognized datatypes` and the two new scenarios of `Model presentations`, each with `@tg: verifies:: [[openspec:countermodels#<Requirement>#<Scenario>]]` directly above it
- [x] 4.2 `elpi/BridgeTests/Countermodel.lean`: the scenario *Positive datatype tests are never refuted* of `Negative entailment conformance`, with its `@tg: verifies::` annotation directly above it
- [x] 4.3 `check/CheckTests/`: the scenario *A countermodel is refuted over its datatypes* of `Recognized datatypes option`, with its `@tg: verifies::` annotation directly above it
- [x] 4.4 `Tests/Core/Axioms.lean`: pin the axioms of the three `checkCountermodelOver_sound_*` theorems and `checkCountermodelOver_consistent`; check that the pins of `checkCountermodel_sound_*` are unchanged

## 5. Docs and tg.md

- [x] 5.1 `site/content/docs/countermodels.md`, `cli.md`: kinds over `ds`, `checkCountermodelOver`, and what REFUTED means over `ds`
- [x] 5.2 Record in `tg.md/decisions.md` the decisions of `design.md`: *Literal kinds depend on the recognized datatypes* (`- motivated_by:: [[decisions#Countermodels as finite presentations]]`), *Countermodels over recognized datatypes* (`- motivated_by:: [[decisions#Sort-level conditions with lifting lemmas]]`) and *The finder works on normalized graphs* (`- motivated_by:: [[decisions#Elpi finds, Lean checks]]`), each with an `introduced_by` edge to the section `add-datatype-countermodels` that task 5.4 adds to `tg.md/changes.md`
- [x] 5.3 Amend [[decisions#REFUTED is relative to the recognized datatypes]] (a REFUTED verdict names `ds`; it also refutes over every subset and over D₀); add `- constrains::` edges with `{strength: must}` from [[constraints#RDF 1.2 RDF interpretations]] and [[constraints#W3C negative entailment tests]] to the requirements listed under Constraints in `design.md`
- [x] 5.4 Add `add-datatype-countermodels` to `tg.md/changes.md`
- [x] 5.5 Run `tg check`, `tg ontology check`, `tg trace countermodels --gaps` and `tg trace certificate-check --gaps`, and close every gap
