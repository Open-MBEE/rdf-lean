## 1. Order

- [x] 1.1 `LeanRDF/Xsd/DateTime.lean`: `DateTime.compare?_spec` against a transcription of the XSD 1.1 partial order
- [x] 1.2 `LeanRDF/Xsd/Compare.lean`: `DValue.Lt`, `DValue.compare?`, `DValue.compare?_spec`; annotate `DValue.compare?` with `@tg: implements:: [[openspec:xsd-values#Semantic value order]]`

## 2. Guard

- [x] 2.1 `LeanRDF/Entailment/Rule.lean`: `CmpOp`, `GArg`, `Guard.valueCompare`; extend `Guard.Holds`, `Guard.check`, `Guard.check_sound`; annotate with `@tg: implements:: [[openspec:rdfs-entailment#Value comparison guards]]`
- [x] 2.2 `LeanRDF/Cert/Envelope.lean`: the `Guard.render` case `valueCompare(<op>, <arg>, <arg>)`; extend the `#guard` of `add-datatype-rules` in `Tests/Cert/Envelope.lean` that renderings of distinct guards differ, and check that `rulesDigest` of `rdfsRules`, `rdfRules` and `owlRules` is unchanged
- [x] 2.3 `elpi/LeanRDFElpi/Codegen.lean`: `guardGoal` turns `valueCompare` into a lookup in `rdf.cmp-<op>`; the bridge fills it for same-kind pairs of input literals, only when a rule uses the guard
- [x] 2.4 `LeanRDF/Cert/Datalog.lean`: if `shrink-trusted-base` (V2) has landed, export `valueCompare op` as `valueCompare_<op>/2` with facts for the pairs `Guard.check` accepts; otherwise it is dropped with the other guards

## 3. Tests

- [x] 3.1 `Tests/Xsd/Values.lean`: one test per scenario of `Semantic value order`, each with `@tg: verifies:: [[openspec:xsd-values#Semantic value order#<Scenario>]]` directly above it
- [x] 3.2 `Tests/Entailment/`: one test per scenario of `Value comparison guards`, each with `@tg: verifies:: [[openspec:rdfs-entailment#Value comparison guards#<Scenario>]]` directly above it
- [x] 3.3 `Tests/Core/Axioms.lean`: pin the axioms of `DValue.compare?_spec`, `DateTime.compare?_spec` and `Guard.check_sound`

## 4. Docs and tg.md

- [x] 4.1 `site/content/docs/entailment.md`: comparison guards, their meaning over values, and that they are for domain rules
- [x] 4.2 Record in `tg.md/decisions.md` the decisions of `design.md`: *Comparison guards over exact values* (`- motivated_by:: [[constraints#XSD datatypes]]`) and *Comparison facts precomputed outside Elpi* (`- motivated_by:: [[constraints#cmp_term orders only numbers and strings]]`), each with an `introduced_by` edge to the section `add-value-comparison-guards` that task 4.3 adds to `tg.md/changes.md`; add `- constrains::` edges with `{strength: must}` from [[constraints#XSD datatypes]] to `xsd-values#Semantic value order`
- [x] 4.3 Add `add-value-comparison-guards` to `tg.md/changes.md`
- [x] 4.4 Run `tg check`, `tg ontology check`, `tg trace xsd-values --gaps` and `tg trace rdfs-entailment --gaps`, and close every gap
