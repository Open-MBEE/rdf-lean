## 1. Values

- [x] 1.1 New `LeanRDF/Xsd/Recognized.lean`: `DType` with `DType.iri`, `DValue`, `Literal.dvalue?` matching the five IRIs before calling `Literal.value?` and returning `none` for an `xsd:string` that fails `Xsd.isStringLexical` (move `Xsd.isXmlChar` and `Xsd.isStringLexical` to `LeanRDF/Core/Literal.lean` unless `tighten-lexical-checks` already did), `DValue.InSpace` with a decision procedure; annotate `Literal.dvalue?` with `@tg: implements:: [[openspec:xsd-values#Recognized datatypes and their values]]`
- [x] 1.2 `LeanRDF/Xsd/Lexical.lean`: prove that every decimal `parseDecimal` returns has a finite expansion, so `canonicalDecimal?` is `some` on it
- [x] 1.3 `LeanRDF/Xsd/DateTime.lean`: `DateTime.parse_canonical`, including the `24:00:00` case; if it does not close, drop `dateTime` from `DType` and record it under task 4.3
- [x] 1.4 `LeanRDF/Xsd/Recognized.lean`: `Literal.vcanon`, `Literal.dvalue?_vcanon`, `Literal.vcanon_eq_iff`; annotate `vcanon` with `@tg: implements:: [[openspec:xsd-values#Canonical literals of values]]`

## 2. Semantics

- [x] 2.1 New `LeanRDF/Semantics/Xsd.lean`: `XsdInterp ds` with `IL_xsd_none`, `IL_xsd_some`, `IL_xsd_eq`; annotate with `@tg: implements:: [[openspec:rdf-semantics#XSD interpretations]]`
- [x] 2.2 `XsdRDFConditions`, `XsdRDFSConditions`, `XsdInterp.IsRDF`, `XsdInterp.IsRDFS`, and the core predicate `XsdCore ds` on `SimpleInterp` with `IsRDF.toCore` and `IsRDFS.toCore`; annotate with `@tg: implements:: [[openspec:rdf-semantics#XSD semantic conditions]]`
- [x] 2.3 `Graph.DEntailsOver`, `RDFEntailsOver`, `RDFSEntailsOver`; `DEntails.over`, `RDFEntails.over`, `RDFSEntails.over`, the three `.mono` lemmas and `RDFEntailsOver.toRDFS`; annotate with `@tg: implements:: [[openspec:rdf-semantics#Entailment over recognized datatypes]]`
- [x] 2.4 `Literal`- and `Term`-level `vnorm`, `Graph.vnorm`, `XsdInterp.satisfies_vnorm`; annotate with `@tg: implements:: [[openspec:rdf-semantics#Value normalization]]`
- [x] 2.5 `Tests/Semantics/SmallModel.lean`: a parameter `ds` that interprets well-typed literals of `ds` as their `vcanon`; check that `ds = []` is definitionally today's model and that `owl/OwlTests/Model.lean` builds unchanged
- [x] 2.6 New `Tests/Semantics/XsdModel.lean`: the RDFS `XsdInterp` over five datatypes, the satisfied graph and the non-entailment, kernel proofs without `native_decide`; annotate the model with `@tg: implements:: [[openspec:rdf-semantics#XSD semantics is not vacuous]]`

## 3. Tests

- [x] 3.1 `Tests/Xsd/Values.lean`: one test per scenario of `Recognized datatypes and their values` (including *Derived integer types are not recognized*), `Ill-typed strings have no value` and `Canonical literals of values`, each with `@tg: verifies:: [[openspec:xsd-values#<Requirement>#<Scenario>]]` directly above it
- [x] 3.2 `Tests/Semantics/XsdModel.lean` and `Tests/Semantics/Basics.lean`: one test per scenario of the five added `rdf-semantics` requirements (including *Unrecognized datatypes are not equated*), each with its `@tg: verifies::` annotation directly above it
- [x] 3.3 `Tests/Core/Axioms.lean`: pin the axioms of `Literal.dvalue?_vcanon`, `Literal.vcanon_eq_iff`, `DateTime.parse_canonical`, `XsdInterp.satisfies_vnorm`, `DEntails.over`, `RDFEntails.over`, `RDFSEntails.over` and the three `.mono` lemmas
- [x] 3.4 Check that every existing theorem pinned in `Tests/Core/Axioms.lean` keeps its statement and its axioms

## 4. Docs and tg.md

- [x] 4.1 `site/content/docs/entailment.md`: recognized datatypes, `XsdInterp` and the `Over` relations, and that the base relations stay over D₀
- [x] 4.2 Record in `tg.md/decisions.md` the decisions of `design.md`: *Recognized datatypes as a parameter of a separate interpretation* (`- motivated_by:: [[constraints#RDF 1.2 RDF interpretations]] {weight: primary}`, `- amends:: [[decisions#Three recognized datatypes with abstract values]]`), *Values only for the five recognized IRIs* (`- motivated_by:: [[constraints#XSD datatypes]]`), *Value equality as a relation on literals* (`- motivated_by:: [[constraints#XSD datatypes]]`), *Canonical literals as values* (`- motivated_by:: [[decisions#Exact XSD values with proven canonical forms]]`) and *rdf:JSON stays unrecognized* (`- motivated_by:: [[decisions#Axiom-clean library]]`), each with an `introduced_by` edge to the section `add-d-entailment` that task 4.4 adds to `tg.md/changes.md`; amend [[decisions#Exact XSD values with proven canonical forms]] (values now used by the semantics); add `- constrains::` edges with `{strength: must}` from [[constraints#RDF 1.2 RDF interpretations]], [[constraints#XSD datatypes]] and [[constraints#Ill-typed literals have no denotation]] to the requirements listed under Constraints in `design.md`
- [x] 4.3 Narrow [[simplifications#Three recognized datatypes with abstract values]] to the base relations and the datatypes still not recognized (`rdf:JSON`, `xsd:double`, `xsd:float`, derived integer types, other XSD types); keep its `deviates_from::` and `explained_by::` edges, pointing `explained_by::` at the new decisions
- [x] 4.4 Add `add-d-entailment` to `tg.md/changes.md`; add `xsd-values` to the `openspec:` frontmatter of `tg.md/decisions.md` if missing
- [x] 4.5 Run `tg check`, `tg ontology check`, `tg trace xsd-values --gaps` and `tg trace rdf-semantics --gaps`, and close every gap
