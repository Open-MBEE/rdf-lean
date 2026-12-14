## 1. Presentations

- [x] 1.1 `LeanRDF/Model/Presentation.lean`: the field `tripleSorts`, `ttSort`, `tripleSortList`, `sortOf` on `.tt` through `ttSort`, the lemmas `sortOf_tt`, `ttSort_mem` and `kind_sortOf_tt` (restated over every triple sort); annotate `ttSort` with `@tg: implements:: [[openspec:countermodels#Triple-term sort table]]`
- [x] 1.2 `TripleOK` over every triple sort and the new `TripleSortsOK` (keys in range, no key twice), in `WellFormed`, its `Decidable` instance and `wfChecks`; keep the `@tg: implements:: [[openspec:countermodels#Model presentations]]` annotation on `Presentation`
- [x] 1.3 `LeanRDF/Model/Interp.lean`: `sden` on triple terms through `ttSort`; re-prove `den_some`, `sden_some`, `holds_iff` and `sHolds_congr` with unchanged statements; `IT_wt` from the new `TripleOK`
- [x] 1.4 `LeanRDF/Model/Index.lean`: an index of `tripleSorts`, `sdenX` through it, and `sdenX_eq`, `rdfsChecksX_eq` re-proven, so `countermodelFailure_eq_spec` keeps its statement

## 2. Lifting and checking

- [x] 2.1 `LeanRDF/Model/Lift.lean`: `RDFSSorts.proposition` over `tripleSortList`, its entry in `rdfsChecks`, and `isRDFS_of` through `sortOf_tt` and `ttSort_mem`; annotate `isRDF_of` and `isRDFS_of` with `@tg: implements:: [[openspec:countermodels#Lifting lemmas]]` (keep the existing annotation)
- [x] 2.2 `LeanRDF/Model/Check.lean`: re-prove `not_satisfies_q`, `accepted_of`, `checkCountermodel_sound_simple`, `_rdf`, `_rdfs` and `checkCountermodel_consistent` with unchanged statements

## 3. Format and finder

- [x] 3.1 `LeanRDF/Model/Json.lean`: write `tripleSorts` as `[[s, p, o, k], …]`, read it as optional (empty when missing); annotate with `@tg: implements:: [[openspec:countermodels#Countermodel format]]`
- [x] 3.2 `LeanRDF/Model/Canonical.lean`: in `build`, one triple sort per key of a closure triple term at any depth, never for `repTriple`'s key; annotate with `@tg: implements:: [[openspec:countermodels#Countermodel finder]]` (keep the existing annotation)
- [x] 3.3 `elpi/BridgeTests/Countermodel.lean`: update the expected output of `runRefutations` to four refuted tests and no unknown one; annotate `runRefutations` with `@tg: implements:: [[openspec:countermodels#Negative entailment conformance]]` (keep the existing annotation)

## 4. Tests

- [x] 4.1 `Tests/Model/Countermodels.lean`: one test per new scenario of `Triple-term sort table` (`Different components give different sorts`, `Nested triple terms are keyed recursively`), each with `@tg: verifies:: [[openspec:countermodels#Triple-term sort table#<Scenario>]]` directly above it
- [x] 4.2 Pin `#print axioms sortOf_tt` and re-run the pinned axioms of `checkCountermodel_sound_simple`, `_rdf`, `_rdfs`, `checkCountermodel_consistent` and `countermodelFailure_eq_spec`; annotate the pin of `sortOf_tt` with `@tg: verifies:: [[openspec:countermodels#Triple-term sort table#The lemma about triple-term sorts is axiom-clean]]`
- [x] 4.3 `Tests/Model/Countermodels.lean`: tests for `Model presentations#A bad triple-sort table is rejected`, `Lifting lemmas#Every triple sort must be a proposition`, `Countermodel format#A table of triple sorts round-trips` and `Countermodel format#Recorded countermodels keep their verdict` (every recorded countermodel under `Tests/data/model/` and `examples/`), each with its `@tg: verifies::` annotation; the existing scenario annotations stay where they are
- [x] 4.4 `elpi/BridgeTests/Countermodel.lean`: a test for `Countermodel finder#The finder separates triple terms` and the `#guard_msgs` of `runRefutations` for `Negative entailment conformance#All four negative triple-term tests are refuted`, each with its `@tg: verifies::` annotation directly above it
- [x] 4.5 Time the RDF 1.2 suite and the demo examples' countermodel checks before and after the change, and record the numbers in the change's archive note
  - Archive note (2026-12-12, warm runs, ms, `feat/tighten-lexical-checks` → this change): W3C RDF 1.2 semantics suite `runRefutations` (interpreted) 243–257 → 244–245, with 1 → 4 refuted and 3 → 0 unknown; `leanrdf-demo pets.nt query-tom-dog.nt` 58–59 → 52–55; `leanrdf-check --countermodel tom-dog.json` 48–61 → 45–46. No measurable change. The RDFS closure of every graph contains the triple term `<<( rdf:type rdf:type rdf:Property )>>`, which now gets its own sort, so the finder's candidates have one more sort and two more IEXT entries; the recorded outputs of `countermodels/refuted`, `inconsistency/cats-rdfs` and `rdfs-university/query-kurt-teaches` were re-recorded for that.

## 5. Docs and tg.md

- [x] 5.1 `site/content/docs/countermodels.md`: the triple-sort table, the default triple sort, and the four refuted W3C tests
- [x] 5.2 Record the decisions *Triple-term sorts keyed by component sorts* (`- motivated_by:: [[constraints#Triple-term denotation]] {weight: primary}`, `- motivated_by:: [[decisions#Countermodels as finite presentations]]`, `- amends:: [[decisions#Sort-level conditions with lifting lemmas]]`), *A default triple sort for unlisted keys* (`- motivated_by:: [[decisions#Canonical presentation from the closure]]`) and *Conditions over triple terms are checked on every triple sort* (`- motivated_by:: [[constraints#RDF 1.2 RDFS conditions]]`) in `tg.md/decisions.md`, each with an `introduced_by` edge to the section `add-triple-term-sorts` that task 5.5 adds to `tg.md/changes.md`
- [x] 5.3 Add `- constrains:: [[openspec:countermodels#Triple-term sort table]] {strength: must}` to [[constraints#Triple-term denotation]], `- constrains:: [[openspec:countermodels#Lifting lemmas]] {strength: must}` to [[constraints#RDF 1.2 RDFS conditions]], and `- constrains:: [[openspec:countermodels#Negative entailment conformance]] {strength: must}` to [[constraints#W3C negative entailment tests]]
  - Deviation: `tg check` does not resolve `[[openspec:…]]` links in markdown (only in code `@tg:` annotations), so each `constrains` edge points at the decision that realizes the requirement: [[decisions#Triple-term sorts keyed by component sorts]] from *Triple-term denotation* and from *W3C negative entailment tests*, and [[decisions#Conditions over triple terms are checked on every triple sort]] from *RDF 1.2 RDFS conditions*. The `@tg: implements::` and `verifies::` annotations in code carry the requirement links.
- [x] 5.4 Remove [[simplifications#All triple terms share one sort]] from `tg.md/simplifications.md` and the `-- SIMPLIFICATION:` comment that names it in `LeanRDF/Model/Canonical.lean`; check with `tg refs` that nothing else links to it
- [x] 5.5 `countermodels` is already in the `openspec:` frontmatter of `tg.md/decisions.md`; add `add-triple-term-sorts` to `tg.md/changes.md`
- [x] 5.6 Run `tg check`, `tg ontology check` and `tg trace countermodels --gaps`, and close every gap
