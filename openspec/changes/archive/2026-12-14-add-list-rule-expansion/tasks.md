## 1. Vocabulary and conditions

- [x] 1.1 `owl/LeanRDFOwl/Vocab.lean`: `unionOf`, `oneOf`, `hasKey`, `members`, `distinctMembers`, `AllDisjointClasses`, `AllDisjointProperties`, `AllDifferent` (already present from `complete-owl-conditions`)
- [x] 1.2 `owl/LeanRDFOwl/Semantics.lean`: the fields `unionOf`, `oneOf`, `hasKey`, `allDisjointClasses`, `allDisjointProperties`, `allDifferent`, `allDifferentDistinct` of `OWLConds`, each with its §5 reference; annotate with `@tg: implements:: [[openspec:owl-rl#OWL conditions]]`
- [x] 1.3 `owl/OwlTests/Model.lean`: interpret the new vocabulary in the vacuity model and prove the seven fields; the countermodel `{c owl:unionOf (d e)} ⊭ {c rdfs:subClassOf d}` without `native_decide`
- [x] 1.4 If `complete-owl-conditions` is archived before this change: in `owl/LeanRDFOwl/FullImplies.lean`, one lemma per new field from its row of `OWLCondsFull` (the "only if" half, members' `IC`/`IP` membership from the right-hand side), and extend `OWLCondsFull.toOWLConds`; otherwise nothing here (O3's task 3.1 covers the fields)
- [x] 1.5 `owl/LeanRDFOwl/Semantics.lean`: `OWLConds.Base` (the 0.7.0 fields), `NoListVocab` and `OWLConds.ofNoLists`; a test in `owl/OwlTests/Module.lean` that builds an `OWLConds` with it from a 0.7.0-style constructor
- [x] 1.6 Draft the release-note item for the release that ships this change (no version bump here): `OWLConds` gains seven fields, so hand-built values (including downstream PROV-O code) must supply them or use `OWLConds.ofNoLists`; `owl` and `el` certificates must be re-bound

## 2. Templates and expansion

- [x] 2.1 New `LeanRDF/Entailment/Template.lean`: `Selection`, `ListTemplate` (with the naming fields `node`, `elem` and `sep`), `ivar`, `ListClashTemplate`, `idxVar`, `listPats`, `instance`, `selections`, `render`; new `owl/LeanRDFOwl/Templates.lean` for the OWL templates; annotate both with `@tg: implements:: [[openspec:owl-rl#List rule templates]]`
- [x] 2.2 The fourteen templates (`prpSpo2T`, `prpKeyT`, `clsInt1T`, `clsInt2T`, `clsUniT`, `clsOoT`, `scmIntT`, `scmUniT`, `elIntET`, `elIntIT`, `prpAdpT`, `caxAdcT`, `eqDiff2T`, `eqDiff3T`), `owlListTemplates`, `elListTemplates`, `owlListClashTemplates`; `prpSpo2T` with `node := "l"`, `elem := "p"` and `sep := ""`; `prpSpo2T_instance_two` and `prpSpo2T_instance_three` by `rfl` (or `simp` unfolding `instance` and `listPats`), as equalities of `Rule` values
- [x] 2.3 `listLengths`, `maxListLength`, `maxPairListLength`, the static-cover table, `listRules`, `elListRules`, `listClashRules`, `owlRulesFor`, `owlELRulesFor`, `owlClashRulesFor`; annotate `[[openspec:owl-rl#List rule expansion]]` and `[[openspec:owl-el#Intersections of any length]]`

## 3. Soundness

- [x] 3.1 `owl/LeanRDFOwl/Lists.lean`: `listPats_listOf`, `chainPats_chain`, `idxVar_injective`, `idxVar_ne_fixed`
- [x] 3.2 New `owl/LeanRDFOwl/TemplateSoundness.lean`: one soundness lemma per template for all `n` and selections; `ListTemplate.instance_sound`, `ListClashTemplate.instance_sound`, `listRules_sound`, `elListRules_sound`, `listClashRules_sound`; annotate `[[openspec:owl-rl#List rule soundness]]`
- [x] 3.3 `Derives.owlFor_sound_graph`, `Derives.elFor_sound_graph`, `checkClash_sound_owlFor`, `checkClash_sound_elFor`, through `Derives.satisfies_graph` and `checkClash_unsat`
- [x] 3.4 Pin the axioms of the eight theorems of 3.2 and 3.3 in `owl/OwlTests/Axioms.lean`

## 4. Checker, envelope and Elpi

- [x] 4.1 `LeanRDF/Cert/Envelope.lean`: `rulesDigestWith` over `Rule.render` and `ListTemplate.render`, and the lemma `rulesDigestWith rs [] caps = rulesDigest rs`; annotate `[[openspec:certificate-check#Rules digest of a rule system]]`
- [x] 4.2 `check/LeanRDFCheck/Regime.lean`: `Regime.rulesFor`, `Regime.clashRulesFor?`, `Regime.templates`, `Regime.digest`, the new theorem names; `checkRegime` and `checkRegimeClash` over the expanded lists with unchanged soundness statements; annotate `[[openspec:certificate-check#Regimes]]`, `[[openspec:certificate-check#Regime checker soundness]]` and `[[openspec:certificate-check#Clash certificate checking]]`
- [x] 4.3 `check/LeanRDFCheck/Cli.lean`: envelope verification and `--emit-envelope` with `Regime.digest`; report skipped list lengths in text and `--json`; annotate `[[openspec:certificate-check#Envelope verification]]`
- [x] 4.4 `elpi/LeanRDFElpi/{Demo,Classify,Certify}.lean`, `elpi/LeanRDFElpi/Oxilite/Run.lean`, `elpi/BenchMain.lean`: build programs and clash searches from `owlRulesFor g`, `owlELRulesFor g` and `owlClashRulesFor g`; annotate `[[openspec:elpi-bridge#Expanded rule lists]]`
- [x] 4.5 `LeanRDF/Cert/Datalog.lean` callers: export the expanded list of the graph for `owl` and `el`

## 5. Tests

- [x] 5.1 New `owl/OwlTests/Templates.lean`: one test per scenario of `List rule templates`, `List rule expansion` and `List rule soundness`, and of the new scenarios of `OWL conditions`, `Property chains`, `OWL 2 RL clash rules` and `OWL non-vacuity`, each with `@tg: verifies:: [[openspec:owl-rl#<Requirement>#<Scenario>]]` directly above it; `#guard` checks of `instance` against hand-written bodies for every template at `n ≤ 5`
- [x] 5.2 `owl/OwlTests/EL.lean` and `examples/el-ontology.ttl` (a four-way intersection): the scenarios of `Intersections of any length`, annotated with `[[openspec:owl-el#Intersections of any length#<Scenario>]]`
- [x] 5.3 Measure list lengths in the W3C OWL 2 test cases and the example ontologies, and record the result beside `maxListLength` and `maxPairListLength` before fixing them (the example ontologies, the test data, the 29 vendored W3C inconsistency premises and, on 2026-12-14, the 705 parsed RDF/XML ontologies of the W3C manifest: longest list 41, an `owl:distinctMembers` list over the pair cap; see design.md, *Implementation notes*)
- [x] 5.3a Decide the final `maxListLength` and `maxPairListLength` from the measurement of 5.3, record the decision and the numbers in `design.md`, and only then pin the `caps:` line in the digest tests; the caps enter `Regime.digest`, so a later change of them re-binds every `owl` and `el` certificate
- [x] 5.4 `owl/OwlTests/Module.lean`: the existing examples still pass unchanged; add one showing `prpSpo2T.instance 4 .whole ∈ owlRulesFor g` for a concrete `g`
- [x] 5.5 `check/CheckTests/`: the scenarios of `Regimes`, `Regime checker soundness`, `Envelope verification`, `Clash certificate checking` and `Rules digest of a rule system`, annotated with their scenarios; re-bind the `owl` and `el` corpus entries with `--emit-envelope`
- [x] 5.6 `elpi/BridgeTests/`: the scenarios of `Expanded rule lists`, annotated with `[[openspec:elpi-bridge#Expanded rule lists#<Scenario>]]`

## 6. tg.md

- [x] 6.1 Record in `tg.md/decisions.md` the decisions *List rules as templates expanded per occurring length* (`- supersedes:: [[decisions#Property chains as one rule per length]]`), *Instances are sound for every length*, *Regime rule lists depend on the data*, *Rules digest of a rule system* (`- amends:: [[decisions#Rules digest from a canonical rendering]]`) and *Static list rules stay*, with `- motivated_by::` edges to [[constraints#OWL 2 RL rules]], [[constraints#OWL 2 RDF-Based Semantics]], [[decisions#Horn rules matched by the checker]], [[decisions#Rules generated from Lean]], [[decisions#Elpi finds, Lean checks]], [[decisions#Regimes as a closed inductive with a soundness theorem]] and [[decisions#Core, OWL and SHACL libraries are Lean modules]], and `- introduced_by::` the change; set [[decisions#Property chains as one rule per length]] to `status: superseded`
- [x] 6.2 Add `- constrains:: [[openspec:owl-rl#List rule templates]] {strength: must}` to [[constraints#OWL 2 RL rules]], `- constrains:: [[openspec:owl-rl#List rule soundness]] {strength: must}` to [[constraints#OWL 2 RDF-Based Semantics]], and `- constrains:: [[openspec:owl-el#Intersections of any length]] {strength: must}` to [[constraints#OWL 2 EL profile]]
- [x] 6.3 Narrow [[simplifications#OWL 2 RL without list rules]] to the datatype rules, lists over the caps and lists created only by derivation, renamed *OWL 2 RL list rules up to a length cap*, with `- explained_by::` the new template decision; narrow [[simplifications#EL rules for intersections of two or three classes]] to role chains, nominals, datatypes and lists over the cap; remove lists, unions, enumerations and keys from the omissions of [[simplifications#A subset of the OWL 2 RDF-Based conditions]]; update the `-- SIMPLIFICATION:` comments in `Rules.lean` and `Clash.lean`
- [x] 6.4 Add `add-list-rule-expansion` to `tg.md/changes.md`, and list `owl-rl`, `owl-el`, `certificate-check` and `elpi-bridge` in the `openspec:` frontmatter of the file that explains the templates
- [x] 6.5 Run `tg check`, `tg ontology check`, and `tg trace owl-rl --gaps`, `tg trace owl-el --gaps`, `tg trace certificate-check --gaps`, `tg trace elpi-bridge --gaps`, and close every gap
