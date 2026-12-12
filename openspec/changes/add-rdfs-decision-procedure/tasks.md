## 1. Package

- [x] 1.1 `decide/lakefile.lean` (`leanrdf-decide`, the current release version; requires `leanrdf` from `..` and `leanrdf-check` from `../check`; lib `LeanRDFDecide`, tests `DecideTests`, `lean_exe leanrdf-decide`), `lean-toolchain` as the other packages, `lake-manifest.json`; no `require` of lean-elpi, checked in CI by grepping the manifest
- [x] 1.2 CI job for `decide/` (build, `lake test`, the conformance driver)

## 2. Saturation

- [x] 2.1 `LeanRDFDecide/Saturate.lean`: the term universe of a graph and a rule list, `saturate` by rounds of `matchBody` with fuel `universe.length ^ 3 + 1`, the trace with rules and premises; annotate with `@tg: implements:: [[openspec:entailment-decision#Lean saturation]]`
- [x] 2.2 `saturate_subset_universe`, `saturate_sound` (through `Derives.apply` and `Guard.check_sound`), `saturate_closed` and `saturate_fixpoint`
- [x] 2.3 `LeanRDF/Cert/Match.lean`: `matchTPat_complete` and `matchBody_complete` (a body that fits premises under a substitution is matched); `LeanRDF/Entailment/Rule.lean`: `containerIndex?_member` and `Guard.check_complete` for the guards of the three rule lists

## 3. Certificates from the closure

- [x] 3.1 `LeanRDFDecide/Instance.lean`: `findInstance` by a backtracking join over the closure with `matchTPat`, and `findInstance_none`
- [x] 3.2 `LeanRDFDecide/Clash.lean`: `RDFClashCore`, `dClashString_sound_rdf` and `checkClash_sound_rdf` (all new; the library has no RDF clash theorem), the last through `checkClash_unsat`, `rdfRules_sound`, `DInterp.IsRDF.toRDFCore` and `DInterp.isWellTyped`; annotate `checkClash_sound_rdf` with `@tg: implements:: [[openspec:entailment-decision#Decision soundness]]`
- [x] 3.3 `LeanRDFDecide/Certify.lean`: `certifyQuery` and `certifyClash` from the trace, pruned to the goals' ancestors, with `certifyQuery_accepted` and `certifyClash_accepted`; annotate with `@tg: implements:: [[openspec:entailment-decision#Certificates from the closure]]`

## 4. Model construction

- [x] 4.1 `LeanRDFDecide/Candidate.lean`: the list-based candidate `cand` over `sortTerms`, tried before `Canonical.build`, which stays unchanged as a fallback; field lemmas in `CandProps.lean`
- [x] 4.2 `LeanRDFDecide/Seeds.lean`: `seeds r q` (no use of `repCmp` as a predicate; its axioms as triples for rdf and rdfs); conservativity checked as D11, with D8 over `C_m` (`Fragment.lean`); where the terms of `C_m` come from (`Origins.lean`)
- [x] 4.3 The model lemmas for `cand`: `cand_wellFormed`, `cand_dataHolds` (`CandProps.lean`), `RDFFacts.rdfSorts` (`CandRDF.lean`), `RDFSFacts.rdfsSorts` (`CandRDFS.lean`), one lemma per rule (`RuleFacts.lean`), `checkCountermodel_ok` (`CheckOk.lean`), and in `Complete.lean` `litsNormal`, `rdfFacts`, `rdfsFacts`, `queryFails` (under D2, D4, D6, D9, D11) and `candidate_accepted`

## 5. Fragment and decision

- [x] 5.1 `LeanRDFDecide/Fragment.lean`: D1 to D11 as named definitions, `Fragment`, `fragment?` with the first failed condition, `fragment?_iff`; annotate with `@tg: implements:: [[openspec:entailment-decision#Decidable fragment]]`
- [x] 5.2 `LeanRDFDecide/Decide.lean`: `Outcome`, `rulesOf`, `Entails`, `IsRegimeInterp`, `decideEntailment` (clash step for `rdf` and `rdfs`), `decideRDFS`; annotate with `@tg: implements:: [[openspec:entailment-decision#Decision function]]`
- [x] 5.3 `decideEntailment_proven`, `decideEntailment_refuted`, `decideEntailment_inconsistent`, `decideEntailment_inconsistent_entails`; annotate `[[openspec:entailment-decision#Decision soundness]]`
- [x] 5.4 `decideEntailment_complete`, `entails_iff_proven` (`Complete.lean`); annotate `[[openspec:entailment-decision#Decision completeness]]`. If a condition of the fragment must change during the proof, change D1 to D10 in this change's spec and design first

## 6. Command line

- [x] 6.1 `LeanRDFDecide/Cli.lean`, `DecideMain.lean`: the options, `--json` through `LeanRDF.Check.Report` with `fragment` and the reason kinds `resource limit` and `outside the fragment`, `--evidence` in the existing certificate and countermodel JSON, exit codes from `Verdict.exitCode`; annotate with `@tg: implements:: [[openspec:entailment-decision#Decision command line]]`

## 7. Tests

- [x] 7.1 `DecideTests/`: one test per scenario of `Lean saturation`, `Certificates from the closure`, `Decision function`, `Decidable fragment` and `Decision command line`, each with `@tg: verifies:: [[openspec:entailment-decision#<Requirement>#<Scenario>]]` directly above it
- [x] 7.2 Pin with `#guard_msgs` the axioms of `saturate_sound`, `saturate_closed`, `saturate_fixpoint`, `certifyQuery_accepted`, `certifyClash_accepted`, `findInstance_none`, `candidate_accepted`, `queryFails`, `checkCountermodel_ok`, `decideEntailment_proven`, `decideEntailment_refuted`, `decideEntailment_inconsistent`, `decideEntailment_inconsistent_entails`, `dClashString_sound_rdf`, `checkClash_sound_rdf`, `decideEntailment_complete` and `entails_iff_proven`; annotate the axiom scenarios of `[[openspec:entailment-decision#Lean saturation]]`, `[[openspec:entailment-decision#Decision soundness]]` and `[[openspec:entailment-decision#Decision completeness]]`
- [x] 7.3 The theorem `¬ g.RDFSEntails q` for the pet example through `decideEntailment_refuted`, with `native_decide` only in the test; annotate `[[openspec:entailment-decision#Decision soundness#A refutation is a theorem about the example]]`
- [x] 7.4 A generator of graphs and queries in the fragment (IRIs from a small vocabulary with RDFS terms, `rdf:_n` predicates, string and lowercase language literals as objects, anchored blank nodes) and the 1000-pair run under each regime; annotate `[[openspec:entailment-decision#Decision completeness#Generated inputs in the fragment are decided]]`
- [x] 7.5 `DecideTests/Rdf12Semantics.lean`: the vendored suite read in place from `elpi/BridgeTests/data/rdf12-semantics` (data only), the recorded count of tests in the fragment (1 of 20 run; 9 need a datatype outside D and are not run); annotate both scenarios of `[[openspec:entailment-decision#Decision conformance]]`

## 8. Docs and tg.md

- [x] 8.1 `site/content/docs/decide.md`: the outcomes and their theorems, the fragment table D1 to D11 with an example for each, the limits, and how to re-check evidence with `leanrdf-check`
- [x] 8.2 Record the decisions *A decision procedure that only produces checked evidence*, *Completeness relative to a decidable fragment*, *Representatives that add no facts to the data's vocabulary*, *Saturation in Lean with a universe bound*, *A list-based candidate, with `Canonical.build` as fallback* and *A decision package beside the checker* in `tg.md/decisions.md`, with `- motivated_by::` edges to [[decisions#Elpi finds, Lean checks]], [[decisions#Demo never claims non-entailment]], [[decisions#Small-model family for vacuity]], [[decisions#Exhaustive sort search for the query]], [[decisions#Fast trusted code proven equal to its specification]] and [[decisions#Layers as packages in one repository]], `- amends::` [[decisions#Canonical presentation from the closure]] for the seeds, and `- introduced_by::` the change
- [x] 8.3 Add `- constrains::` edges `{strength: must}` from [[constraints#Simple interpretations]], [[constraints#RDFS interpretation conditions]], [[constraints#RDF 1.2 RDF interpretations]] and [[constraints#Entailed blank nodes are existential]] to the decision *Completeness relative to a decidable fragment*, and from [[constraints#Triple-term denotation]] to the same decision with `{note: "D2"}`
- [x] 8.4 Add the simplification *Entailment decided only on a fragment* to `tg.md/simplifications.md` (`source:: RDF 1.2 Semantics §5, §8, §9`, `impact:: incompleteness`, `- deviates_from:: [[constraints#RDFS interpretation conditions]]`, `- explained_by::` the decision *Completeness relative to a decidable fragment*). Add one sentence to each of [[simplifications#Container axioms only for occurring rdf:_n]] (D5), [[simplifications#Datatype rules see asserted positions only]] (D2, D6) and [[simplifications#Three recognized datatypes with abstract values]] (D8) naming the fragment condition it becomes; none is closed by this change (the triple-sort and well-typed-string simplifications are already removed by O5 and O6)
- [x] 8.5 Add a file that explains entailment decisions, or a section of `tg.md/decisions.md`, with `entailment-decision` in its `openspec:` frontmatter; add an `add-rdfs-decision-procedure` section to `tg.md/changes.md` (item V1, capability `entailment-decision`, `- status:: proposed`)
- [x] 8.6 Run `tg check`, `tg ontology check` and `tg trace entailment-decision --gaps`, and close every gap
