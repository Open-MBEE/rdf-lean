## 1. Package and vocabulary

- [x] 1.1 `policy/lakefile.lean` (`leanrdf-policy` 0.9.0; requires `leanrdf` from `..`, `leanrdf-shacl` from `../shacl`, `leanrdf-check` from `../check`, `leanrdf-decide` from `../decide`; lib `LeanRDFPolicy`, tests `PolicyTests`, `lean_exe leanrdf-policy`), `lean-toolchain` v4.37.0-rc1, `lake-manifest.json`
- [x] 1.2 `LeanRDFPolicy/Vocab.lean` and `policy/vocab.ttl`, value classes and operators included; annotate with `@tg: implements:: [[openspec:policy-decisions#Policy vocabulary]]` and `[[openspec:policy-decisions#Value class vocabulary]]`
- [x] 1.3 `LeanRDFPolicy/Shapes.lean` and `policy/policy-shapes.ttl` (rules, value classes, `rdfs:subPropertyOf` in both positions), validated with `validate` before every decision; annotate `[[openspec:policy-decisions#Well-formed policies]]` and `[[openspec:policy-decisions#Well-formed value classes]]`

## 2. Requests, patterns and decisions

- [x] 2.1 `LeanRDFPolicy/Request.lean`: `Request`, `decisionGraph` and the check that the data mentions no `pol:` IRI; annotate `[[openspec:policy-decisions#Requests and decision graphs]]`
- [x] 2.2 `LeanRDFPolicy/Value.lean`: value classes, `valueFacts` through `Guard.valueCompare` and `Guard.check`, and `mem_valueFacts`; annotate `[[openspec:policy-decisions#Value constraints]]`
- [x] 2.3 `LeanRDFPolicy/Pattern.lean`: `pattern K R`, `Applies`, `Allowed`; annotate `[[openspec:policy-decisions#Match patterns]]`
- [x] 2.4 `LeanRDFPolicy/Decide.lean`: `decide` over the evidence (envelopes verified when present), the reasons for `notDecided`; annotate `[[openspec:policy-decisions#Decision function]]` and `[[openspec:policy-decisions#Evidence envelopes]]`
- [x] 2.5 `decide_permit_sound`, `decide_deny_sound`, `permit_consistent` and `decide_inconsistent_sound`, through `checkQuery_sound`, F5's countermodel soundness and F4's `checkClash_sound_rdfs`; annotate `[[openspec:policy-decisions#Decision soundness]]`
- [x] 2.6 `LeanRDFPolicy/Auto.lean`: `findEvidence`, `decideAuto`, `decideAuto_total` and `allowed_iff_permit` through V1's `decideEntailment_complete` and `entails_iff_proven`; annotate `[[openspec:policy-decisions#Evidence from the decision procedure]]` and `[[openspec:policy-decisions#Decisions within the fragment]]`
- [x] 2.7 `LeanRDF/Model/Check.lean`: the pruned query search `firstAssignmentP` in `countermodelFailure`, with `firstAssignmentP_eq`, so that `countermodelFailure_eq_spec` and the countermodel theorems are unchanged

## 3. Command line

- [x] 3.1 `LeanRDFPolicy/Cli.lean`, `PolicyMain.lean`: `decide`, `patterns` and `graph`, prefixed names, `--json`, exit codes 0 to 5; annotate `[[openspec:policy-decisions#Policy command line]]` and `[[openspec:policy-decisions#Finder commands]]`

## 4. Tests

- [x] 4.1 `PolicyTests/`: one test per scenario of `Policy vocabulary`, `Value class vocabulary`, `Well-formed policies`, `Well-formed value classes`, `Requests and decision graphs`, `Value constraints`, `Match patterns`, `Decision function`, `Evidence envelopes`, `Policy command line` and `Finder commands`, each with `@tg: verifies:: [[openspec:policy-decisions#<Requirement>#<Scenario>]]` directly above it
- [x] 4.2 Pin the axioms of the four theorems, and obtain `Allowed g R` for the example with `native_decide`; annotate both scenarios of `[[openspec:policy-decisions#Decision soundness]]`
- [x] 4.3 Pin the axioms of `decideAuto_total`, `allowed_iff_permit`, `mem_valueFacts` and `countermodelFailure_eq_spec` (which rests on `firstAssignmentP_eq`); run `decideAuto` on the example's requests; annotate the scenarios of `[[openspec:policy-decisions#Evidence from the decision procedure]]` and `[[openspec:policy-decisions#Decisions within the fragment]]`

## 5. Example, docs and release

- [x] 5.1 `examples/policy-guard/` (`vocab.ttl`, `policies.ttl`, `data.nt`, `guard.sh` running `leanrdf-policy patterns` and `graph`, `leanrdf-decide --evidence` as the finder, and `leanrdf-policy decide`; recorded permit, deny, not-decided and value-class runs), checked by `scripts/examples.sh`; annotate `[[openspec:policy-decisions#Tool-call guard example]]`
- [x] 5.2 `site/content/docs/policy.md` with the ODRL mapping table and the features not covered; a book section "Certified decisions for agents"; the site roadmap row for F9; annotate `[[openspec:policy-decisions#ODRL mapping]]`
- [x] 5.3 CI job for `policy/`; versions bumped to 0.9.0 in every package; `scripts/check_release.py`; `docs/releases/v0.9.0.md`; annotate the lakefile with `[[openspec:release#Policy decisions release]]` and `[[openspec:release#Release version]]`

## 6. tg.md

- [x] 6.1 Record the decisions *Applicability is entailment of a match pattern*, *Absence by countermodel, not by query*, *Prohibition overrides permission*, *Classes, not individuals, in rules*, *Purpose is the only constraint until datatypes* (superseded by *Value classes as computed facts*), *Well-formed policies by SHACL*, *Data cannot mention the policy vocabulary*, *Decisions within the fragment*, *A pruned query search in the countermodel checker* and *A policy package* in `tg.md/decisions.md`, with `- motivated_by::` edges to [[constraints#Entailed blank nodes are existential]], [[decisions#Demo never claims non-entailment]], [[decisions#Graph queries with instance mappings]], [[decisions#Layers as packages in one repository]] and [[decisions#Comparison guards over exact values]], and `- introduced_by::` the change
- [x] 6.2 Add the simplification *Policy constraints limited to purpose classes and value classes* to `tg.md/simplifications.md` (`source:: ODRL 2.2 Information Model §2.5`, `impact:: scope`); add a Constraint section for ODRL 2.2 with `source:` and `- constrains::` the mapping {strength: should} for the simplification to deviate from; add `- constrains::` the decision soundness {strength: must} to [[constraints#RDFS interpretation conditions]] (to the decisions that realize the requirements, with a `note`, while the change is unarchived)
- [x] 6.3 Add a file that explains policy decisions, or a section of an existing one, with `policy-decisions` in its `openspec:` frontmatter; add `add-policy-decisions` to `tg.md/changes.md`
- [x] 6.4 Run `tg check`, `tg ontology check` and `tg trace policy-decisions --gaps`, and close every gap
