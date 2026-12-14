## 1. Vocabulary and counting

- [x] 1.1 `owl/LeanRDFOwl/Vocab.lean`: every OWL IRI named in §5 and not yet defined (for example `unionOf`, `oneOf`, `minCardinality`, `cardinality`, `minQualifiedCardinality`, `qualifiedCardinality`, `onDataRange`, `hasSelf`, `hasKey`, `members`, `distinctMembers`, `disjointUnionOf`, `datatypeComplementOf`, `topObjectProperty`, `bottomObjectProperty`, `topDataProperty`, `bottomDataProperty`, `ReflexiveProperty`, `AllDifferent`, `AllDisjointClasses`, `AllDisjointProperties`); skip those already added by `add-list-rule-expansion`
- [x] 1.2 New `owl/LeanRDFOwl/Full.lean`: `nni` with `nni 0 = zero` and `nni 1 = one` by `rfl`; `boolTrue`; `Literal.IsRecognized`; `Full.Numbers`; `AtMost`, `AtLeast`, `AtMostQ`, `AtLeastQ`, with lemmas for `0` and `1`

## 2. Full conditions

- [x] 2.1 `Full.Universe`, `Full.VocabClasses`, `Full.VocabProps`, `Full.Boolean`, `Full.Enumeration`, `Full.Restrictions`, `Full.RDFSVocab`, `Full.Equivalence`, `Full.NAry`, `Full.Chains`, `Full.Inverse`, `Full.Characteristics`, `Full.Keys`, `Full.NPA`, one field per table row with the row quoted in its docstring; `OWLCondsFull`, `DInterp.IsOWLFull`, `Graph.OWLFullEntails`; annotate with `@tg: implements:: [[openspec:owl-rl#Full OWL conditions]]`
- [x] 2.2 A review pass comparing each structure with its table of the specification, recorded as a checklist in the module docstring; for every list row (the audit table of the design), check that everything after "iff" in the specification, including the members' membership in `IC`, `IDC` or `IP`, is on the right of `↔` and that the premise is `ListOf` alone (plus `n ≥ 1` for chains); correct the section numbers cited in the docstrings of `Semantics.lean` (for example `sameAs` is §5.9)

## 3. Implication

- [x] 3.1 New `owl/LeanRDFOwl/FullImplies.lean`: one lemma per field of `OWLConds`, then `OWLCondsFull.toOWLConds`, `DInterp.IsOWLFull.toIsOWL`, `Graph.OWLEntails.toFull`; annotate `[[openspec:owl-rl#Full conditions imply the rule conditions]]`. If `add-list-rule-expansion` is archived first, include its seven fields, each the projection of its row's "only if" half; if this change is archived first, `add-list-rule-expansion` adds them (its task 1.4); if a field does not follow, correct it in `OWLConds`, re-prove its rules, and record the finding in `tg.md/decisions.md`
- [x] 3.2 `check/LeanRDFCheck/Regime.lean`: `checkRegime_owl_full` and `checkRegimeClash_owl_full`; annotate `[[openspec:certificate-check#Full OWL entailment from OWL verdicts]]`
- [x] 3.3 Pin the axioms of the five theorems of 3.1 and 3.2 in `owl/OwlTests/Axioms.lean` and `check/CheckTests/`

## 4. Non-vacuity and tests

- [x] 4.1 New `owl/OwlTests/Full.lean`: `fullModel_isOWLFull` on a free carrier with `Prop`-valued extensions and a copy of `Nat` for the values of `nni k` (so that `numbers` holds), and `¬ OWLFullEntails` for `{ex:a rdf:type ex:C} ⊭ {ex:a owl:sameAs ex:b}`, both without `native_decide`; annotate `[[openspec:owl-rl#Full OWL non-vacuity]]`
- [x] 4.2 One test per scenario of `Full OWL conditions`, `Full conditions imply the rule conditions` and `Full OWL non-vacuity`, each with `@tg: verifies:: [[openspec:owl-rl#<Requirement>#<Scenario>]]` directly above it
- [x] 4.3 One test per scenario of `Full OWL entailment from OWL verdicts` in `check/CheckTests/`, annotated with `[[openspec:certificate-check#Full OWL entailment from OWL verdicts#<Scenario>]]`

## 5. tg.md

- [x] 5.1 Record in `tg.md/decisions.md` the decisions *Full conditions as a separate structure*, *The full conditions imply the rule conditions*, *Counting through lists of distinct values*, *Full conditions relative to the recognized datatypes*, *Cardinality literals as a hypothesis field* and *OWL refutations need the full conditions*, with `- motivated_by::` edges to [[constraints#OWL 2 RDF-Based Semantics]], [[decisions#OWL 2 RL as sound rules over a subset of the RDF-Based conditions]], [[decisions#Layered interpretations with a core]], [[decisions#Countermodels as finite presentations]] and [[decisions#Demo never claims non-entailment]], and `- introduced_by::` the change
- [x] 5.2 Add `constrains::` edges for `owl-rl#Full OWL conditions` and `#Full conditions imply the rule conditions` to [[constraints#OWL 2 RDF-Based Semantics]] (until archive they target the decisions that realize them, with a `note`; see design.md); extend its `source` with Definitions 4.1 and 4.2 and §5.1–§5.15
- [x] 5.3 Update [[simplifications#A subset of the OWL 2 RDF-Based conditions]]: its claim that every field follows from the full semantics now cites `OWLCondsFull.toOWLConds`; add the simplification *OWL 2 full conditions relative to LeanRDF's datatypes* (it states that OWL refutations are relative to D₀ and canonical literals and that `numbers` is an assumption standing in for Definition 4.1; `source:: OWL 2 RDF-Based Semantics Definition 4.1 and §5.7`, `impact:: scope`, `- deviates_from:: [[constraints#OWL 2 RDF-Based Semantics]]`, `- deviates_from:: [[constraints#XSD datatypes]]`, `- explained_by::` the decision *Full conditions relative to the recognized datatypes*); note in [[simplifications#Three recognized datatypes with abstract values]] that it binds `OWLCondsFull`
- [x] 5.4 Add `complete-owl-conditions` to `tg.md/changes.md`, and list `owl-rl` and `certificate-check` in the `openspec:` frontmatter of the file that explains the full conditions
- [x] 5.5 Run `tg check`, `tg ontology check`, `tg trace owl-rl --gaps` and `tg trace certificate-check --gaps`, and close every gap
