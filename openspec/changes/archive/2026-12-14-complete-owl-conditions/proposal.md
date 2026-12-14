## Why

`OWLConds` transcribes only the OWL 2 RDF-Based conditions that the included rules need, and for several "iff" conditions only the direction the rules use ([[simplifications#A subset of the OWL 2 RDF-Based conditions]]). The simplification says every field is a consequence of the full semantics, so every soundness theorem also holds for full OWL 2 RDF-Based entailment. Today that claim is an argument in prose, checked by review. Nothing in Lean states the full semantics, so nothing proves it.

There is a second reason. A refutation needs a model. `checkCountermodel` covers the simple, RDF and RDFS regimes only. An OWL countermodel checked against `OWLConds` alone would prove `¬ g.OWLEntails q`, which is *not* a refutation of OWL 2 entailment: `OWLConds` admits more interpretations than the specification, so a model of `OWLConds` need not be an OWL 2 interpretation. A model of the full conditions comes closer, but it is still not an OWL 2 interpretation in the sense of Definition 4.1. `DInterp` recognizes three datatypes, not the OWL 2 datatype map, and `xsd:nonNegativeInteger` is not among them, so without a further hypothesis `I.IL (nni k)` may be undefined, or equal for two different `k`, and the cardinality and `owl:hasSelf` rows become vacuous or degenerate. This change therefore adds the field `numbers`, which requires the canonical cardinality literals and `"true"^^xsd:boolean` to have defined, pairwise distinct values. Even so, a countermodel under the full conditions refutes OWL 2 entailment only *relative to* D₀ = {`xsd:string`, `rdf:langString`, `rdf:dirLangString`} and canonical literals. Positive results stay sound: `numbers` excludes no intended interpretation, because an interpretation with the OWL 2 datatype map gives these literals their distinct values, so a proven `OWLFullEntails` is never stronger than the specification allows. The full conditions are the base any later OWL countermodel checker needs, and its verdicts must name that relativity.

This change transcribes the full conditions of OWL 2 RDF-Based Semantics §5 as `OWLCondsFull`, both directions of every "iff", with sequences, unions, enumerations, keys and every cardinality. It proves `OWLCondsFull → OWLConds`. Every existing OWL soundness theorem then gives entailment under the full conditions as a theorem.

## What Changes

- New module `owl/LeanRDFOwl/Full.lean`: `OWLCondsFull I`, a structure with one field per subsection of §5 (5.1–5.6, 5.8–5.15), each a structure with one field per row of the specification's tables. "Iff" conditions are stated as `↔`.
- A field `numbers : Full.Numbers I` (new, not a row of §5): `I.IL (nni k)` is defined for every `k`, injective in `k`, and `I.IL boolTrue` is defined; these values are pairwise distinct and distinct from the value of every literal of a recognized datatype. It stands in for the part of Definition 4.1 that puts `xsd:nonNegativeInteger` and `xsd:boolean` in the datatype map.
- Cardinalities for every `n`, with counting stated through lists, not a cardinality function: `AtMost I p x n` (no `n + 1` distinct values) and `AtLeast I p x n` (`n` distinct values), and their qualified forms. The number `n` is the value of the canonical literal `nni n` (`"n"^^xsd:nonNegativeInteger`; `nni 0 = zero`, `nni 1 = one`).
- `DInterp.IsOWLFull`, `Graph.OWLFullEntails` (new).
- Theorems (new):
  - `OWLCondsFull.toOWLConds : I.IsRDFS → OWLCondsFull I.toSimpleInterp → OWLConds I.toSimpleInterp`;
  - `DInterp.IsOWLFull.toIsOWL`;
  - `Graph.OWLEntails.toFull : g.OWLEntails q → g.OWLFullEntails q`;
  - `checkRegime_owl_full` and `checkRegimeClash_owl_full`, for the `owl` and `el` regimes;
  - `fullModel_isOWLFull`, a model of the full conditions, and one countermodel `¬ g.OWLFullEntails q`.
- Vocabulary: every OWL IRI that §5 names and `Vocab.lean` lacks.
- No rule, checker or command-line behaviour changes. `OWLConds`, `OWLEntails` and every existing theorem keep their statements.

What stays out, and is recorded:
- §5.7 (datatype restrictions, facets) and the datatype side of §5.4–§5.6 are stated only for the datatypes `DInterp` recognizes (`xsd:string`, `rdf:langString`, `rdf:dirLangString`), not for the OWL 2 datatype map that Definition 4.1 requires. `OWLFullEntails` is therefore OWL 2 RDF-Based entailment *relative to LeanRDF's datatypes*. `add-d-entailment` (O1) widens the datatypes; the facets remain out.
- Cardinality numbers and `owl:hasSelf`'s `true` are read through canonical literals, because `xsd:nonNegativeInteger` and `xsd:boolean` are not recognized datatypes. `numbers` makes those literals behave as distinct values; non-canonical forms (`"02"^^xsd:nonNegativeInteger`, `"2"^^xsd:integer`) are not read as numbers.
- The comprehension conditions (informative, Section 8 of the specification) are not part of an OWL 2 RDF-Based interpretation and are not transcribed.

## Capabilities

### New Capabilities

None.

### Modified Capabilities

- `owl-rl`: the full conditions, their implication of `OWLConds`, and a model of them.
- `certificate-check`: OWL verdicts give full-condition entailment and inconsistency.

## Impact

**Roadmap:** Ontology/verification track, item O3. It depends on no other change. `add-list-rule-expansion` (O2) adds seven fields to `OWLConds`. If O2 is archived first, this change's `OWLCondsFull.toOWLConds` covers them from the start (task 3.1). If this change is archived first, O2 extends `toOWLConds` with one lemma per new field (its task 1.4); its fields are halves of rows already in `Full.Boolean`, `Full.Enumeration`, `Full.NAry` and `Full.Keys`, so no row of `OWLCondsFull` changes. `add-d-entailment` (O1) is not needed; once it lands, the datatype parts of `OWLCondsFull` are restated over its value spaces in a later change. An OWL countermodel checker is a later change that builds on this one.

**Code:**
- new `owl/LeanRDFOwl/Full.lean` (`OWLCondsFull` and its section structures, `AtMost`, `AtLeast`, `nni`, `IsOWLFull`, `OWLFullEntails`);
- new `owl/LeanRDFOwl/FullImplies.lean` (`OWLCondsFull.toOWLConds`, `OWLEntails.toFull`);
- `owl/LeanRDFOwl/Vocab.lean` (new IRIs);
- `check/LeanRDFCheck/Regime.lean` (`checkRegime_owl_full`, `checkRegimeClash_owl_full`);
- tests: new `owl/OwlTests/Full.lean`, `owl/OwlTests/Axioms.lean`, `check/CheckTests/`.

**tg.md sections touched:**
- binding decisions: [[decisions#OWL 2 RL as sound rules over a subset of the RDF-Based conditions]], [[decisions#The OWL conditions for clash rules]], [[decisions#Layered interpretations with a core]], [[decisions#Regimes as a closed inductive with a soundness theorem]], [[decisions#Countermodels as finite presentations]], [[decisions#Demo never claims non-entailment]];
- binding constraints: [[constraints#OWL 2 RDF-Based Semantics]], [[constraints#XSD datatypes]];
- simplifications: [[simplifications#A subset of the OWL 2 RDF-Based conditions]] keeps its scope for `OWLConds`, but its claim that every field follows from the full semantics becomes a theorem; [[simplifications#Three recognized datatypes with abstract values]] now also binds `OWLCondsFull`;
- new decisions: *Full conditions as a separate structure*, *The full conditions imply the rule conditions*, *Counting through lists of distinct values*, *Full conditions relative to the recognized datatypes*, *Cardinality literals as a hypothesis field*, *OWL refutations need the full conditions*;
- a new simplification: *OWL 2 full conditions relative to LeanRDF's datatypes*.

**Requirements:**
- added: [[openspec:owl-rl#Full OWL conditions]], [[openspec:owl-rl#Full conditions imply the rule conditions]], [[openspec:owl-rl#Full OWL non-vacuity]], [[openspec:certificate-check#Full OWL entailment from OWL verdicts]];
- modified: none;
- depends on: [[openspec:owl-rl#OWL conditions]], [[openspec:owl-rl#OWL soundness]], [[openspec:owl-rl#OWL clash soundness]], [[openspec:certificate-check#Regime checker soundness]], [[openspec:certificate-check#Clash certificate checking]].
