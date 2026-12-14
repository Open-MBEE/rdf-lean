## Why

Countermodels are checked over D₀ = `{xsd:string, rdf:langString, rdf:dirLangString}`, and a REFUTED verdict says so ([[decisions#REFUTED is relative to the recognized datatypes]]). After `add-d-entailment` and `add-datatype-rules`, entailment over a list `ds` of recognized XSD datatypes can be proven, but not refuted: `{ex:a ex:p "1"^^xsd:integer}` does not entail `{ex:a ex:p "2"^^xsd:integer}` over `[integer]`, and no checked artifact says so. A refutation over `ds` is stronger than one over D₀, because the `Over` relations are monotone in `ds` and imply nothing back.

This change adds countermodels over `ds`. It is part 3 of roadmap feature F8.

## What Changes

- **Kinds.** `SortKind` gains `integer`, `decimal` (non-integer numbers), `boolean` and `dateTime`. New `kindOfLitOver ds` and `litNormalOver ds` read the kind from `Literal.dvalue?` for a literal of a datatype in `ds`, and are `kindOfLit` and `litNormal` for `ds = []`. A literal of a datatype in `ds` that is not its own `vcanon` is not normal and gets sort 0, as a literal whose tag is not lowercase does today.
- **Well-formedness.** `Presentation.WellFormedOver ds` checks kind purity with `kindOfLitOver ds`; `WellFormed` is `WellFormedOver []`, so every recorded countermodel keeps its verdict.
- **Interpretation.** `Presentation.dinterpOver ds` is an `XsdInterp ds` whose literal values are canonical literals: `IL l := some (lit (vcanon ds l))` on well-typed literals of `ds` and `none` on ill-typed ones.
- **Checking.** `checkCountermodelOver ds r g q P` runs `checkCountermodel` with `WellFormedOver ds` and new sort-level conditions: the class of each `d ∈ ds` is exactly the sorts of the kinds in its value space, and under RDFS each `d` is an `rdfs:Datatype`. `checkCountermodelOver_sound_simple`, `_rdf`, `_rdfs` give `¬ g.DEntailsOver ds q`, `¬ g.RDFEntailsOver ds q`, `¬ g.RDFSEntailsOver ds q`, and by the `.over` lemmas also the base non-entailments. `checkCountermodelOver_consistent` gives a model.
- **Finder.** The finder works on `g.vnorm ds` and `q.vnorm ds` and gives every literal of the normalized query its own sort.
- **Format.** The JSON form carries the new kind names and an optional `datatypes` field; a missing field reads as `[]`.
- **Command line.** `leanrdf-check --datatypes LIST` also checks a countermodel, with `checkCountermodelOver`, and a REFUTED verdict names `ds`.
- **W3C suite.** The negative-test runner runs each test over its `ds`; the finder never refutes a positive test, `opaque-literal` included.

## Capabilities

### New Capabilities

None.

### Modified Capabilities

- `countermodels`: presentations, kinds and well-formedness over recognized datatypes, the checker over `ds`, its format, and the negative tests that need it.
- `certificate-check`: `--datatypes` for countermodels.

## Impact

**Roadmap:** Ontology/verification track, item O1, part 3 of 4 (roadmap F8). Depends on `add-d-entailment` (`XsdInterp`, the `Over` relations, `vcanon`, `vnorm`) and on `add-datatype-rules` (the `--datatypes` option and the suite runner that reads `ds`); archive after both. It also modifies `countermodels#Model presentations` and `#Negative entailment conformance`, which `add-triple-term-sorts` (O5) modifies first: the deltas here are written against the text as O5 leaves it, so archive after `add-triple-term-sorts`. `tighten-lexical-checks` (O6) modifies `countermodels#Presentation interpretations`, which this change does not touch. On the agreed track order O6 → O5 → `add-rdfs-decision-procedure` (V1) → O1, archive after V1 too: V1's completeness proof is about `checkCountermodel` over D₀, which this change leaves as it is.

**Code:**
- `LeanRDF/Model/{Presentation,Interp,Index,Lift,Check,Canonical,Json}.lean`;
- `check/LeanRDFCheck/{Regime,Verdict}.lean` (`datatypesNote` names `ds`); `elpi/BridgeTests/Countermodel.lean`;
- `Tests/Model/Countermodels.lean`, `Tests/Core/Axioms.lean`, `check/CheckTests/`;
- `site/content/docs/countermodels.md`, `cli.md`.

**tg.md sections touched:**
- binding decisions: [[decisions#REFUTED is relative to the recognized datatypes]], [[decisions#Countermodels as finite presentations]], [[decisions#Sort-level conditions with lifting lemmas]], [[decisions#Elpi finds, Lean checks]], [[decisions#Axiom-clean library]];
- binding constraints: [[constraints#RDF 1.2 RDF interpretations]], [[constraints#W3C negative entailment tests]];
- new decisions: *Literal kinds depend on the recognized datatypes*, *Countermodels over recognized datatypes*, *The finder works on normalized graphs*;
- amended decision: [[decisions#REFUTED is relative to the recognized datatypes]] (a REFUTED verdict names the `ds` it was checked over, and holds for every subset of it and for D₀).

**Requirements:**
- added: `countermodels#Countermodels over recognized datatypes`, `#Countermodel format over recognized datatypes`;
- modified: [[openspec:countermodels#Model presentations]], [[openspec:countermodels#Negative entailment conformance]], and `certificate-check#Recognized datatypes option` from `add-datatype-rules`;
- depends on: [[openspec:countermodels#Countermodel soundness]], and `rdf-semantics#Entailment over recognized datatypes` from `add-d-entailment`.
