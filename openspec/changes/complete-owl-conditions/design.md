## Context

- `OWLConds I` (`owl/LeanRDFOwl/Semantics.lean`) has one field per condition a rule uses. For `rdfs:domain`, `rdfs:range`, `rdfs:subPropertyOf` and `owl:equivalentProperty` it keeps rule-shaped consequences of the "iff" (`domain_sub`, `eqProp_of_sub`, …), not the extensional reverse direction. Lists appear only through `ListOf` in `intersection` and `propertyChain`; cardinality only for zero and one, through the literals `zero` and `one`.
- `DInterp.IsOWL I := I.IsRDFS ∧ OWLConds I.toSimpleInterp` and `Graph.OWLEntails` quantify over `DInterp`, whose recognized datatypes are `xsd:string`, `rdf:langString` and `rdf:dirLangString` ([[simplifications#Three recognized datatypes with abstract values]]).
- OWL 2 RDF-Based Semantics: Definition 4.2 makes an OWL 2 RDF-Based interpretation one that meets the conditions of Section 5. The comprehension conditions are informative (Section 8) and are not part of the definition. Definition 4.1 requires the datatype map to contain the OWL 2 datatypes of Section 3.3 with their facets.
- Section 5 has fifteen subsections: 5.1 parts of the universe, 5.2 vocabulary classes, 5.3 vocabulary properties, 5.4 Boolean connectives, 5.5 enumerations, 5.6 property restrictions, 5.7 datatype restrictions, 5.8 the RDFS vocabulary, 5.9 equivalence and disjointness, 5.10 n-ary disjointness, 5.11 property chains, 5.12 inverses, 5.13 property characteristics, 5.14 keys, 5.15 negative property assertions. Some docstrings in `Semantics.lean` cite a neighbouring subsection (for example `sameAs` as §5.10; it is §5.9).
- The RDFS countermodels already say what they are relative to: `datatypesNote` is printed with every refutation.

## Goals / Non-Goals

**Goals:**
- A transcription of §5 that a reviewer can read table by table against the specification.
- `OWLCondsFull → OWLConds` as a theorem, so the soundness of the OWL rules for the full semantics is proven, not argued.
- A model of the full conditions, so they are not contradictory.
- A base that a later OWL countermodel checker can check presentations against.

**Non-Goals:**
- Facets and datatype restrictions (§5.7), and the OWL 2 datatype map of Definition 4.1.
- The comprehension conditions.
- An OWL countermodel checker or finder.
- Changing `OWLConds`, `OWLEntails`, any rule, or the checker's verdicts.

## Decisions

### Full conditions as a separate structure

`OWLCondsFull` is new and sits beside `OWLConds`; it does not replace it.

```lean
-- new, owl/LeanRDFOwl/Full.lean
structure OWLCondsFull (I : SimpleInterp) : Prop where
  universe        : Full.Universe I          -- §5.1
  vocabClasses    : Full.VocabClasses I      -- §5.2, Table 5.2
  vocabProps      : Full.VocabProps I        -- §5.3, Table 5.3
  boolean         : Full.Boolean I           -- §5.4
  enumeration     : Full.Enumeration I       -- §5.5
  restrictions    : Full.Restrictions I      -- §5.6
  rdfsVocab       : Full.RDFSVocab I         -- §5.8
  equivalence     : Full.Equivalence I       -- §5.9
  nary            : Full.NAry I              -- §5.10
  chains          : Full.Chains I            -- §5.11
  inverse         : Full.Inverse I           -- §5.12
  characteristics : Full.Characteristics I   -- §5.13
  keys            : Full.Keys I              -- §5.14
  npa             : Full.NPA I               -- §5.15
  numbers         : Full.Numbers I           -- not §5: stands in for Definition 4.1, see below
def DInterp.IsOWLFull (I : DInterp) : Prop := I.IsRDFS ∧ OWLCondsFull I.toSimpleInterp
def Graph.OWLFullEntails (g h : Graph) : Prop :=
  ∀ I : DInterp, I.IsOWLFull → I.Satisfies g → I.Satisfies h
```

Each section structure has one field per row of the specification's table, named after the vocabulary term, with a docstring quoting the row. An "iff" row is one `↔` field. Sequences use `ListOf`, as `OWLConds` does.

```lean
-- examples of rows, new
-- §5.8: ⟨p, c⟩ ∈ IEXT(I(rdfs:domain)) iff p ∈ IP, c ∈ IC, ∀ x y, ⟨x, y⟩ ∈ IEXT(p) → x ∈ ICEXT(c)
domain : ∀ p c, I.IEXT (I.IS rdfs.domain) p c ↔
  I.IP p ∧ I.IC c ∧ ∀ x y, I.IEXT p x y → I.InClass x c
-- §5.4: "if s sequence of c1,…,cn ∈ IR then (z,s) ∈ IEXT(owl:unionOf)
--   iff z, c1, …, cn ∈ IC, ICEXT(z) = ICEXT(c1) ∪ … ∪ ICEXT(cn)"
unionOf : ∀ z l cs, ListOf I l cs →
  (I.IEXT (I.IS unionOf) z l ↔
    I.IC z ∧ (∀ c ∈ cs, I.IC c) ∧ ∀ y, I.InClass y z ↔ ∃ c ∈ cs, I.InClass y c)
-- §5.4, the same shape with ∩:
intersectionOf : ∀ z l cs, ListOf I l cs →
  (I.IEXT (I.IS intersectionOf) z l ↔
    I.IC z ∧ (∀ c ∈ cs, I.IC c) ∧ ∀ y, I.IR y → (I.InClass y z ↔ ∀ c ∈ cs, I.InClass y c))
-- §5.5: "if s sequence of a1,…,an ∈ IR then (z,s) ∈ IEXT(owl:oneOf)
--   iff z ∈ IC, ICEXT(z) = {a1,…,an}"
oneOf : ∀ z l as, ListOf I l as →
  (I.IEXT (I.IS oneOf) z l ↔ I.IC z ∧ ∀ y, I.InClass y z ↔ y ∈ as)
```

The premise "s sequence of c1,…,cn ∈ IR" is `ListOf I l cs` alone: every element of a `ListOf` is an object of `rdf:first`, so it is in `IR` by `IEXT_wt`. Everything the specification puts after "iff" stays after `↔`, including the members' class membership. Moving `∀ c ∈ cs, I.IC c` into the premise would weaken the row (it would say nothing about a union whose members are not known to be classes), and the "only if" half `OWLConds.unionOf` of `add-list-rule-expansion`, which concludes that the members are classes, would not follow.

The same check applies to every list row; this is the audit, by row:

| row | §  | after "iff" |
|---|---|---|
| `owl:intersectionOf` (classes) | 5.4 | `z ∈ IC`, every `cₖ ∈ IC`, extension equality on `IR` |
| `owl:intersectionOf` (data ranges) | 5.4 | `z ∈ IDC`, every `dₖ ∈ IDC`, extension equality on `LV` |
| `owl:unionOf` (classes, data ranges) | 5.4 | as `intersectionOf`, with ∪ |
| `owl:oneOf` (individuals) | 5.5 | `z ∈ IC`, `ICEXT(z) = {a₁,…,aₙ}`; the elements are only in `IR` (premise) |
| `owl:oneOf` (data values) | 5.5 | `z ∈ IDC`, `ICEXT(z) = {v₁,…,vₙ}`; premise: the elements are in `LV` |
| `owl:propertyChainAxiom` | 5.11 | `p ∈ IP`, every `pₖ ∈ IP`, the chain inclusion; premise also `n ≥ 1` |
| `owl:hasKey` | 5.14 | `c ∈ IC`, every `pₖ ∈ IP`, the key condition |
| `owl:disjointUnionOf` | 5.10 | `c` and every `cₖ ∈ IC`, union equality, pairwise disjointness |
| `owl:AllDisjointClasses` with `owl:members` | 5.10 | every `cₖ ∈ IC`, pairwise disjointness |
| `owl:AllDisjointProperties` with `owl:members` | 5.10 | every `pₖ ∈ IP`, pairwise disjointness |
| `owl:AllDifferent` with `owl:members` or `owl:distinctMembers` | 5.10 | pairwise `aⱼ ≠ aₖ` |

The two existing list fields of `OWLConds`, `intersection` and `propertyChain`, already conclude the members' membership (`∀ c ∈ cs, I.IC c`, `∀ q ∈ ps, I.IP q`), so they follow from these rows by projection. Task 2.2 repeats this audit against the specification text, row by row.

- **Alternative rejected:** strengthen `OWLConds` to the full conditions. Every existing rule proof would then work against a larger structure, the vacuity model would have to satisfy every condition at once, and every downstream user who builds an `OWLConds` value would break.
- **Alternative rejected:** a flat structure with one field per row (about 150 fields). The section structures follow the specification's layout, so the review of each table is local.
- **Reason:** the rule side keeps its small, rule-shaped interface; the full side is a separate, reviewable transcription, joined by one theorem. Motivated by [[decisions#OWL 2 RL as sound rules over a subset of the RDF-Based conditions]] and [[decisions#Layered interpretations with a core]]; bound by [[constraints#OWL 2 RDF-Based Semantics]].

### The full conditions imply the rule conditions

```lean
-- new, owl/LeanRDFOwl/FullImplies.lean
theorem OWLCondsFull.toOWLConds {I : DInterp} (hR : I.IsRDFS)
    (h : OWLCondsFull I.toSimpleInterp) : OWLConds I.toSimpleInterp
theorem DInterp.IsOWLFull.toIsOWL {I : DInterp} : I.IsOWLFull → I.IsOWL
theorem Graph.OWLEntails.toFull {g q : Graph} : g.OWLEntails q → g.OWLFullEntails q
-- check/LeanRDFCheck/Regime.lean, new
theorem checkRegime_owl_full {r g q c} (hr : r = .owl ∨ r = .el)
    (h : checkRegime r g q c = .ok ()) : g.OWLFullEntails q
theorem checkRegimeClash_owl_full {r g c} (hr : r = .owl ∨ r = .el)
    (h : checkRegimeClash r g c = .ok ()) : ¬ ∃ I : DInterp, I.IsOWLFull ∧ I.Satisfies g
```

The proof of `toOWLConds` is one lemma per field of `OWLConds`. Most are a projection of a full row. The rule-shaped fields need a short argument from the extensional rows: `domain_sub` from `rdfsVocab.domain` and `rdfsVocab.subClassOf`; `eqProp_of_sub` from `equivalence.equivalentProperty` and `rdfsVocab.subPropertyOf`; `maxCard1` and `maxQCard1` from `AtMost … 1`; `maxCard0` and `maxQCard0` from `AtMost … 0`; `axioms` from Table 5.2 (`owl:Thing`, `owl:Nothing` are classes) and Table 5.3 (the annotation properties are in `IOAP`). `IP_iff` comes from the RDFS interpretation, which is why the theorem takes `I.IsRDFS`.

If a field of `OWLConds` does *not* follow, that is a soundness finding about the existing library, not a proof obligation to weaken: the field is corrected in `OWLConds` and its rules re-proven, in this change.

- **Alternative rejected:** state soundness of each rule directly against `OWLCondsFull` and drop `OWLConds`. It would redo every rule proof for no gain in what is proven.
- **Reason:** one theorem turns every existing soundness result into one about the full conditions, with no change to their statements. Motivated by [[decisions#Regimes as a closed inductive with a soundness theorem]].

### Counting through lists of distinct values

```lean
-- new
def AtMost (I : SimpleInterp) (p x : I.Dom) (n : Nat) : Prop :=
  ∀ ys : List I.Dom, ys.Nodup → (∀ y ∈ ys, I.IEXT p x y) → ys.length ≤ n
def AtLeast (I : SimpleInterp) (p x : I.Dom) (n : Nat) : Prop :=
  ∃ ys : List I.Dom, ys.Nodup ∧ ys.length = n ∧ ∀ y ∈ ys, I.IEXT p x y
-- and AtMostQ, AtLeastQ with an extra class c: y ∈ ICEXT(c)
def nni (n : Nat) : Literal := .typed (toString n) ⟨xsd ++ "nonNegativeInteger"⟩
```

`#{y | ⟨x, y⟩ ∈ IEXT(p)} ≤ n` is `AtMost I p x n`; `≥ n` is `AtLeast I p x n`; `= n` is both. These are exact for infinite extensions too. The rows of §5.6 for `owl:maxCardinality`, `owl:minCardinality`, `owl:cardinality` and their qualified forms (`owl:onClass`, `owl:onDataRange`) quantify over `k : Nat` and `n` with `I.IL (nni k) = some n`.

- **Alternative rejected:** a `Finset`-based count. The core and `leanrdf-owl` require no Mathlib (Mathlib enters only with the external CertifyingDatalog cross-check, [[constraints#CertifyingDatalog needs Mathlib]]), and extensions may be infinite.
- **Reason:** lists of distinct values state the count with the core's `List.Nodup`, and give `maxCard1` and `maxCard0` of `OWLConds` with a few lines each.

### Full conditions relative to the recognized datatypes

§5.7 is not transcribed. The datatype side of §5.2–§5.6 (`rdfs:Datatype`, data ranges, `owl:onDataRange`, `owl:datatypeComplementOf`) is transcribed over the datatypes `DInterp` recognizes, and numbers and `owl:hasSelf`'s `"true"^^xsd:boolean` are read through canonical literals. A row that needs a value space LeanRDF does not have is stated over `I.IL` of canonical literals only.

So `OWLFullEntails` is OWL 2 RDF-Based entailment relative to D₀ = {`xsd:string`, `rdf:langString`, `rdf:dirLangString`} and the canonical literals of *Cardinality literals as a hypothesis field*, without facets. This is recorded as the simplification *OWL 2 full conditions relative to LeanRDF's datatypes* (`impact: scope`), which deviates from [[constraints#OWL 2 RDF-Based Semantics]] (Definition 4.1) and [[constraints#XSD datatypes]].

- **Alternative rejected:** wait for `add-d-entailment` (O1). The object side of §5, which is what OWL 2 RL and EL rules use, does not need value spaces, and O1 does not add facets either.
- **Reason:** the object conditions become a theorem now; the datatype gap is the same one the RDFS regimes already state.

### Cardinality literals as a hypothesis field

`IL` is partial, and nothing in `DInterp` constrains a literal of an unrecognized datatype. Without a further hypothesis, `I.IL (nni 2)` may be `none`, which makes every row for 2 vacuous, or equal to `I.IL (nni 3)`, which makes `owl:cardinality 2` and `owl:cardinality 3` the same restriction and the exact rows contradictory for it. The same holds for `"true"^^xsd:boolean` in the `owl:hasSelf` row. A model of such rows is not an OWL 2 interpretation, so a countermodel built on it would refute nothing.

The choice is a field of `OWLCondsFull`, not a hypothesis on each theorem:

```lean
-- new; boolTrue := "true"^^xsd:boolean, also new
structure Full.Numbers (I : SimpleInterp) : Prop where
  nni_def  : ∀ k, ∃ n, I.IL (nni k) = some n
  nni_inj  : ∀ k k' n, I.IL (nni k) = some n → I.IL (nni k') = some n → k = k'
  true_def : ∃ t, I.IL boolTrue = some t
  true_ne  : ∀ k t n, I.IL boolTrue = some t → I.IL (nni k) = some n → t ≠ n
  apart    : ∀ l k n, l.IsRecognized → I.IL l = some n → I.IL (nni k) ≠ some n ∧ I.IL boolTrue ≠ some n
```

(`Literal.IsRecognized`, new: the literal's datatype is one of the three that `DInterp` recognizes.) The field is not a row of §5. It stands in for the part of Definition 4.1 that puts `xsd:nonNegativeInteger` and `xsd:boolean` in the datatype map, restricted to canonical literals.

It costs nothing on the positive side. `toOWLConds` does not use it, so `OWLEntails.toFull` and the lifted checker theorems keep their proofs; and every interpretation with the OWL 2 datatype map meets it, so it excludes no intended interpretation. On the negative side it is what makes a countermodel meaningful: `fullModel_isOWLFull` must give distinct values to every `nni k`, so its carrier contains a copy of `Nat`.

Even with `numbers`, an `OWLCondsFull` model is an OWL 2 interpretation only relative to D₀ = {`xsd:string`, `rdf:langString`, `rdf:dirLangString`} plus these canonical literals: non-canonical forms (`"02"^^xsd:nonNegativeInteger`) and other numeric types (`"2"^^xsd:integer`) are not read as numbers, and no other datatype of Definition 4.1 is interpreted.

- **Alternative rejected:** a hypothesis on each theorem that needs it. Only the countermodel side needs it, but a checker that forgot it would accept degenerate models; as a field, `IsOWLFull` cannot be met without it.
- **Alternative rejected:** leave `IL (nni k)` unconstrained and document the gap. A countermodel could then leave `I.IL (nni 1)` undefined, so that no `owl:maxCardinality 1` row applies, and "refute" an entailment that holds; a collision of two cardinalities would make the exact rows contradictory for those restrictions.
- **Reason:** bound by [[constraints#OWL 2 RDF-Based Semantics]] (Definition 4.1) and [[constraints#XSD datatypes]]; motivated by [[decisions#Countermodels as finite presentations]]. O1 (`add-d-entailment`) may later replace the field by recognizing `xsd:nonNegativeInteger` and `xsd:boolean`.

### OWL refutations need the full conditions

A later OWL countermodel checker must check a presentation against `OWLCondsFull`, never against `OWLConds` alone. A model of `OWLConds` alone proves `¬ g.OWLEntails q`, which does not refute OWL 2 entailment, because `OWLConds` admits interpretations the specification does not.

A model of `OWLCondsFull` is not an OWL 2 RDF-Based interpretation either. It interprets D₀ = {`xsd:string`, `rdf:langString`, `rdf:dirLangString`} and, through `numbers`, the canonical cardinality literals and `"true"^^xsd:boolean`, not the datatype map of Definition 4.1. So `¬ g.OWLFullEntails q` refutes OWL 2 entailment *relative to D₀ and canonical literals* only: an entailment that depends on another datatype, a facet or a non-canonical numeral may be refuted although the specification has it. The verdict must say so, as `datatypesNote` does for RDFS, and must never be presented as plain non-entailment. Positive results are not affected: a proven `OWLFullEntails` holds in every intended interpretation.

- **Alternative rejected:** OWL countermodels against `OWLConds`. Their "refuted" would be a statement about LeanRDF's subset, which [[decisions#Demo never claims non-entailment]] forbids presenting as non-entailment.
- **Reason:** motivated by [[decisions#Countermodels as finite presentations]] and [[decisions#Demo never claims non-entailment]].

## Constraints

- [[constraints#OWL 2 RDF-Based Semantics]] (W3C Recommendation, 11 December 2012, Definitions 4.1 and 4.2, §5.1–§5.15) binds every field of `OWLCondsFull`. It now also `constrains` the new requirements.
- [[constraints#XSD datatypes]] binds the reading of `"n"^^xsd:nonNegativeInteger` and `"true"^^xsd:boolean` through canonical lexical forms, and the field `numbers`, which gives them distinct values.

## Risks / Trade-offs

- **Transcription errors.** A wrong row of `OWLCondsFull` is not caught by `toOWLConds` if `OWLConds` does not use it. → Each field quotes its table row; a review task compares all tables; the non-vacuity model catches contradictory rows; the countermodel catches a row that is too strong to allow a non-entailment the specification allows.
- **Model effort.** A model must satisfy every "iff" at once, including `rdfs:subClassOf` as inclusion of extensions and `owl:sameAs` as identity. → Build it with `Prop`-valued extensions defined by the conditions themselves on a small free carrier, as `OwlTests/Model.lean` does, and prove it without `native_decide`. This is the largest task; it may need the presentation lemmas of `add-countermodels`.
- **Merge order with `add-list-rule-expansion`.** O2 adds seven fields to `OWLConds`, so `toOWLConds` must prove them. → If O2 lands first, task 3.1 proves them here. If this change lands first, O2's task 1.4 adds one lemma per field to `FullImplies.lean`; each is a projection of a row in the audit table above (the "only if" half, with the members' class membership taken from the right-hand side), so no row changes.
- **Cardinality literals.** `numbers` is an assumption on the interpretation, not a theorem. → It is listed in the simplification, it is not used by `toOWLConds`, and it is the first thing O1 can discharge.
- **Expectations.** A reader may take `OWLFullEntails` for entailment with the OWL 2 datatype map. → The simplification, the docstring and the verdict text name the datatypes.

## Open Questions

- Should `OWLCondsFull` include the "IR ≠ ∅" style rows of §5.1 that `SimpleInterp` already ensures by construction, as redundant fields, or omit them with a lemma? This design omits them with a lemma, so that a model need not re-prove them.

## Findings during implementation

- **`OWLConds.avf` did not follow.** It stated `x ∈ ICEXT(r) ↔ ∀ y, ⟨x, y⟩ ∈ IEXT(p) → y ∈ ICEXT(c)` for every element `x`, so an element outside `IR` with no values would have to be in the restriction, which forces it into `IR`. The specification's set `{x | …}` ranges over `IR`. The field now reads `∀ x, I.IR x → (…)`, and `cls-avf`, `scm-avf1` and `scm-avf2` are re-proven (they always had a member of a class at hand, which is in `IR`). No verdict changes.
- **`owl:onProperties`.** Rows 2 and 4 of Table 5.6 put the tuple `(y₁, …, yₙ)` in `ICEXT(c)`. No element denotes a tuple, so the rows are transcribed for a sequence of one property, and the simplification says so.
- **Data forms of §5.4 and §5.5.** The data-range rows of `owl:intersectionOf`, `owl:unionOf` and `owl:oneOf` are "iff" rows with `n ≥ 1` in the premise (`intersectionOfData`, `unionOfData`, `oneOfData`); `owl:datatypeComplementOf` is "iff" over `IDC`.
- **Names.** The field for §5.1 is `univ`, because `universe` is a Lean keyword. The lemmas of the scenarios are `DInterp.IsOWLFull.domain_of`, `cardinality_eq`, `unionOf_classes`, `nni_ne` and `oneOf_iff`.
- **Edges into the new requirements.** `tg check` resolves `[[openspec:owl-rl#…]]` from `tg.md/` only once the requirement is in `openspec/specs/`, so until the change is archived the two `constrains` edges of task 5.2 target the decisions that realize those requirements, with a `note` naming each requirement.
