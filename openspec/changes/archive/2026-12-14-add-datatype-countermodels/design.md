## Context

- Countermodels are `Presentation`s over `CDom` (`LeanRDF/Model/`). `SortKind` is `base | string | lang | dirLang | other | triple` (`other` is named `otherLit` in JSON). `kindOfLit` gives `string` for `xsd:string`, `lang`, `dirLang`, and `other` for every other typed literal. `dinterp` sets `IL l := some (.lit (normLit l))`, and a literal whose tag is not lowercase gets sort 0 because no `IL` produces it (`litNormal`). After `tighten-lexical-checks` (O6), an ill-typed string literal also gets sort 0.
- `checkCountermodel r g q P budget` with `checkCountermodel_sound_simple`, `_rdf`, `_rdfs` and `checkCountermodel_consistent` (`LeanRDF/Model/Check.lean`).
- After `add-triple-term-sorts` (O5), presentations also have a triple-sort table keyed by component sorts.
- `add-d-entailment` gives `XsdInterp ds`, the `Over` relations with `.over` and `.mono`, `Literal.vcanon` and `Graph.vnorm`; `add-datatype-rules` gives `--datatypes` and a suite runner that reads each test's `ds`.
- The W3C RDF 1.2 semantics suite has no negative entailment test with `xsd:integer`; `opaque-literal` is a positive one.

## Goals / Non-Goals

**Goals:**
- Countermodels whose acceptance proves `¬ g.DEntailsOver ds q`, `¬ g.RDFEntailsOver ds q` or `¬ g.RDFSEntailsOver ds q`.
- Every recorded countermodel keeps its verdict, and `checkCountermodel` and its theorems keep their statements.

**Non-Goals:**
- A completeness theorem over `ds` for the decision procedure of `add-rdfs-decision-procedure` (V1). It decides over D₀; an `Over` variant can follow.
- Countermodels for `rdf:JSON` or other unrecognized datatypes.

## Decisions

### Literal kinds depend on the recognized datatypes

`kindOfLitOver ds` and `litNormalOver ds` are new. For a literal of a datatype in `ds` they read the kind from `dvalue?` (`integer` for an integer value of `xsd:integer`, `decimal` for other numbers, and so on) and call a literal normal only when it is its own `vcanon ds`. For other literals they are `kindOfLit` and `litNormal`. `kindOfLitOver [] = kindOfLit` and `litNormalOver [] = litNormal` hold by definition. `WellFormedOver ds` checks purity with them, and `WellFormed := WellFormedOver []`.

- **Alternative rejected:** change `kindOfLit` and `litNormal` themselves. Under D₀, `"042"^^xsd:integer` denotes itself in `dinterp` and has kind `other`. Giving it kind `integer` and sort 0 there would change the meaning of recorded presentations and the statements behind `checkCountermodel_sound_*`.
- **Reason:** a literal's kind is a fact about the interpretation, and the interpretation depends on `ds`. Motivated by [[decisions#Countermodels as finite presentations]] and [[decisions#Sort-level conditions with lifting lemmas]].

### Countermodels over recognized datatypes

`Presentation.dinterpOver ds hw : XsdInterp ds` sets `IL l := some (lit (vcanon ds l))` on well-typed literals of `ds` and `none` on ill-typed ones. The three `IL_xsd_*` fields follow from `Literal.dvalue?_vcanon` and `Literal.vcanon_eq_iff`. New sort-level conditions: the class of `d` is exactly the sorts of the kinds in `d`'s value space (`decimal` covers the `integer` and `decimal` kinds), and under RDFS each `d` is an `rdfs:Datatype`. Each has a lifting lemma, and kind purity carries the class condition from sorts to elements as it does for `string_class` today. `checkCountermodelOver ds r g q P` runs `checkCountermodel` with `WellFormedOver ds` and these conditions.

```
theorem checkCountermodelOver_sound_rdfs (h : checkCountermodelOver ds .rdfs g q P b = .ok ()) :
    ¬ g.RDFSEntailsOver ds q
```

with `_rdf`, `_simple` (as `¬ g.DEntailsOver ds q`) and `checkCountermodelOver_consistent`. By `RDFSEntails.over`, acceptance also gives `¬ g.RDFSEntails q`.

- **Alternative rejected:** check the countermodel over D₀ and report it over `ds`. A model over D₀ need not identify `"042"` and `"42"`, so it can refute an entailment that holds over `[integer]`.
- **Reason:** motivated by [[decisions#Sort-level conditions with lifting lemmas]]; amends [[decisions#REFUTED is relative to the recognized datatypes]]: a REFUTED verdict names the `ds` it was checked over, and holds for every subset of it and for D₀.

### The finder works on normalized graphs

The finder runs on `g.vnorm ds` and `q.vnorm ds`, so literals with equal values share one canonical literal and one sort, and it gives every literal of the normalized query its own sort. It stays untrusted: a candidate it builds wrongly is rejected, and the verdict is UNKNOWN.

- **Reason:** motivated by [[decisions#Elpi finds, Lean checks]].

## Constraints

- RDF 1.2 Semantics §7.1 ([[constraints#RDF 1.2 RDF interpretations]]) binds `countermodels#Countermodels over recognized datatypes` (must).
- The W3C negative entailment tests ([[constraints#W3C negative entailment tests]]) bind `countermodels#Negative entailment conformance` (must).

## Risks / Trade-offs

- **Countermodel checks grow.** Four new kinds and one class condition per datatype. → They are linear in the sorts.
- **Two well-formedness predicates.** `WellFormed` and `WellFormedOver ds`. → One is the other at `[]`, by definition, and the lifting lemmas are proven once for `WellFormedOver`.
- **No W3C negative test exercises it.** The suite has no negative `xsd:integer` test. → `Tests/Model/Countermodels.lean` refutes different integer values and checks that equal values are never refuted.

## Implementation findings

- **A parallel `Over` layer.** `sortOf`, `sortOfLit`, `sden`, `sHolds`, `interp`, `dinterp`, `wfChecks` and `checkCountermodel` are kept verbatim, because V1's completeness proof (`decide/`) unfolds them. The `Over` forms (`sortOfOver`, `sdenOver`, `sHoldsOver`, `interpOver`, `dinterpOver`, `wfChecksOver`, `countermodelFailureOverSpec` and its indexed form) sit beside them; `kindOfLitOver []`, `litNormalOver []`, `litDenotesOver []`, `normLitOver []` and `sortOfLitOver []` reduce to the base forms by `rfl`, and `sortOfOver []` by induction.
- **`WellFormed` is an `abbrev`** for `WellFormedOver []`, so field notation and the decidability instance carry over. Its `lits` field became `LitsOK ∧ KindsOK ds` (`KindsOK []` is vacuous), which changed two proofs of V1 (`CandProps`, `CheckOk`) and `Interp.IL_wt` by one projection each; no statement changed. The lemmas about sorts and kinds (`kind_sortOf_base`, `kind_ttSort`, `sortOf_IS`, `sI_eq`, `sortOf_assign`) are generalized to `WellFormedOver ds`.
- **New presentation fields.** `intSort`, `decSort`, `boolSort`, `dtSort` default to 0 and are written to JSON only when non-zero, so recorded countermodels render byte for byte as before; their kinds are checked only for the kinds `kindsOver ds` uses.
- **Representatives.** `repTriplesOver ds` adds one literal of each value kind of `ds` (987654321, 123456.789, `true`, `2999-12-31T00:00:00Z`) and every denoting literal of the normalized query, all as objects of `⟨repIri, repProp, _⟩`; for `ds = []` it is `repTriples`.
- **The suite runner** runs every test with `result == "false"` under `findCountermodelOver ds`, the test's `ds`, and skips none for having datatypes; the continued-sort agreement test stays over D₀, since it compares with the base finder. Positive tests refuted: none of 17.
- **A countermodel names its datatypes.** `leanrdf-check` rejects (exit 3) a countermodel whose `datatypes` differ from `--datatypes`, or that names datatypes when the option is absent, so a model is never checked over a list other than the one it was built for.
- **tg edges to unarchived requirements.** `tg check` does not resolve `[[openspec:…]]` links from `tg.md/` to requirements of an unarchived change, so the `constrains::` edges of 5.3 point at the decisions *Countermodels over recognized datatypes* and *The finder works on normalized graphs*, with a `note` naming the requirement they bind.

## Open Questions

- An `Over` variant of V1's completeness theorem: is the canonical presentation of the closure under `rdfsRulesOver ds` always accepted by `checkCountermodelOver ds`?
