---
title: Countermodels
order: 6
summary: How LeanRDF proves that a query does not follow: finite presentations of interpretations, the verified model checker, its soundness theorems, the countermodel JSON, and the finder.
---
# Countermodels

A certificate proves that a query follows. To prove that it does *not* follow, LeanRDF checks a **countermodel**: an interpretation that satisfies the data and not the query. The untrusted finder builds one from the Elpi closure. `checkCountermodel` decides it, and the soundness theorems turn acceptance into non-entailment:

```lean
theorem checkCountermodel_sound_simple (h : checkCountermodel .simple g q P budget = .ok ()) : ¬ g.SimpleEntails q
theorem checkCountermodel_sound_rdf    (h : checkCountermodel .rdf    g q P budget = .ok ()) : ¬ g.RDFEntails q
theorem checkCountermodel_sound_rdfs   (h : checkCountermodel .rdfs   g q P budget = .ok ()) : ¬ g.RDFSEntails q
theorem checkCountermodel_consistent   (h : checkCountermodel .rdfs   g q P budget = .ok ()) :
    ∃ I : DInterp, I.IsRDFS ∧ I.Satisfies g
```

All four use only `propext`, `Quot.sound` and `Classical.choice`.

## Finite presentations of infinite models

A countermodel cannot be finite. `IT` and the literal value maps are injective, so the carrier of any interpretation with two resources is infinite, and the RDF and RDFS conditions quantify over every `rdf:_n` and every literal. A `Presentation` is a finite description of an infinite interpretation instead:

```lean
inductive CDom | base (i : Nat) | lit (l : Literal) | tt (x y z : CDom)
```

Every element has a sort:
- `base i` has sort `i`;
- a literal has its override's sort, or the default sort of its kind (`string`, `lang`, `dirLang`, `otherLit`, and over recognized datatypes `integer`, `decimal`, `boolean`, `dateTime`);
- a triple term has the sort its table entry gives for the sorts of its three components, `(s, p, o)`, or the default triple sort when the key is not listed: `sortOf (tt x y z) = ttSort (sortOf x) (sortOf y) (sortOf z)`.

Keying triple terms by their components lets a countermodel tell `<<( :a :b :c )>>` from `<<( :a :b :d )>>` when `:c` and `:d` have different sorts, while truth still depends only on sorts, so the check stays finite. The finder gives every triple term of the closure a triple sort of its own; the default triple sort stands for all the others.

The presentation lists the sorts with their kinds and IR/IP flags, a sort for each listed IRI with defaults for every other IRI and every other `rdf:_n`, an `IEXT` table over sorts, and the sorts of the data's blank nodes. `Presentation.dinterp` is the `DInterp` it describes:
- `IT := tt`, so `IT` is injective by construction;
- `IL l` is the literal itself with its tag lowercased, so the value maps are injective too;
- IR, IP and `IEXT` are read off the tables through `sortOf`.

## What the checker checks

1. **Well-formedness**: indices in range and pure kinds. A literal's sort has the literal's kind, and every literal sort is a default or an override sort. Every triple sort, the default and the table's, has kind `triple` and is a resource; table keys are in range and listed once.
2. **The regime's conditions, over sorts.** Every condition of `RDFConditions` and `RDFSConditions` has a sort-level form, and a lifting lemma proves that it makes the condition hold on every element. Conditions over all `rdf:_n` are checked on the listed ones and the default. The datatype classes hold through kind purity: a sort is in the class `xsd:string` exactly when its kind is `string`.
3. **The data holds** under the presentation's blank-node sorts.
4. **The query fails under every assignment** of resource sorts to its blank nodes. Truth depends only on sorts (`holds_iff`), so this covers every `A : BlankNode → CDom`. The search takes a step budget, and exceeding it is a rejection, never an acceptance.

A rejection names the first failed condition, the data triple that does not hold, or the assignment under which the query holds.

## Over recognized datatypes

Over a list `ds` of recognized XSD datatypes (`xsd:string`, `xsd:integer`, `xsd:decimal`, `xsd:boolean`, `xsd:dateTime`, see [recognized datatypes](/docs/entailment/#recognized-datatypes)), a literal's kind depends on `ds`. `kindOfLitOver ds` reads it from the literal's value when its datatype is in `ds`: `integer` for every integer value (of `xsd:integer` or of `xsd:decimal`), `decimal` for other numbers, `boolean`, `dateTime`; every other literal keeps its kind. `litNormalOver ds` calls a literal of `ds` a value only when it is its own canonical literal, so `"042"^^xsd:integer` cannot have a sort of its own over `[integer]`, as `"Tom"@EN` cannot have one anywhere. For `ds = []` both are `kindOfLit` and `litNormal`, by definition, and `WellFormed` is `WellFormedOver []`: every recorded countermodel reads and checks as it did.

`Presentation.dinterpOver ds` is an `XsdInterp ds`: a well-typed literal of `ds` denotes its canonical literal (`vcanon`), an ill-typed one nothing. `checkCountermodelOver ds r g q P` runs the checks above with `WellFormedOver ds`, and two more conditions over sorts:
- under `rdf` and `rdfs`, the class of each `d ∈ ds` is exactly the sorts of the kinds of its value space (`xsd:decimal` covers `integer` and `decimal`); kind purity lifts it to elements;
- under `rdfs`, each `d ∈ ds` is an `rdfs:Datatype`.

`checkCountermodelOver_sound_simple`, `_rdf` and `_rdfs` give `¬ g.DEntailsOver ds q`, `¬ g.RDFEntailsOver ds q` and `¬ g.RDFSEntailsOver ds q`, and `checkCountermodelOver_consistent` an RDFS model recognizing `ds`. Since every base entailment implies its `Over` form (`RDFEntails.over`), and the `Over` forms are monotone in `ds`, a refutation over `ds` also refutes over every subset of `ds` and over D₀. For example `{ex:a ex:p "1"^^xsd:integer}` does not entail `{ex:a ex:p "2"^^xsd:integer}` over `[integer]`, while `"042"` and `"42"` are never refuted: they have one value.

## The finder

`findCountermodel` (in `leanrdf-elpi`) adds a few representative triples to the data: an unlisted IRI, an `rdf:_n` used as a predicate, one literal of each kind, a triple term, and each IRI of the query. It saturates in Elpi under the regime's rules and builds the canonical presentation of the closure: one sort per term, the closure as the `IEXT` table. This is the Herbrand model of the closure, and it is a model only where the rules are complete for the data. When it is not, the checker rejects the candidate, and the verdict stays NOT DERIVED with the failed condition.

`findCountermodelOver ds` works on the value normalizations `g.vnorm ds` and `q.vnorm ds`, so literals with equal values share one canonical literal and one sort. It saturates under the regime's rules over `ds`, adds a representative of each value kind of `ds`, and gives every literal of the normalized query a sort of its own. It stays untrusted: a candidate it builds wrongly is rejected by `checkCountermodelOver`.

## JSON

```json
{"kind": "countermodel", "regime": "rdfs",
 "sorts": [{"kind": "base", "ir": true, "ip": false}, …],
 "iris": [["<http://example.org/tom>", 12], …], "defaultIri": 0, "defaultCmp": 1,
 "literals": {"string": 2, "lang": 3, "dirLang": 4, "other": 5},
 "overrides": [["\"Rex\"@en", 30], …], "tripleSort": 6, "tripleSorts": [[12, 8, 13, 54], …],
 "ext": [[7, 12, 20], …], "assign": [],
 "envelope": { … }}
```

Over recognized datatypes, sorts may have the kinds `integer`, `decimal`, `boolean` and `dateTime`, `literals` names their default sorts, and the optional field `"datatypes": ["xsd:integer"]` lists the datatypes the countermodel is checked over. A missing `datatypes` reads as `[]`: the countermodel is over D₀.

`tripleSorts` lists `[s, p, o, k]`: triple terms whose components have sorts `s`, `p` and `o` have sort `k`. It is optional: a countermodel without it has an empty table, so files written before the table existed read and check as they did.

`leanrdf-demo --countermodel OUT.json` writes it, with the envelope of version-2 certificates. `leanrdf-check --countermodel FILE` verifies it. See [the command-line tools](/docs/cli/#leanrdf-check) and [`examples/countermodels/`](https://github.com/Volland/rdf-lean/tree/main/examples/countermodels).

## What REFUTED means

- **Relative to D.** A refutation is for D = {xsd:string, rdf:langString, rdf:dirLangString}, or, checked with `checkCountermodelOver ds`, for D₀ and `ds`; the verdict names them. A refutation over `ds` holds for every subset of `ds` and for D₀, not for larger lists: with more recognized datatypes, an ill-typed `xsd:integer` literal would make the data unsatisfiable, and then everything would follow.
- **Simple, RDF and RDFS only.** OWL countermodels are not implemented.
- **Triple terms are told apart by their components' sorts.** Two triple terms whose components have the same sorts share a sort. The finder gives every closure atom its own sort, so this does not arise for the terms of the data. On the W3C RDF 1.2 semantics suite all four negative tests are refuted, and none of the 17 positive tests is, `opaque-literal` over `[integer]` included.
