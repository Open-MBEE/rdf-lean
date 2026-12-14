## Why

The semantics recognizes three datatypes, `xsd:string`, `rdf:langString` and `rdf:dirLangString`, with abstract values ([[simplifications#Three recognized datatypes with abstract values]]). Every other literal is interpreted only through `IL`, so `"042"^^xsd:integer` and `"42"^^xsd:integer` are unrelated terms to every rule and interpretation, and `"c"^^xsd:integer` is not ill-typed. Since `add-xsd-values`, `LeanRDF.Xsd` computes exact values for queries and validation (`Literal.value?`, proven canonical forms), but entailment does not use them.

This blocks three things:
- numeric and temporal conditions in rules, which policy decisions (F9) need ("age ≥ 18", "expires before");
- the two W3C RDF 1.2 semantics tests that need `xsd:integer` (`opaque-literal`, `malformed-literal`);
- refutations relative to a larger D: today REFUTED says "with D = {xsd:string, rdf:langString, rdf:dirLangString}" ([[decisions#REFUTED is relative to the recognized datatypes]]).

Roadmap feature F8 is split into four changes. This one is the semantic base: it recognizes `xsd:string`, `xsd:integer`, `xsd:decimal`, `xsd:boolean` and `xsd:dateTime` in a new interpretation structure, with the proven `LeanRDF.Xsd` values, and defines entailment over any subset of them. It adds no rule, no checker and no command-line option. The other three build on it:
- `add-datatype-rules`: guards, datatype rules, clashes and certificate checking over the recognized datatypes, and the two W3C tests;
- `add-datatype-countermodels`: countermodels over the recognized datatypes;
- `add-value-comparison-guards`: comparison guards over values.

## What Changes

- **Values.** A new type `Xsd.DType` (`string | integer | decimal | boolean | dateTime`), a value type `Xsd.DValue` (`str | num (q : Rat) | bool | dateTime`), and `Literal.dvalue?`. `dvalue?` matches the datatype IRI against the five IRIs first and calls `Literal.value?` only for them. `value?` also gives integer values to the derived types (`xsd:int`, `xsd:long`, …), and `dvalue?` gives `none` for them. Integers and decimals share `num`, since the value space of `xsd:integer` is a subset of that of `xsd:decimal`. `Literal.vcanon ds` maps a well-typed literal of a datatype in `ds` to the canonical literal of its value. Round trips are proven for all five types; `DateTime.parse_canonical` and a lemma that parsed decimals have a finite expansion are new.
- **Interpretations.** The existing `DInterp` and its entailment relations do not change. A new structure `XsdInterp (ds : List DType) extends DInterp` adds: a well-typed literal of a datatype in `ds` denotes, two such literals denote the same element exactly when their values are equal, and an ill-typed one denotes nothing. New conditions `XsdInterp.IsRDF` and `XsdInterp.IsRDFS` add `ICEXT(I(d))` = the value space of `d` for each `d ∈ ds`, and `d rdf:type rdfs:Datatype` under RDFS.
- **Entailment over `ds`.** New relations `Graph.DEntailsOver ds`, `Graph.RDFEntailsOver ds` and `Graph.RDFSEntailsOver ds`. Each existing relation implies its `Over` form (`RDFSEntails.over` and the others), and the `Over` forms are monotone in `ds`. These are new theorems beside the existing ones. Every existing theorem keeps its statement.
- **Value normalization.** `Graph.vnorm ds` replaces every literal of `ds` by its canonical literal, inside triple terms too, and `XsdInterp.satisfies_vnorm` proves that this preserves satisfaction. `add-datatype-rules` checks certificates through it.
- **Non-vacuity.** A kernel-checked RDFS `XsdInterp` over the five datatypes, and a non-entailment between different integer values. The small-model family gains a parameter `ds`; `ds = []` is today's model.

## Capabilities

### New Capabilities

None.

### Modified Capabilities

- `xsd-values`: recognized datatypes, their values (none for ill-typed strings), and canonical literals with round-trip theorems.
- `rdf-semantics`: XSD interpretations, their conditions, entailment over recognized datatypes, value normalization, and non-vacuity.

## Impact

**Roadmap:** Ontology/verification track, item O1, part 1 of 4 (roadmap F8). No hard dependency: `XsdInterp` extends `DInterp` and composes with `tighten-lexical-checks` (O6), which makes `DInterp.strVal` partial, in either order. On the agreed track order O6 → `add-triple-term-sorts` (O5) → `add-rdfs-decision-procedure` (V1) → O1, archive after `add-rdfs-decision-procedure`. This change does not change `DInterp`, `rdfsRules` or any existing relation, so the proofs of V1 over D₀ are not affected. `add-datatype-rules`, `add-datatype-countermodels` and `add-value-comparison-guards` depend on this change.

**Code:**
- new `LeanRDF/Xsd/Recognized.lean` (`DType`, `DValue`, `Literal.dvalue?`, `DValue.InSpace`, `Literal.vcanon`, round trips), `LeanRDF/Xsd/DateTime.lean` (`parse_canonical`), `LeanRDF/Xsd/Lexical.lean` (finite expansion of parsed decimals);
- new `LeanRDF/Semantics/Xsd.lean` (`XsdInterp`, conditions, `XsdCore`, `Over` relations, `vnorm`);
- `Tests/Semantics/SmallModel.lean` (a parameter `ds`; `ds = []` is today's model), new `Tests/Semantics/XsdModel.lean`, `Tests/Xsd/Values.lean`, `Tests/Core/Axioms.lean`;
- `site/content/docs/entailment.md`.

**tg.md sections touched:**
- binding decisions: [[decisions#Three recognized datatypes with abstract values]], [[decisions#Exact XSD values with proven canonical forms]], [[decisions#Layered interpretations with a core]], [[decisions#Small models become free triple-term extensions]], [[decisions#Semantics tested against vacuity]], [[decisions#Axiom-clean library]];
- binding constraints: [[constraints#RDF 1.2 RDF interpretations]], [[constraints#RDF 1.2 RDFS conditions]], [[constraints#XSD datatypes]], [[constraints#Ill-typed literals have no denotation]];
- new decisions: *Recognized datatypes as a parameter of a separate interpretation*, *Values only for the five recognized IRIs*, *Value equality as a relation on literals*, *Canonical literals as values*, *rdf:JSON stays unrecognized*;
- narrowed simplification: [[simplifications#Three recognized datatypes with abstract values]] (the base relations keep three; the `Over` relations recognize five).

**Requirements:**
- added: `xsd-values#Recognized datatypes and their values`, `#Ill-typed strings have no value`, `#Canonical literals of values`; `rdf-semantics#XSD interpretations`, `#XSD semantic conditions`, `#Entailment over recognized datatypes`, `#Value normalization`, `#XSD semantics is not vacuous`;
- depends on: [[openspec:xsd-values#Lexical-to-value mapping]], [[openspec:xsd-values#Canonical forms]].
