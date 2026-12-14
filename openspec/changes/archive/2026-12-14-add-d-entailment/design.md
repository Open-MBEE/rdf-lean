## Context

- `DInterp` (`LeanRDF/Semantics/Interpretation.lean`) recognizes D₀ = `{xsd:string, rdf:langString, rdf:dirLangString}` with abstract injective value fields `strVal`, `langVal`, `dirLangVal`. `RDFConditions`, `RDFSConditions`, `RDFSCore` and `RDFCore` (`LeanRDF/Semantics/RDFS.lean`) and the four relations in `LeanRDF/Semantics/Entails.lean` are stated over it.
- `Literal.value?` (`LeanRDF/Xsd/Value.lean`) maps literals of `xsd:string`, `boolean`, `integer` and its derived types (`int`, `long`, …, through `integerTypes`), `decimal`, `double`, `float` and `dateTime` to `XsdValue`. A derived integer type gets `.integer n`, the same value as `xsd:integer`. Proven: `parseInteger_canonical`, `parseDecimal_canonical`, `parseBoolean_canonical`, `compare_integer_iff`, `compare_decimal_iff`. `DateTime` stores the local fields and the offset; `24:00:00` is read as the next day ([[decisions#Exact XSD values with proven canonical forms]]).
- The small-model family (`Tests/Semantics/SmallModel.lean`) has carrier `Term` ([[decisions#Small models become free triple-term extensions]]), and the OWL test model is built on it.
- F8 is split into four changes. This one defines the semantics. `add-datatype-rules` adds rules, clashes and certificate checking over it, `add-datatype-countermodels` countermodels, and `add-value-comparison-guards` comparison guards.

## Goals / Non-Goals

**Goals:**
- An interpretation structure, conditions and entailment relations for D-, RDF- and RDFS-entailment recognizing any subset `ds` of five XSD datatypes, with values from `LeanRDF.Xsd`.
- Bridge theorems from the existing relations to the new ones.
- A value normalization of graphs that preserves satisfaction, for the checking in `add-datatype-rules`.
- Every existing theorem keeps its statement.

**Non-Goals:**
- Rules, guards, clashes, certificate checking, countermodels and the command line. They are in the three follow-up changes.
- `rdf:JSON`, `xsd:double`, `xsd:float`, the derived integer types (`xsd:int`, `xsd:long`, …), `xsd:date` and the other XSD types. See *rdf:JSON stays unrecognized*.
- Making the base relations (`RDFSEntails`, …) recognize the new datatypes. They stay over D₀.
- Datatype entailments that need reasoning about value spaces beyond membership, such as `xsd:integer rdfs:subClassOf xsd:decimal`, which RDFS does not entail.

## Decisions

### Recognized datatypes as a parameter of a separate interpretation

`XsdInterp (ds : List DType) extends DInterp` adds the value conditions for the datatypes in `ds`. The relations `DEntailsOver ds`, `RDFEntailsOver ds` and `RDFSEntailsOver ds` quantify over it. `DInterp` and the four existing relations do not change.

- **Alternative rejected:** add the new datatypes to `DInterp`. In RDF 1.2 Semantics D is a parameter of the entailment relations: each D gives its own relation, and the W3C tests name theirs. The existing theorems are statements at D₀, and they are kept there. Changing `DInterp` would replace each of them by a statement at a larger D under the same name, so a reader of `Derives.sound` or `checkQuery_sound` could no longer tell which relation it is about.
- **Alternative rejected:** a fixed D₁ with all five types. A W3C test lists its own recognized datatypes; an entailment over D₁ is weaker than one over the test's smaller D, so a positive test would be proven only for a larger D than it states.
- **Reason:** the `Over` relations are new statements beside the base ones, not replacements. `RDFSEntails.over : g.RDFSEntails h → g.RDFSEntailsOver ds h` and `RDFSEntailsOver.mono : ds ⊆ ds' → g.RDFSEntailsOver ds h → g.RDFSEntailsOver ds' h` follow from inclusion of the classes. A positive result is stated for exactly the `ds` it needs, and a refutation over all five types refutes over every subset and over D₀. Motivated by [[constraints#RDF 1.2 RDF interpretations]] (D is a parameter of the spec's entailment relations) and [[decisions#Layered interpretations with a core]]; amends [[decisions#Three recognized datatypes with abstract values]].

### Values only for the five recognized IRIs

`Literal.dvalue?` matches the datatype IRI against `DType.iri` of the five types and, only on a match, applies the lexical mapping `Literal.value?` uses for that IRI (`DType.lexValue`: `parseInteger`, `parseDecimal`, `parseBoolean`, `DateTime.parse`). It does not call `value?` itself: `value?` finds the local name with `String.startsWith`, which the kernel cannot unfold in a module, and the model proofs need `dvalue?` to reduce by `decide +kernel`. The test `dvalue?_eq_value?` (`Tests/Xsd/Values.lean`) proves the two agree on the five IRIs, apart from the string check. Every other datatype, including `xsd:int` and the other derived integer types, gives `none`. For `xsd:string` it also requires `Xsd.isStringLexical lex`: `Literal.value?` gives every string a value (`LeanRDF/Xsd/Value.lean`, `some (.string lex)` with no lexical check), so without the check `"a\u0000b"^^xsd:string` would get a value. `IL_xsd_some` would then force it to denote, contradicting RDF 1.2 §7.1, and, once `tighten-lexical-checks` (O6) adds `DInterp.strVal_lex`, no `XsdInterp ds` with `string ∈ ds` would exist and every `Over` entailment would hold vacuously. `Xsd.isXmlChar` and `Xsd.isStringLexical` move from `LeanRDF/Entailment/Rule.lean` to `LeanRDF/Core/Literal.lean`, with the same names, so that `LeanRDF/Xsd/Recognized.lean` can use them without importing the rule layer; O6 makes the same move, and whichever change lands second finds it done.

- **Alternative rejected:** `dvalue? l := (l.value?).bind toDValue`. `value?` gives `"1"^^xsd:int` the value `.integer 1`, so it would get `num 1`. `vcanon` would then turn it into `"1"^^xsd:integer` and `vnorm` would equate it with `"1"^^xsd:integer`, although no type in `ds` recognizes `xsd:int`. An interpretation that keeps the two apart would be wrongly excluded.
- **Reason:** RDF 1.2 Semantics §7.1 constrains only literals of recognized datatypes. Motivated by [[constraints#XSD datatypes]]. A scenario of `xsd-values#Recognized datatypes and their values` and one of `rdf-semantics#Value normalization` pin it.

### Value equality as a relation on literals

`XsdInterp ds` has three fields, for literals `l`, `l'` whose datatypes are in `ds`:

```
IL_xsd_none : l.dvalue? = none → I.IL l = none
IL_xsd_some : l.dvalue? = some v → ∃ x, I.IL l = some x
IL_xsd_eq   : l.dvalue? = some v → l'.dvalue? = some v' → (I.IL l = I.IL l' ↔ v = v')
```

The value space of `d` is `{x | ∃ l v, l.datatype ∈ ds ∧ l.dvalue? = some v ∧ v.InSpace d ∧ I.IL l = some x}`, where `DValue.InSpace v d := ∃ lex, (Literal.typed lex d.iri).dvalue? = some v`. `XsdRDFConditions.typed_class` states `ICEXT(I(d))` is that set for each `d ∈ ds`, and `XsdRDFSConditions.datatypes` states `I(d) ∈ ICEXT(I(rdfs:Datatype))`. `XsdCore ds` is the `SimpleInterp` predicate with the value and class conditions; `IsRDF.toCore` and `IsRDFS.toCore` derive it. The rule soundness proofs of `add-datatype-rules` are stated against it.

- **Alternative rejected:** a field `xsdVal : DValue → Dom` with `IL l = l.dvalue?.map xsdVal`, as `strVal` does. `DValue.num` ranges over all rationals, and a model must then give `1/3`, which no decimal literal has, an injective value. That needs an injective encoding of every rational into the model's carrier.
- **Reason:** for these five datatypes every value has a lexical form, so the value space *is* the image of the lexical mapping, and a relation on literals states exactly §7.1 without a value function. Motivated by [[constraints#XSD datatypes]] and [[constraints#Ill-typed literals have no denotation]].

### Canonical literals as values

`Literal.vcanon ds l` is the canonical literal of `l`'s value when `l.datatype ∈ ds` and `l` is well-typed, and `l` otherwise. An integer-valued number becomes `xsd:integer` when `integer ∈ ds`, and `xsd:decimal` otherwise. Models interpret a well-typed literal of `ds` as the element `vcanon ds l` of the carrier. Two theorems carry the construction:

```
theorem Literal.dvalue?_vcanon (h : l.dvalue? = some v) : (l.vcanon ds).dvalue? = some v
theorem Literal.vcanon_eq_iff (hl : l.recognized ds) (hl' : l'.recognized ds)
    (h : l.dvalue? = some v) (h' : l'.dvalue? = some v') :
    l.vcanon ds = l'.vcanon ds ↔ v = v'
```

`vcanon_eq_iff` needs `hl` and `hl'` (`Literal.recognized ds l`: the datatype is in `ds`): without them `vcanon` leaves a literal outside `ds` alone, and `"01"^^xsd:integer` and `"1"^^xsd:integer` with `ds = []` have equal values but are not equal.

They rest on round trips: the existing `parseInteger_canonical`, `parseDecimal_canonical` and `parseBoolean_canonical`, the new `DateTime.parse_canonical` (`DateTime.parse s = some d → DateTime.parse d.canonical = some d`) and a new lemma that every parsed decimal has a finite expansion, so `canonicalDecimal?` is defined on it.

`DateTime.parse_canonical` needs a canonical form that `parse` maps back to the same value. `DateTime` keeps the offset, so the old `canonical`, which shifted the value to UTC, did not round-trip (`"…T10:00:00+02:00"` became `"…T08:00:00Z"`, a different value). `canonical` now writes the fields and the timezone as stored (`Z` for offset zero), the `dateTimeCanonicalMap` of XSD 1.1 §3.3.7.2; the SPARQL cast to `xsd:dateTime` keeps the offset accordingly, and comparison is unchanged.

- **Alternative rejected:** a new carrier constructor `val (v : DValue)`. The small-model family's carrier is `Term`, and the OWL model is built on it; a new carrier would rebuild both.
- **Reason:** canonical literals are terms already, so `Term` and the countermodel carrier `CDom` serve unchanged. Motivated by [[decisions#Exact XSD values with proven canonical forms]] and [[decisions#Small models become free triple-term extensions]].

### Value normalization of graphs

`Graph.vnorm ds` applies `vcanon ds` to every literal, inside triple terms too. `XsdInterp.satisfies_vnorm : I.Satisfies (g.vnorm ds) ↔ I.Satisfies g` follows from `IL_xsd_eq` and `dvalue?_vcanon` by induction on terms. It is defined here, with the semantics it relies on; `add-datatype-rules` uses it to check certificates on normalized graphs.

- **Reason:** the lemma is about `XsdInterp` alone and has no dependency on rules. Motivated by [[constraints#XSD datatypes]].

### rdf:JSON stays unrecognized

`rdf:JSON` (RDF 1.2 Concepts, Appendix A.3) has numbers as `xsd:double` values. Kind purity in countermodels needs a proven round trip from value to lexical form and back, and for doubles LeanRDF has only tested round trips (`canonicalDouble`). Its seven W3C tests stay in the expected-not-run list.

- **Alternative rejected:** model `rdf:JSON` values by their canonical text, with the round trip assumed. It would be an unproven step inside the trusted conditions.
- **Reason:** motivated by [[decisions#Axiom-clean library]]. A later change can add `rdf:JSON` with `xsd:double` once double round trips are proven.

## Constraints

- RDF 1.2 Semantics §7.1, §7.2, §8 and §9 ([[constraints#RDF 1.2 RDF interpretations]], [[constraints#RDF 1.2 RDFS conditions]]) bind `rdf-semantics#XSD interpretations`, `#XSD semantic conditions` and `#Entailment over recognized datatypes` (must).
- XSD 1.1 Part 2 §3.3.1, §3.3.2, §3.3.3, §3.3.7 and §3.4.13 ([[constraints#XSD datatypes]]) bind `xsd-values#Recognized datatypes and their values` and `#Canonical literals of values` (must).
- RDF 1.2 Semantics §7.1 ([[constraints#Ill-typed literals have no denotation]]) binds `rdf-semantics#XSD interpretations` (must).

## Risks / Trade-offs

- **Proof size.** `DateTime.parse_canonical` involves calendar arithmetic and the `24:00:00` rule. → It is integer arithmetic over `daysFromCivil`; if it proves too costly, `dateTime` is left out of `DType` for this change and recorded in the simplification. The other four types do not depend on it.
- **Two parallel semantic layers.** `DInterp` and `XsdInterp` with two families of relations and theorems. → Each `Over` relation is one line from a generic definition over a class, as the regime relations are today. The bridge lemmas `.over` and `.mono` connect them.
- **The small model gains a parameter.** `Tests/Semantics/SmallModel.lean` and the OWL model build on it. → `ds = []` gives today's model definitionally, so the OWL proofs need no change; only `XsdModel.lean` instantiates other `ds`.
- **Nothing uses the new relations yet.** Until `add-datatype-rules` lands, the `Over` relations have bridge lemmas and a model but no checker. → The split keeps each change reviewable; the non-vacuity tests show the definitions are not empty.

## Open Questions

- `rdf:JSON` and `xsd:double`: a follow-up change after double round trips are proven, or a stated assumption?
