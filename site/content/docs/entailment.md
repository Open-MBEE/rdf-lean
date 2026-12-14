---
title: Semantics and entailment
order: 5
summary: Interpretations and the four entailment relations, rules as data, the Derives relation and the soundness theorems you call.
---
# Semantics and entailment

This page is the API side of book chapters [4](/book/meaning/) to [7](/book/countermodels/). The semantics is in `LeanRDF.Semantics`, and the rules and their proofs are in `LeanRDF.Entailment`.

## Interpretations

| Definition | Meaning (RDF 1.1 Semantics) |
|---|---|
| `SimpleInterp` | a simple interpretation: `IR`, `IP`, `IEXT`, `IS`, `IL` (§4) |
| `I.denote A t` | the value of a term, with `A` assigning blank nodes (§5.2) |
| `I.Holds A t`, `I.Satisfies g` | a triple is true; some assignment makes every triple of `g` true (§5.1, §5.2) |
| `I.InClass x c`, `I.SubClass`, `I.SubProp` | `x ∈ ICEXT(c)` and the extensions of `rdfs:subClassOf` and `rdfs:subPropertyOf` |
| `DInterp`, `RDFConditions`, `RDFSConditions` | D-interpretations and the condition tables of §7, §8 and §9, one field per row |
| `DInterp.IsRDF`, `IsRDFS` | RDF and RDFS interpretations recognizing `xsd:string` and `rdf:langString` |
| `RDFSCore I` | the conditions the rule proofs use; `IsRDFS.toCore` derives them |

## Entailment

```lean
Graph.SimpleEntails g h   -- every simple interpretation satisfying g satisfies h
Graph.DEntails g h        -- D-interpretations, D = {xsd:string, rdf:langString}
Graph.RDFEntails g h      -- RDF interpretations
Graph.RDFSEntails g h     -- RDFS interpretations
```

Blank nodes of `h` are existential: `g.RDFSEntails h` holds when every RDFS interpretation that satisfies `g` makes `h` true under *some* assignment of its blank nodes. That is why a query graph with blank nodes asks for an instance.

## Rules as data

```lean
inductive Pat | var (n : String) | const (t : Term)
structure TPat where s : Pat; p : Pat; o : Pat
structure Rule where
  name : String
  body : List TPat
  head : TPat
  guards : List Guard := []
```

A `Subst` is `String → Term`. `TPat.apply σ` instantiates a pattern. Guards are decidable side conditions with a semantic meaning (`Guard.Holds`) and a checker (`Guard.check`) proven to agree: `containerMembership v` (the variable is `rdf:_n`), `stringLiteral v` and `langLiteral v`. `Rule.RangeRestricted` (every head variable occurs in the body) and `Rule.UniqueNames` (a rule list has distinct names) are decidable and checked for the shipped lists.

The rule lists are in `LeanRDF.RDFS`:

| List | Rules |
|---|---|
| `rdfsBasicRules` | rdfs2, rdfs3, rdfs5, rdfs7, rdfs9, rdfs11 |
| `rdfsExtraRules` | rdfD2, rdfs4a, rdfs4b, rdfs6, rdfs8, rdfs10, rdfs12, rdfs13, GrdfD1 for strings and language-tagged literals, the container membership rules |
| `axiomRules` | the RDF and RDFS axiomatic triples, as rules with empty bodies |
| `rdfsRules` | all 80 |

## Derivations and soundness

```lean
inductive Derives (rules : List Rule) (g : Graph) : Triple → Prop
  | fact : t ∈ g → Derives rules g t
  | apply (r : Rule) (σ : Subst) : r ∈ rules → (∀ gd ∈ r.guards, gd.Holds σ) →
      (∀ b ∈ r.body, Derives rules g (b.apply σ)) → Derives rules g (r.head.apply σ)
```

The theorems you call:

| Theorem | Statement |
|---|---|
| `Derives.sound` | `Derives rdfsRules g t → g.RDFSEntails (Graph.singleton t)` |
| `Derives.sound_graph μ` | if every triple of `q`, with its blank nodes replaced by `μ`, is derivable, then `g.RDFSEntails q` |
| `rdfsRules_sound` | `∀ r ∈ rdfsRules, r.Sound` |
| `Rule.SoundIn C r` | `r` is sound in every interpretation satisfying `C`; `Rule.Sound` is `SoundIn RDFSCore` |
| `Derives.holdsIn` | a derivation by rules sound in `C` is true in every interpretation of `C` that makes the graph true |
| `Derives.satisfies_graph` | the same for a query graph, for any class `C` |

`holdsIn` and `satisfies_graph` are the generic forms. The OWL package and your own rule lists use them, as [Adding a rule of your own](/book/custom-rule/) shows step by step.

## Non-entailment

A soundness theorem cannot show that something is *not* entailed. `Tests.Semantics.SmallModel` builds a family of finite RDFS interpretations from a few parameters, with their conditions proven by `decide`. To prove `¬ g.RDFSEntails h`, pick parameters under which `g` holds and `h` fails. `Tests/Semantics/Vacuity.lean` does this for `subClassOf` symmetry, and `owl/OwlTests/Model.lean` extends the family to OWL.

## Recognized datatypes

The base relations (`SimpleEntails`, `RDFEntails`, `RDFSEntails`) recognize three datatypes: `xsd:string`, `rdf:langString` and `rdf:dirLangString`. RDF 1.2 Semantics makes the set D of recognized datatypes a parameter, and `LeanRDF.Semantics.Xsd` adds it: `XsdInterp ds` is a D-interpretation that also recognizes the XSD datatypes in `ds : List Xsd.DType`, a subset of `xsd:string`, `xsd:integer`, `xsd:decimal`, `xsd:boolean` and `xsd:dateTime`.

For a literal whose datatype is in `ds`, `Literal.dvalue?` computes its value with the same lexical mappings as `Literal.value?`. An ill-typed one denotes nothing, and two well-typed ones denote the same element exactly when their values are equal, so `"01"^^xsd:integer` and `"1.0"^^xsd:decimal` denote the same number. `xsd:int` and the other derived types, `xsd:double`, `xsd:float` and `rdf:JSON` stay unrecognized.

| Definition or theorem | Statement |
|---|---|
| `g.RDFSEntailsOver ds h` | every RDFS `XsdInterp ds` that satisfies `g` satisfies `h` (also `DEntailsOver`, `RDFEntailsOver`) |
| `RDFSEntails.over` | a base entailment holds over every `ds` |
| `RDFSEntailsOver.mono` | an entailment over `ds` holds over every larger `ds'` |
| `Literal.vcanon ds`, `Graph.vnorm ds` | the canonical literal of a value, applied to every literal of a graph, inside triple terms too |
| `XsdInterp.satisfies_vnorm` | `I.Satisfies (g.vnorm ds) ↔ I.Satisfies g` |

The base relations do not change: a theorem about `RDFSEntails` is still about D₀. `Tests/Semantics/XsdModel.lean` builds an RDFS `XsdInterp` over all five datatypes and proves that `"1"^^xsd:integer` does not entail `"2"^^xsd:integer`.

### Rules over recognized datatypes

Two guards test values. `valueIn ?l d` holds for a well-typed literal of `d`: its datatype is `d` and its lexical form has a value. `containsIllTyped ds ?v` holds when a literal of a datatype in `ds` with no value occurs in the term, at any depth inside triple terms. Each `Over` relation has its own rule list:

| Rule list | Contents | Sound in |
|---|---|---|
| `rdfRulesOver ds` | `rdfRules`, then `GrdfD1-value-<d>` for each `d ∈ ds` in object and subject position, and `GrdfD1-decimal-of-integer` when `xsd:integer` and `xsd:decimal` are both in `ds` | `RDFXsdCore ds` (`rdfRulesOver_sound`) |
| `rdfsRulesOver ds` | `rdfsRules`, GrdfD1 for `xsd:string`, `rdf:langString` and `rdf:dirLangString` in subject position and inside propositions, the rules of `rdfRulesOver ds` beyond `rdfRules` and their forms inside propositions, and `d rdf:type rdfs:Datatype` for each `d ∈ ds` | `RDFSXsdCore ds` (`rdfsRulesOver_sound`) |

Under RDFS every denoting triple term is typed `rdfs:Proposition` by the Grdfs14 rules, so the inside-proposition forms type a literal at any depth: `ex:r rdf:reifies <<( ex:a ex:p "x"@en )>>` gives `"x"@en rdf:type rdf:langString` under `rdfsRulesOver []`, by `Grdfs14-o` and `GrdfD1-langString-in-o`. The rule lists depend only on the set `ds`. A decimal literal with an integer value, such as `"1.0"^^xsd:decimal`, is not typed `xsd:integer`.

`rdfsRules` and `rdfRules` do not change, and neither do their rules digests, so every recorded certificate keeps its verdict. The default `rdf` and `rdfs` regimes still type a literal only where it is asserted (see the simplification *Datatype rules see asserted positions only*).

A certificate over `ds` is checked modulo values: `checkQueryOver ds rules g q c` is `checkQuery rules (g.vnorm ds) (q.vnorm ds) c`, so its fact nodes may show `"42"^^xsd:integer` where the data says `"042"^^xsd:integer`. `checkQueryOver_sound`, `checkQueryOver_sound_rdf` and `checkQueryOver_sound_d` give `RDFSEntailsOver`, `RDFEntailsOver` and `DEntailsOver` of `g` and `q` themselves.

An ill-typed literal of a datatype in `ds` denotes nothing, and neither does a triple term that contains one. The clash rules `d-clash-s`, `d-clash-p` and `d-clash-o` (`dClashRulesOver ds`) find a triple with such a term in subject, predicate or object position. `checkClash_sound_over_d`, `checkClash_sound_over_rdf` and `checkClash_sound_over_rdfs` (the last with `rdfsClashRules ++ dClashRulesOver ds`) prove that no interpretation of the regime recognizing `ds` satisfies the graph. With them the W3C tests `opaque-literal` (D-entailment over `{xsd:integer}`) and `malformed-literal` (inconsistent under RDF over `{xsd:integer}`) run.

### Comparison guards

`valueCompare op a b` compares values in a rule. `op` is one of `lt`, `le`, `eq`, `ne`, `ge` and `gt`, and each argument is a variable or a literal. The guard holds when both sides are literals of recognized datatypes with a value, and the values stand in `op`:

- numbers (`xsd:integer` and `xsd:decimal` alike) compare as exact rationals, so `"18.0"^^xsd:decimal` is `ge` `"18"^^xsd:integer`;
- booleans with `false < true`, strings by code point;
- `dateTime` values on the UTC timeline, when the order does not depend on a missing timezone (XSD 1.1 §3.3.7.3). `"2026-01-01T10:00:00"` and `"2026-01-01T10:00:00Z"` are incomparable, and so are two values at the same instant with different timezones, which are different values;
- `eq` and `ne` are equality of values, not of literals; values of different kinds are `ne` and otherwise incomparable.

A side without a value (an IRI, an ill-typed literal, a literal of an unrecognized datatype such as `xsd:double`) makes the guard false, for `ne` too. `DValue.Lt` is the order, `DValue.compare?` decides it, and `DValue.compare?_spec` and `DateTime.compare?_spec` prove that they agree; `Guard.check_sound` covers the guard.

Comparison guards are for domain rules and policies: no rule of `rdfRulesOver` or `rdfsRulesOver` uses them. A domain rule is used next to the RDFS rules over `ds`:

```lean
def adult : Rule :=
  { name := "ex-adult", body := [⟨.var "p", .const age, .var "a"⟩],
    head := ⟨.var "p", .const rdfType, .const Adult⟩,
    guards := [.valueCompare .ge (.var "a") (.lit (.typed "18" Xsd.DType.integer.iri))] }
```

`checkQueryOver [.integer] (rdfsRulesOver [.integer] ++ [adult])` accepts `ex:bob rdf:type ex:Adult` from `ex:bob ex:age "042"^^xsd:integer`, and `checkQueryOver_sound_with` turns the verdict into a theorem about every RDFS interpretation recognizing `[integer]` in which the domain rule holds. `Guard.valueCompare_denote` states what the guard means there: both literals denote, and they denote the same element exactly when their values are equal. The guard renders as `valueCompare(ge, ?a, "18"^^<http://www.w3.org/2001/XMLSchema#integer>)`, so rules with comparisons have their own digest. In the Elpi bridge the guard is a lookup `rdf.cmp-<op>`, answered from the values of the literals, which are computed only when a rule compares values; the checker re-decides every guard. The CertifyingDatalog export drops it with the other guards.
