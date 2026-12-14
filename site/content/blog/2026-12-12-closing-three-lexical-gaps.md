---
title: Closing three gaps at the lexical level
date: 2026-12-12
summary: An ill-typed string now denotes nothing in every LeanRDF interpretation, IRIs are checked against RFC 3987 and language tags against BCP 47. One theorem got stronger and three simplifications are gone.
---
# Closing three gaps at the lexical level

LeanRDF keeps a list of *simplifications*: every place where the library knowingly does less than the W3C specifications say. Each one has a reason, and each one is a debt. This change pays off three of them. They are all at the lexical level, the level of strings, IRIs and language tags.

## 1. An ill-typed string denotes nothing

RDF 1.2 Semantics §7.1 says that a literal like `"\u0000"^^xsd:string`, whose lexical form is outside the lexical space of `xsd:string`, denotes nothing. LeanRDF's D-interpretations did not say so. As a result, the theorem behind the RDFS clash checker carried an extra assumption:

```lean
-- before
checkClash … = .ok () → ¬ ∃ I : DInterp, I.IsWellTyped ∧ I.IsRDFS ∧ I.Satisfies g
```

`DInterp` now has two fields that transcribe §7.1 in both directions: an ill-typed string has no value, and a well-typed one always has one.

```lean
strVal_lex      : ∀ s, Xsd.isStringLexical s = false → strVal s = none
strVal_lex_some : ∀ s, Xsd.isStringLexical s = true → (strVal s).isSome
```

The assumption is gone and the theorem is strictly stronger:

```lean
-- after
theorem checkClash_sound_rdfs (h : checkClash RDFS.rdfsRules rdfsClashRules g c = .ok ()) :
    ¬ ∃ I : DInterp, I.IsRDFS ∧ I.Satisfies g
```

The price was paid in the models. Every place that builds a `DInterp` (the countermodel presentations, the small test models, the OWL test model) now leaves ill-typed strings undefined and had to be re-proven.

## 2. IRIs against RFC 3987

The parsers used to accept any IRI that matched the N-Triples `IRIREF` production and had a scheme. Now N-Triples, N-Quads, Turtle and TriG check the `IRI` production of RFC 3987 §2.2 after resolving relative IRIs, and the serializers refuse the same IRIs. The check lives in `LeanRDF/Core/Rfc3987.lean`. It is tested against the vectors of RFC 3986 and RFC 3987 and the W3C syntax suites, not proven.

## 3. Language tags against BCP 47

The old check looked only at subtag lengths, so it accepted `en-a-b`, a singleton with no extension subtag. The new module `LeanRDF/Core/Bcp47.lean` transcribes the `Language-Tag` grammar of BCP 47 §2.1 as an inductive predicate and proves the decider correct:

```lean
theorem Bcp47.isWellFormed_iff : Bcp47.isWellFormed s = true ↔ Bcp47.WellFormed s
```

Here the grammar *is* a proof object: a reviewer reads the inductive definition against the RFC, and Lean does the rest.

## What stays open

`IRI` and the language-tagged literal constructors are still plain strings in the core. A term built through the API, not through a parser, is not validated. That remaining gap is a new, narrower simplification, with the reason written next to it.
