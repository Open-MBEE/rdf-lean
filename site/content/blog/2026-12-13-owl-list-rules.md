---
title: OWL rules over lists, one template at a time
date: 2026-12-13
summary: OWL 2 RL rules such as owl:unionOf, owl:hasKey and owl:AllDifferent read rdf:List premises of any length. LeanRDF now expands them per list length found in the data, from 14 templates whose every instance is proven sound.
---
# OWL rules over lists, one template at a time

Most OWL 2 RL rules have a fixed shape: two or three triples in, one triple out. A handful do not. `cls-uni` reads `owl:unionOf` lists, `prp-key` reads `owl:hasKey` lists, `eq-diff2` reads `owl:AllDifferent` members, and property chains have any length. Their premise is an `rdf:List` of *n* elements, so each is really a family of rules, one per *n*.

LeanRDF's rule language has no lists, and its soundness theorems are about fixed rule lists. Until now these rules were simply missing.

## Templates and expansion

A *template* describes the family: the head, the fixed premises, and the list pattern. Expansion reads the data, finds which list lengths actually occur, and instantiates the template once for each. A three-element union in the data yields one instance of `cls-uni` per member, such as `cls-uni-3-2`. The checker then works with an ordinary, fixed rule list.

There are 14 templates. Each has one soundness lemma that covers *every* instance:

```lean
theorem clsUniT_sound (hs : s ∈ clsUniT.selections n) :
    (clsUniT.instance n s).SoundIn OWLCore

theorem expandTemplates_sound
    (h : ∀ t ∈ ts, ∀ n s, s ∈ t.selections n → (t.instance n s).SoundIn OWLCore) (lens : List Nat) :
    ∀ r ∈ expandTemplates ts lens, r.SoundIn OWLCore
```

The first is the lemma for `owl:unionOf`, for every length `n`. The second turns the per-template lemmas into soundness of the whole expanded list, whatever lengths the data contains.

Expansion is capped at 64 list elements and 16 list pairs. Lists longer than that are reported as skipped, in text and JSON, never silently dropped. The longest list in any graph in the repository has 6 members.

## The interpretation grows, the full conditions cover it

The rules needed seven new conditions on OWL interpretations: `unionOf`, `oneOf`, `hasKey`, `allDisjointClasses`, `allDisjointProperties`, `allDifferent` and `allDifferentDistinct`. That would have been a soundness risk if they were invented. But the [full OWL 2 RDF-Based conditions]({{BASE}}/blog/2026-12-13-full-owl-conditions/) were already transcribed, and `OWLCondsFull.toOWLConds` now proves the seven new fields from them too. Each follows directly from its row of the specification. `hasKey` concludes `x = y`, as the specification does, rather than an `owl:sameAs` triple.

## The digest does not depend on the data

A certificate envelope binds the digest of the rules it was checked under. Expanded rules depend on the data, so hashing them would give every graph its own digest. The digest is computed from the static rules, the templates and the caps instead. Simple, RDF and RDFS digests are unchanged, and the OWL and EL envelopes recorded in the repository were re-bound once.

## What you can see

`leanrdf-classify` on the example EL ontology, which now has a four-way intersection, finds 33 subsumptions instead of 20. A new example shows a list clash: `owl:AllDifferent` over two names that are also `owl:sameAs`. The demo finds it and the checker proves the data inconsistent.
