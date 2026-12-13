---
title: Telling triple terms apart in countermodels
date: 2026-12-12
summary: Countermodels gave every RDF 1.2 triple term one sort, so they could not refute queries about a different triple term. Sorts keyed by component sorts fix three W3C negative tests without changing any soundness theorem.
---
# Telling triple terms apart in countermodels

RDF 1.2 adds *triple terms*: a triple, written `<<( :a :b :c )>>`, used as the object of another triple. In the semantics a triple term denotes a proposition, and different triples denote different propositions.

LeanRDF's countermodels are finite *presentations*. Each element of the model has a sort, and truth depends only on sorts, which keeps checking a countermodel a finite computation. Until now, every triple term had the same sort. Two different propositions were therefore indistinguishable to every class and property of the model.

## The symptom

Take the W3C test `triple-terms-no-spurious`:

```turtle
:a1 :p1 <<( :a :b :c )>> .        # data
:a1 :p1 <<( :a :b :d )>> .        # query: not entailed
```

Any countermodel needs `:p1` to hold for one proposition and not for the other. With one shared sort that is impossible, so the countermodel finder came back *unknown*. Three of the four negative tests in the W3C RDF 1.2 semantics suite failed this way.

## The fix: sort a triple term by its components

The function that builds triple terms, `IT`, was already a free constructor and hence injective. Only the *sort* was coarse. A presentation now has a table from triples of component sorts to triple sorts:

```lean
tripleSorts : List ((Nat × Nat × Nat) × Nat)
```

The sort of a triple term is looked up by the sorts of its subject, predicate and object, with the old `tripleSort` as the default for keys not in the table. Truth still depends only on sorts, so the checker remains finite. `Canonical.build` gives every distinct key in the closure its own triple sort.

## What did not change

No soundness theorem changed its statement. `checkCountermodel_sound_simple`, `_rdf` and `_rdfs` are re-proven over the new sort function. The JSON format gains an optional `tripleSorts` member, so every countermodel already on disk reads with an empty table and gets the same verdict.

All four negative tests of the W3C RDF 1.2 semantics suite are now refuted, each with a countermodel the checker accepts.
