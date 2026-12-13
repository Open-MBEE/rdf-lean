---
title: The full OWL 2 conditions, and the bug they found
date: 2026-12-13
summary: LeanRDF's OWL rules were proven sound against a hand-picked subset of the OWL 2 RDF-Based Semantics. Transcribing the full semantics table by table and proving that it implies the subset turned up one condition that was wrong.
---
# The full OWL 2 conditions, and the bug they found

LeanRDF proves every OWL 2 RL rule sound. Sound with respect to *what*, though? Until now the answer was `OWLConds`, a structure holding just the conditions the rules need, each one stated in the shape a rule wants. A docstring claimed that every field follows from the OWL 2 RDF-Based Semantics. Nothing checked that claim.

## Transcribing the specification

`OWLCondsFull` transcribes OWL 2 RDF-Based Semantics §5, one Lean structure per subsection and one field per table row:

| subsection | structure |
|---|---|
| §5.1 the universe | `Full.Universe` |
| §5.2–§5.3 classes and properties of the vocabulary | `VocabClasses`, `VocabProps` |
| §5.4–§5.5 Boolean connectives, enumerations | `Boolean`, `Enumeration` |
| §5.6 restrictions | `Restrictions` (15 rows) |
| §5.8–§5.15 RDFS vocabulary, equivalence, n-ary axioms, chains, inverses, characteristics, keys, negative assertions | one structure each |

An "iff" row is a Lean `↔`, a sequence is a `ListOf` over `rdf:first` and `rdf:rest`, and a set `{x | …}` ranges over the individuals `IR`. Counting, as in "at most *n* values", is stated with lists of distinct values (`AtMost`, `AtLeast`), so it needs no Mathlib and works for infinite extensions too.

## One theorem joins the two

```lean
theorem OWLCondsFull.toOWLConds (hR : I.IsRDFS) (h : OWLCondsFull …) : OWLConds …
```

With it, every existing soundness theorem now holds for *full* OWL 2 RDF-Based entailment, and the certificate checker's OWL verdicts lift with `checkRegime_owl_full`.

## The bug

One field did not follow. `OWLConds.avf`, the condition behind `owl:allValuesFrom`, said:

> x is in the restriction ⟺ every value of p at x is in c

for *every* element x. The specification says this only for x in `IR`. The difference matters: an element outside `IR` with no `p`-values satisfies the right side vacuously, so the old field forced it into the restriction, and hence into `IR`. That is a condition the specification does not impose.

No verdict was ever wrong, because the three rules that use `avf` always have a class member at hand, and class members are in `IR`. But the theorems were proven against a stronger semantics than OWL's. The field now ranges over `IR`, and the three rules are re-proven.

## Not vacuous

A structure with 150 conditions could easily be unsatisfiable, which would make every theorem about it trivially true. A test builds a model of the full conditions, including the cardinality literals, which need a copy of the natural numbers in the domain. In that model `ex:a rdf:type ex:C` holds and `ex:a owl:sameAs ex:b` does not, which shows a non-entailment.

## What is left out

§5.7, datatype restrictions with facets, is not transcribed. The datatype rows are read over the datatypes LeanRDF recognizes, and `owl:onProperties` is read for a single property. All three are recorded as simplifications. Positive results are unaffected, and any future OWL countermodel will be checked against the full conditions, never the subset.
