---
title: Five XSD datatypes in the semantics
date: 2026-12-13
summary: LeanRDF's interpretations now recognize xsd:integer, decimal, boolean, dateTime and string by value, so "1"^^xsd:integer and "01"^^xsd:integer denote the same thing. Entailment can be stated over any chosen set of datatypes.
---
# Five XSD datatypes in the semantics

RDF has a notion of *D-entailment*: entailment relative to a set D of datatypes whose values the interpretation understands. Until now LeanRDF recognized three: `xsd:string`, `rdf:langString` and `rdf:dirLangString`. To LeanRDF, `"1"^^xsd:integer` and `"01"^^xsd:integer` were two unrelated literals.

This change is the first of four on datatypes. It changes the semantics only. Rules and countermodels come in the next three.

## Interpretations over a set of datatypes

`XsdInterp ds` extends `DInterp` for a list `ds` of recognized datatypes, drawn from `xsd:integer`, `xsd:decimal`, `xsd:boolean`, `xsd:dateTime` and `xsd:string`. For each recognized datatype it states the conditions of RDF 1.2 Semantics §7.1:

- a literal in the lexical space denotes its value;
- an ill-typed one denotes nothing;
- two literals denote the same thing exactly when their values are equal.

Entailment comes in three flavours, simple, RDF and RDFS, each `Over ds`. Each has the lemmas you would expect:

- `.mono`: recognizing more datatypes never loses an entailment;
- `.toRDFS`: with no extra datatypes it is ordinary RDFS entailment.

## Values, not strings

`vcanon` maps a recognized literal to its canonical form: `"01"` becomes `"1"` and `"1.50"` becomes `"1.5"`. Two theorems tie this to the semantics:

```lean
theorem Literal.vcanon_eq_iff (hl : l.recognized ds = true) (hl' : l'.recognized ds = true)
    (h : l.dvalue? = some v) (h' : l'.dvalue? = some v') :
    l.vcanon ds = l'.vcanon ds ↔ v = v'
theorem satisfies_vnorm (g : Graph) : I.Satisfies (g.vnorm ds) ↔ I.Satisfies g
```

So a graph and its value-normalized form have the same models, and comparing canonical forms is a sound way to compare values. A kernel-checked model over all five datatypes shows the new conditions are not contradictory. Its proof uses no `native_decide`.

## A bug the proof found

The plan was to prove that parsing a canonical form gives back the same value. For `xsd:dateTime` that was false. LeanRDF's canonical form shifted every timestamp to UTC, so `10:00+02:00` became `08:00Z`. XSD 1.1 defines the canonical form to *keep* the timezone. The canonical form now follows `dateTimeCanonicalMap`.

You can see the change in SPARQL: casting to `xsd:dateTime` keeps the offset. Comparisons of dateTimes are unchanged.
