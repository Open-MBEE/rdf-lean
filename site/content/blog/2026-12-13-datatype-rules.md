---
title: Datatype rules, and checking modulo values
date: 2026-12-13
summary: With --datatypes, LeanRDF's checker types literals by value, compares them modulo value, and finds ill-typed literals anywhere in a graph, including inside triple terms. The default regimes and every recorded certificate stay exactly as they were.
---
# Datatype rules, and checking modulo values

The [previous post]({{BASE}}/blog/2026-12-13-xsd-datatypes/) gave LeanRDF's semantics five recognized XSD datatypes. This one gives the *checker* rules that use them.

## Opt in with `--datatypes`

```sh
leanrdf-check --rules rdfs --datatypes xsd:integer,xsd:decimal,xsd:dateTime \
  --data data.nt --query query.nt --cert cert.json
```

The rule list is `rdfsRulesOver ds`, proven sound over `RDFSXsdCore ds`. It adds:

- **GrdfD1 for each recognized datatype**: a well-typed literal `"7"^^xsd:integer` is an `xsd:integer`, in subject and object position and, under RDFS, inside triple terms;
- **`GrdfD1-decimal-of-integer`**: an integer is also a decimal, when both datatypes are recognized;
- the **datatype axioms**: each recognized datatype is an `rdfs:Datatype`.

Without `--datatypes` nothing changes. `rdfRules` and `rdfsRules` are frozen, so every recorded certificate keeps its rule digest and its verdict. An envelope made with `--datatypes` records the regime as `rdfs+xsd:integer,xsd:decimal,xsd:dateTime` (in a fixed order) and binds the digest of exactly that rule list.

## Checking modulo values

`checkQueryOver` value-normalizes both the data and the query before checking. So `"01"^^xsd:integer` in the data answers a query that asks for `"1"^^xsd:integer`. Soundness rests on the theorem from the previous post: a graph and its value-normalized form have the same models.

## Ill-typed literals, anywhere

`"abc"^^xsd:integer` denotes nothing, so a graph that asserts it is a type of something is inconsistent. The new clash rules `d-clash-s`, `d-clash-p` and `d-clash-o` find an ill-typed literal at any depth, including inside a triple term, and `checkClash_sound_over_d` proves that no interpretation over `ds` satisfies such a graph.

## A spec bug, caught before it shipped

The spec first had the guard `valueIn decimal` accept integer literals too, since every integer is a decimal. The soundness proof refused. With `ds = [decimal]`, an integer literal is not recognized at all, so typing it `xsd:decimal` is unsound. The guard now accepts only literals of its own datatype, and integers become decimals through a separate rule that applies only when both datatypes are recognized.

The cost is a small, documented incompleteness: `"1.0"^^xsd:decimal` is not typed `xsd:integer`.

## On the W3C suite

The RDF 1.2 semantics tests `opaque-literal` and `malformed-literal` now run. The only tests still skipped are the seven `json-*` tests, because `rdf:JSON` is not yet a recognized datatype.
