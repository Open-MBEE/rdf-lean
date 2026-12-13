---
title: "SPARQL FROM and FROM NAMED, proven"
date: 2026-12-13
summary: LeanRDF's SPARQL evaluator now builds the query dataset that FROM and FROM NAMED ask for, with six theorems tying it to SPARQL 1.1 §13.2. Every W3C query test is now compared with oxilite, with no LeanRDF bugs found.
---
# SPARQL FROM and FROM NAMED, proven

A SPARQL query can name its own dataset:

```sparql
SELECT ?s WHERE { ?s ?p ?o }
FROM <file:data/a.ttl>
FROM NAMED <file:data/b.ttl>
```

LeanRDF's evaluator is proven against the SPARQL algebra, but it used to ignore these clauses and always query the store's dataset. That gap is now closed.

## A pure function with six theorems

`queryDataset` builds the dataset of SPARQL 1.1 §13.2 from graphs that have already been loaded. The default graph is the merge of the `FROM` graphs, and there is one named graph for each `FROM NAMED` IRI. Six theorems state this, membership in each direction among them. Loading is kept out of the proofs: `execute` reads the graphs in IO, then runs the pure, proven `executeRows` on the result.

The proof found one false statement in the design. "Every `FROM NAMED` IRI names a graph of the dataset" fails when the file is empty, because an RDF dataset is a set of quads and a named graph exists only while it holds a triple. The theorem now assumes a non-empty graph, and the design records the reason.

## Where graphs come from

On the command line, a `FROM` IRI is first looked up among the store's named graphs, then read as a `file:` IRI in any syntax LeanRDF parses, RDF/XML included. Anything else stops with exit code 3 and names the IRI. LeanRDF never fetches from the network because a query asked it to.

## Nothing left uncompared

LeanRDF's SPARQL results are compared with oxilite, an independent SPARQL engine, on the W3C query suite. With RDF/XML and dataset clauses both supported, every test is now compared:

| outcome | tests |
|---|---|
| same answer | 246 |
| oxilite difference | 7 |
| oxilite error | 1 |
| LeanRDF bug | 0 |
| not compared | 0 |

Queries with `ORDER BY` are now compared as sequences, not as bags. The new differences are both `FROM NAMED` cases and are filed as leads for oxilite.
