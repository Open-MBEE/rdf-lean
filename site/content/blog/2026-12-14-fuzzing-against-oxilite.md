---
title: "Fuzzing the unproven parts: seven bugs in a day"
date: 2026-12-14
summary: LeanRDF's parsers and certificate reader are tested, not proven. A seeded fuzzer now compares them with oxilite and mutates certificates to attack the checker. On its first runs it found seven LeanRDF bugs, all fixed with regression tests.
---
# Fuzzing the unproven parts

A verified checker is only as good as what feeds it. LeanRDF proves its checker, evaluator and canonicalizer correct, but the *parsers* that turn N-Triples, Turtle, RDF/XML and SPARQL text into Lean terms are not proven, and neither is the code that reads a certificate from JSON. They are tested on the W3C suites, which are good but fixed. A bug outside the suites stays hidden.

## Two kinds of fuzzing

`leanrdf-fuzz` is a new package with two jobs:

- **Differential fuzzing.** Seeded generators produce documents in every syntax LeanRDF reads, including RDF/XML, plus SPARQL queries with `FROM`. Each is parsed by LeanRDF and by oxilite, an independent implementation, and the results are compared. A disagreement is minimized to a small case, and then it is either a LeanRDF bug or a known oxilite difference listed in `known-differences.tsv`.
- **Certificate mutation.** Certificates are generated, then mutated, either structurally or byte by byte. `leanrdf-check` must reject every mutant that no longer proves the query, and must never crash on one.

There is also a self-consistency check: parsing what LeanRDF itself wrote must give back the same data. Panics count as failures, because the fuzzer re-runs itself with `LEAN_ABORT_ON_PANIC=1`.

## What it found

Seven LeanRDF bugs, found on the first runs and all fixed:

1. **RDF/XML** built IRIs from a namespace name and a local name without checking them against RFC 3987, so `xmlns:rdf="p: "` produced an IRI that the N-Quads writer then refused.
2. **SPARQL `LIMIT x`**, with a non-integer, panicked and was read as `LIMIT 0`.
3. **`leanrdf-check` accepted a certificate whose goal is not a node**, with exit 0. The verdict itself was right: the verified checker proves the query from the derivation and never reads the goal list. But the report repeats the goals as node ids, so it pointed at a node that does not exist. Such a certificate is now rejected, with exit 2 and `goal N is not a node`.
4. **Relative references like `<1:x>`**, which have a colon in the first segment, were resolved against the base instead of rejected.
5. **IRIs in SPARQL queries** were not checked against RFC 3987 at all.
6. **The XML reader** skipped the XML declaration up to `?>` without parsing it.
7. **SPARQL** accepted two triple patterns with no `.` between them.

Number 3 is the instructive one. The proof was fine. The bug sat in the unproven code around it, the code that reads the certificate and writes the report. Fuzzing is aimed at exactly that layer.

## And what it found in oxilite

Twenty-four classes of difference turned out to be oxilite's: XML that is not well formed but accepted, XML literals not in exclusive canonical form, `GRAPH ?g { OPTIONAL … }` leaving `?g` unbound, and others. They are recorded with a reason each, as leads for oxilite.

## Running it

`lake test` in `fuzz/` replays recorded oxilite outcomes in about ten seconds, so it needs no oxilite. A weekly workflow runs the live comparison with fresh seeds, and every new difference it reports must be fixed or classified.
