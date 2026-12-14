---
title: Same data, same hash: proving RDFC-1.0 canonicity
date: 2026-12-13
summary: LeanRDF now proves that isomorphic datasets get the same RDFC-1.0 canonical form and digest, for every dataset whose blank nodes have distinct first-degree hashes. That covers 33 of the 64 W3C evaluation tests, and the output did not change by a byte.
---
# Same data, same hash

RDF Dataset Canonicalization (RDFC-1.0) gives a dataset a canonical form: blank nodes get labels `c14n0`, `c14n1`, … in an order that depends only on the data, not on how it was written. Hash the canonical N-Quads and you get a digest that two parties can compare. LeanRDF uses this digest to bind certificates to the data they speak about.

The whole point is *canonicity*: if two datasets are the same up to renaming of blank nodes, their canonical forms must be equal. LeanRDF tested this on the W3C suite and on relabeled, reordered copies, but did not prove it. Now it proves it for a large and easily checked class of datasets.

## The theorem

```lean
theorem Dataset.digest_iso (hi : Dataset.Iso d e)
    (hd : Canon.FirstDegreeDistinct Canon.sha256 d) : d.digest = e.digest
```

`FirstDegreeDistinct` says every blank node has its own *first-degree hash*, the hash of the quads it occurs in, with itself written `_:a` and every other blank node `_:z`. In that case RDFC-1.0 never reaches its expensive step, Hash N-Degree Quads, because every node is labelled by sorting first-degree hashes.

Three facts make the proof go through:

1. **First-degree hashes are invariant under renaming.** Renaming blank nodes leaves the signature, and hence the hash, of each node unchanged. So the fragment is itself invariant: `firstDegreeDistinct_iso` is an iff.
2. **On the fragment the algorithm never fails**, for any work limit, because the n-degree step is never entered.
3. **The canonical form depends only on the hashes.** Labels are issued in hash order, and the quads are sorted after relabelling.

Fact 3 holds for *any* hash function. The proof never uses a property of SHA-256 beyond determinism. A collision cannot break canonicity. It can only push a dataset out of the fragment.

## Restating, not rewriting

To reason about steps 2 to 4 of the algorithm, they were restated as pure functions with specification lemmas. The risk with such a refactoring is a canonicalizer that is now provably canonical but no longer computes RDFC-1.0. Three things guard against that:

- the W3C rdf-canon suite still passes with the same results;
- two digests recorded from the old code are pinned in the tests;
- the certificate corpus, whose envelopes contain digests, still checks.

## What is not proven

33 of the 64 W3C evaluation tests are in the fragment. The rest have blank nodes that look alike from one step away, such as cycles and symmetric shapes. For those, canonicity is still tested, not proven. SHA-256 itself is tested against the NIST vectors, not proven.
