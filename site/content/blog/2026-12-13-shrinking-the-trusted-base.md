---
title: Checking certificates in the kernel
date: 2026-12-13
summary: LeanRDF's concrete theorems used native_decide, which trusts the compiler. Small certificates are now checked by the Lean kernel itself, and an independent Datalog checker cross-examines the certificate corpus in CI.
---
# Checking certificates in the kernel

LeanRDF's checker is verified: a theorem says that if the checker accepts a certificate, the entailment holds. But a concrete fact like "this graph entails that query" still needs someone to *run* the checker. Until now that someone was `native_decide`. It compiles the checker to machine code and trusts the answer, and with it the compiler and the runtime.

## A checker the kernel can run

`checkK` is a second checker written for the kernel. It avoids the operations the kernel cannot reduce, such as string slicing, hashing and the lexical tests of `xsd:string`. A refinement theorem ties it to the compiled checker:

```lean
theorem checkK_ok (h : checkK rules gl c t = true) : check rules (Graph.ofList gl) c = .ok t
```

So soundness carries over for free. On certificates within the bounds (64 data triples, 8 query triples, 32 derivation nodes), `decide +kernel` proves the entailment with nothing trusted beyond Lean's kernel. An RDFS chain of 129 derivation nodes takes about 4 seconds.

The library's concrete theorems, such as the RDFS examples, the OWL family example and the clash theorems, now go through the kernel. Their names and statements did not change. Twenty-one uses of `native_decide` remain, all in tests, each with a written reason that CI checks. `leanrdf-check --emit-lean` turns any small certificate into a Lean file that replays it in the kernel.

## A second, independent opinion

LeanRDF certificates are derivations, and so are Datalog proofs. The rules and certificates are exported to the input format of CertifyingDatalog, an independent checker with its own verified core, and a CI job runs it on the whole certificate corpus.

The cross-check found a real problem on its first day. CertifyingDatalog accepts any node with no premises as a fact. A tampered certificate that invented a fact was therefore *accepted*. The export now anchors every graph triple to a `graph()` root, and the tampered certificate is rejected. A test keeps it that way.

## What you trust now

For a small certificate, you trust Lean's kernel and the statement of the semantics. For a large one, you trust the compiled checker, and an independent implementation agrees with it on every certificate in the corpus.
