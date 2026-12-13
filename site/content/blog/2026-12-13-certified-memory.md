---
title: "Certified as of time t: proofs that cite an agent's memory"
date: 2026-12-13
summary: A LeanRDF certificate can now cite the statement records its facts come from and be checked in a view of an agent's memory: now, as of a transaction, or at a valid time. When a record is retracted, LeanRDF computes exactly which conclusions lost their support.
---
# Certified as of time t

An agent's memory changes. Facts are corrected and retracted, and the agent should know which of its earlier conclusions still stand. LeanRDF already worked with a statement store that never deletes: every record has the transaction that added it and, if it happened, the transaction that retracted it. What was missing was the link between a *proof* and the *records it relied on*.

## Certificates that cite their sources

A memory certificate is an ordinary LeanRDF derivation certificate plus *citations*: for each fact the derivation uses, the id of the statement record it comes from. `leanrdf-check` checks it in a *view* of the store:

```sh
leanrdf-check --statements store.jsonl --view asof:5 \
  --query query-ada-person.nt --cert ada-person.json
# Verdict: PROVEN. … by checkMem_sound, the export of the view asof:5 RDFSEntails the query.
```

A view is `now`, `asof:T` (the store as of transaction T), or `history`, optionally with a valid-time point. Two theorems cover an accepted check:

```lean
theorem checkMem_sound (h : checkMem RDFS.rdfsRules sg v q mc = .ok ()) :
    (sg.toRDF v).RDFSEntails q
```

So the view's RDF 1.2 export entails the query, and by `checkMem_cites` every cited record is live in that view.

## Exact retraction impact

The example in `examples/certified-memory/` has a distance first recorded as 665 km and corrected to 655 km in transaction 6. Three certificates were issued as of transaction 5:

```text
$ leanrdf-check impact --statements store.jsonl --from asof:5 --to now \
    ada-person.json dist-665.json claim-665.json
holds    ada-person.json
impacted dist-665.json (eid 4 live in asof:5, not in now)
holds    claim-665.json
```

"Exact" is a theorem in both directions. For a *strict* certificate, one that cites a record for every fact it uses:

```lean
theorem unimpacted_checks (hs : isStrict sg v₁ mc = true)
    (h₁ : checkMem rules sg v₁ q mc = .ok ()) (hn : mc ∉ impact sg v₁ v₂ [mc]) :
    checkMem rules sg v₂ q mc = .ok ()
theorem impacted_rejected (hi : mc ∈ impact sg v₁ v₂ [mc]) :
    checkMem rules sg v₂ q mc ≠ .ok ()
```

Not impacted means it still checks in the new view, and impacted means it does not. An exhaustive test checks these properties over 12.3 million small stores, views and certificates.

`claim-665.json` is the interesting one. It proves that 665 km was *claimed*, from the record's reification and its `tm:txAdded` triple. Those triples are in every view, retracted or not. A correction does not erase the fact that something was once said.

## One thing to know

A certificate's envelope binds it to the digest of one view's export. When `impact` says a certificate holds in a new view, the proof still goes through there, but the envelope must be reissued for that view's digest. Checking the old envelope against `now` reports an export digest mismatch, on purpose.
