---
title: Gate the write
order: 17
summary: Agent memory fills up with wrong facts one write at a time. A gate that admits a write only with proof: shapes on the post-state, certificates for what was derived, and provenance that says why.
---
# Gate the write

An agent that remembers will sooner or later remember something wrong. It misreads a page, it chains two guesses, it overwrites a fact that a later inference needed. Each mistake is small. Then the next answer is built on it.

The fix is not a smarter agent. It is a door that only opens with proof. LeanRDF calls it the **write gate**, and its rule is short: *no proof, no entry*.

## What the gate asks

An agent proposes a **delta**: triples to add and triples to remove. Some added triples it saw or was told; those are *asserted*. Others it worked out, such as "Ada is staff, because she is a lecturer and lecturers are staff"; those are *derived*, and each must come with a certificate.

The gate looks at the memory as it would be after the write, the **post-state**, and asks three questions:

1. Does the post-state fit the memory's shapes? Every age at least 16, every member of staff with a name. The SHACL validator answers, and it is proven to answer exactly the SHACL semantics.
2. Is every derived triple really entailed by what is asserted? The certificate is checked by the verified checker, against the post-state, not against the memory before the write. A removal can break a derivation, and the gate notices.
3. Does the write make the memory contradict itself? If anyone supplies a clash certificate (Tom is a cat, Tom is a dog, and nothing is both) and the checker accepts it on the post-state, the write is refused.

If all three pass, the write is admitted. Four theorems say what that means: `admit_conforms`, `admit_derived`, `admit_consistent` under the stricter policy, and `reject_sound` for the reasons of a refusal.

## The gate does not search

The gate never looks for a derivation or a clash. Searching is what Elpi, oxilite and other agents do, and they are not trusted. The gate only checks what they bring. That keeps the part you must trust small: the checkers, the decision function and their proofs.

It also means the gate is honest about what it does not know. Unless it is given a model of the post-state, it cannot prove the memory consistent, only fail to find a contradiction it was shown. So consistency is a policy. By default the verdict says `consistency: unknown`. With `require-model`, a model must come with the write, and the verdict says `proven`.

## Memory that remembers why

An admitted write becomes statement records in tiramemsu's model: one per added triple, a retraction per removed one, all in one transaction. For every derived triple the gate adds one more record, a statement about a statement:

```
record 43:  (record 42)  urn:leanrdf:certifiedBy  "sha256:7d6c…"
```

Record 42 says Ada is staff. Record 43 says which certificate proved it. Because it is an ordinary record, it is bitemporal like any other, and it exports to RDF 1.2 as an annotation of the triple it is about. A later reader, human or agent, can fetch the certificate and check it again without trusting the agent that wrote it.

## A refusal is a repair target

A rejected write is not a dead end. The gate lists every reason it found: each SHACL result with its focus node, path, value and constraint, each certificate the checker refused with the checker's own message, each accepted clash. An agent can read that list and fix the write. `reject_sound` guarantees that every SHACL result it lists is a real violation, so the agent never chases a phantom.

Try it on [`examples/write-gate/`](https://github.com/Volland/rdf-lean/tree/main/examples/write-gate): one admitted write and three refused ones, and the [Write gate](/docs/gate/) page has the details.
