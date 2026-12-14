---
title: "PERMIT, DENY, NOT DECIDED: certified decisions for an agent's tool calls"
date: 2026-12-14
summary: LeanRDF 0.9.0 can guard an AI agent's tool calls with a policy. A call runs only on a PERMIT backed by a certificate that the permission applies and a countermodel that no prohibition does. Within a stated fragment, Lean proves the decision is always one of the three.
---
# Certified decisions for an agent's tool calls

An agent with tools needs rules: staff may read design documents, nobody reads the payroll, and audit reports go only to cleared agents and only for an audit. Writing those rules is easy. What is hard is trusting the yes/no that comes out of them, because a policy engine is one more program that can be wrong.

`leanrdf-policy` treats a policy decision as two entailment questions and answers both with evidence the verified checkers accept.

## Two questions per request

A request is an agent, an action, a target and a purpose. The tool builds a *decision graph* from the policies, the data and the request, and then asks:

1. Does the graph entail that some **permission** applies? Evidence: a derivation certificate.
2. Does it entail that some **prohibition** applies? Evidence either way: a certificate if it does, a countermodel if it does not.

PERMIT needs a permission certificate *and* a countermodel for the prohibition. DENY needs a prohibition certificate. If neither holds, the answer is NOT DECIDED, and the guard refuses. If the data is inconsistent, it says so.

```text
$ guard.sh ex:ada ex:read ex:spec42 ex:review -- echo tool: read ex:spec42
Permission certificate: accepted (11 nodes, bound to the decision graph by its envelope; rule ex:p1 …)
Absence countermodel: accepted (81 sorts, bound to the decision graph by its envelope)
Decision: PERMIT. By decide_permit_sound, the decision graph RDFS-entails the permission pattern
and not the prohibition pattern; by permit_consistent, it has an RDFS model.
```

Ada is a lecturer, lecturers are staff by an `rdfs:subClassOf` axiom, and staff may read design documents. The certificate is that RDFS derivation. The countermodel shows that no prohibition can be derived.

## The theorems

```lean
theorem decide_permit_sound (h : decide policies data R ev = .permit) :
    Allowed (decisionGraph policies data R) R
```

`Allowed` means the permission is entailed and the prohibition is not. Because PERMIT rests on a countermodel, it is a claim about *absence*, and it is proven like everything else.

The search itself is untrusted. The guard runs `leanrdf-decide` to find the evidence, and `leanrdf-policy decide` only checks it. Within V1's fragment, a library theorem says the search always reaches a decision:

```lean
theorem decideAuto_total (hp : Fragment .rdfs G (pattern .permission R))
    (hn : Fragment .rdfs G (pattern .prohibition R)) :
    decideAuto G R = .permit ∨ decideAuto G R = .deny ∨ decideAuto G R = .inconsistent ∨ …
```

Here NOT DECIDED is a real answer: no rule applies. It is never a timeout.

## Numbers and times

"Cleared agents" means agents whose `ex:clearance` is at least 3. That is a *value class*, computed with the [value comparison guards]({{BASE}}/blog/2026-12-14-value-comparisons/) and added to the decision graph as facts. Bob, with clearance 4, may read the audit report for an audit. Ada, with clearance 2, gets NOT DECIDED.

## Closing two holes

Writing the spec down turned up two ways for data to grant itself permissions:

- data that mentions the policy vocabulary (`pol:`) directly, for example asserting that some rule applies;
- `ex:q rdfs:subPropertyOf pol:target`, which would let any `ex:q` triple add targets.

Both are now rejected, the second in the object position too.

## A faster checker on the way

The first PERMIT took over two minutes, because the countermodel checker tried every assignment of five blank nodes over 62 sorts. The checker now drops a partial assignment as soon as it falsifies a query triple. A theorem, `firstAssignmentP_eq`, proves this gives the same answer as the full search. The same PERMIT now takes 0.06 seconds, and no countermodel theorem changed.
