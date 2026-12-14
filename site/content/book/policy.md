---
title: Certified decisions for agents
order: 18
summary: An agent's tool call decided against a policy with proof: rules as classes, values compared exactly, and a guard that runs the tool only when PERMIT is a theorem.
---
# Certified decisions for agents

An agent with tools will be asked to do something it must not do. "Read the payroll." "Delete the audit log." The usual answer is a rule engine that says yes or no, and you trust the engine. A wrong yes is a leak; nobody can check it afterwards.

LeanRDF's answer is the same as for answers and for writes: *no proof, no call*.

## Rules as classes

A policy says who may do what to which thing, and why. In LeanRDF each of those is a **class**: Staff may Read a DesignDoc, for any purpose. Ada is a Lecturer, lecturers are staff, so the rule applies to her, by RDFS entailment, the same entailment the rest of the book checks with certificates.

Some classes are not written down but computed. "Cleared" is everyone whose clearance is at least 3. A **value class** says so, and the comparison is exact: 3, `3.0` and `"3"^^xsd:integer` are the same number; a clearance of `"high"` is no number and clears nobody.

## Three answers and a refusal

For a request the policy package builds one graph, the decision graph, from the policies, the data, the request's purpose and the computed value classes. Then it asks two questions of it: does a permission apply, and does a prohibition apply?

- **DENY** needs a certificate that a prohibition applies. A prohibition wins over any permission.
- **PERMIT** needs a certificate that a permission applies *and* a countermodel showing that no prohibition does: a small, checked world in which the decision graph is true and no prohibition matches.
- **INCONSISTENT** needs a clash certificate: the decision graph contradicts itself, and nothing about it means anything.
- Anything else is **NOT DECIDED**, and a guard treats it as no.

Each of the first three is a theorem: `decide_permit_sound`, `decide_deny_sound`, `decide_inconsistent_sound`. The checkers that accept the evidence are the verified ones from the earlier chapters.

## Who finds the evidence

The policy package never searches. A finder does: `leanrdf-decide`, Elpi, another agent. Within the fragment that `leanrdf-decide` decides, a theorem says it always finds the evidence (`decideAuto_total`), so a request is never refused for lack of looking. Outside the fragment, the guard may say NOT DECIDED; it never says a wrong PERMIT.

## Data cannot grant

The data an agent brings must not mention the policy vocabulary. Otherwise an agent could write "this is a permission for me" into its own data. The policy base is also checked against shapes before any decision: one target per rule, a known operator per value class, no tricks with `rdfs:subPropertyOf`.

Try it on [`examples/policy-guard/`](https://github.com/Volland/rdf-lean/tree/main/examples/policy-guard): a guard that lets Ada read a design document, stops her at the payroll, refuses a write nobody allowed, and lets Bob read an audit report because his clearance is 4. The [Policy decisions](/docs/policy/) page has the details.
