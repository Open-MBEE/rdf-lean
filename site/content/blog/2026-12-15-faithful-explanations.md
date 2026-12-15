---
title: "Explanations that can't make things up"
date: 2026-12-15
summary: LeanRDF 0.14.0 explains a verdict by reading it off the certificate the verified checker accepted. Minimization cuts the certificate down to what one answer needs, and a theorem says every step shown is a checked step, so the explanation cannot say anything the proof doesn't.
---
# Explanations that can't make things up

"Why does the system think Ada is an agent?" Most reasoners answer that with a second program: a justification finder, a trace printer, or an LLM asked to summarize. That program writes a story *beside* the proof. Usually the story matches. Nothing guarantees that it does: oxilite 0.9.1, the store LeanRDF is meant to back, could explain an inference by a cycle, so its `why` tree was not a proof even when the answer was right.

LeanRDF 0.14.0 doesn't write a story. An explanation is the certificate the verified checker just accepted, cut down and printed. A theorem says so.

## One answer, nine steps

The example in `examples/explanations/` is a class chain, `Professor ⊑ Lecturer ⊑ Staff ⊑ Person ⊑ Agent`, and Ada is a professor. Ask whether Ada is an agent:

```text
$ leanrdf-check --data chain.nt --query query-ada-agent.nt --cert ada-agent.json --explain
Verdict: PROVEN. The verified checker accepted the certificate under rdfs: by checkQuery_sound, …
Explanation: 9 steps (the certificate had 9 nodes); every step is a node of the certificate the
verified checker accepted, minimized (explain_faithful): …
Goal ex:ada rdf:type ex:Agent:
  [8] ex:ada rdf:type ex:Agent  by rule rdfs9 from [1] [7]
    [1] ex:Person rdfs:subClassOf ex:Agent  a fact of the data
    [7] ex:ada rdf:type ex:Person  by rule rdfs9 from [6] [5]
      [6] ex:Lecturer rdfs:subClassOf ex:Person  by rule rdfs11 from [0] [3]
        [0] ex:Lecturer rdfs:subClassOf ex:Staff  a fact of the data
        [3] ex:Staff rdfs:subClassOf ex:Person  a fact of the data
      [5] ex:ada rdf:type ex:Lecturer  by rule rdfs9 from [2] [4]
        [2] ex:Professor rdfs:subClassOf ex:Lecturer  a fact of the data
        [4] ex:ada rdf:type ex:Professor  a fact of the data
```

(The tool prints full IRIs; they are shortened here.) Every line is a node of the certificate: its conclusion, the rule, and the nodes it was derived from. A leaf is a triple of the data. Nothing in the tree was added for the reader.

## Minimization: from 84 nodes to 9

A certificate is usually written for a whole query. `leanrdf-decide` proved that all 24 people in `staff.nt` are agents with one certificate of 84 nodes. To explain only Ada, most of those nodes are noise.

`--minimize` keeps the nodes the answer depends on through premises, and drops the rest:

```text
$ leanrdf-check --data staff.nt --query query-ada-agent.nt --cert everyone-agent-v1.json \
    --minimize --emit-envelope ada-agent-min.json
Minimized: 84 → 9 nodes; the minimized certificate is accepted (minimize_accepted)
Verdict: PROVEN. …
```

The smaller certificate is not trusted because it came from a trusted certificate. It is checked again, and a theorem says the check cannot fail:

```lean
theorem minimize_accepted {rules : List Rule} {g q : Graph} {c : Certificate}
    (h : checkQuery rules g q c = .ok ()) : checkQuery rules g q (c.minimize q) = .ok ()
```

It holds for every rule list, so every soundness theorem the project has (RDFS, OWL 2 RL, domain rules) applies to the minimized certificate unchanged. `minimize_used` says what "minimal" means: every kept node is a goal, a premise of the clash, or a premise of a later node. That is minimal by reachability. A shorter derivation of the same answer may exist, and minimization does not search for one.

## What "faithful" means here

`explain_faithful` is the claim in the header of every explanation. For every certificate `c` the checker accepts, about the explanation `e` of `c.minimize q`:

```lean
(∀ s ∈ e.steps, ∃ n ∈ c.nodes, s.conclusion = n.conclusion ∧ s.rule = n.rule) ∧
(∀ s ∈ e.steps, Derives rules g s.conclusion) ∧
(∀ G ∈ e.goals, ∃ s ∈ e.steps, G.step = some s.id ∧ s.conclusion = G.triple) ∧
e.goals.map (·.triple) = q.toList.map (·.instantiate c.mu)
```

In words: every step is a node the checker accepted; every step's conclusion is derivable from the data, so it is entailed under the verdict's theorem; every goal points to a step that concludes it; and the goals are exactly the query's triples. A clash certificate gets the same theorem, `explain_faithful_clash`. Both use only Lean's three standard axioms.

Two things stay outside the theorem, and the docs say so. The text tree and the JSON are rendering of `explanationOf`, which is untrusted printing code. And "faithful" is about the proof, not about what you meant by the query.

## Assumptions are named, and broken proofs explain nothing

With the [domain rules of 0.11.0]({{BASE}}/blog/2026-12-14-domain-rules/), an explanation marks the steps that rest on rules you supplied:

```text
Goal ex:alice ex:mayRead ex:spec42:
  [7] ex:alice ex:mayRead ex:spec42  by domain rule nda-holder-reads-design-docs (assumed) from [6] [5]
    [6] ex:alice rdf:type ex:NDAHolder  by domain rule nda-holder (assumed) from [2] [1] [3]
    …
Assumptions: the domain rules nda-holder, nda-holder-reads-design-docs, trusted input
```

"Alice may read spec42" is proven *given* the NDA policy. The explanation says which policy, and the RDFS step about spec42 being a design document is shown as a plain rule step.

A certificate the checker rejects gets no explanation at all:

```text
Verdict: CERTIFICATE REJECTED: node 7: premises do not match the body of rdfs9
Explanation: none; a certificate the checker does not accept explains nothing.
```

This is the point of reading explanations off the certificate. A story writer given a broken proof would still write a story. Here there is nothing to read.

For a refutation, `--explain` lists the query triples the countermodel makes false. When Dave's request is refuted, it shows `ex:dave ex:mayRead ex:spec42` as false in the model. `leanrdf-decide --explain` checks its own certificate with the checker of `leanrdf-check` first, then explains it the same way.

## Agents

The MCP server has a ninth tool, `explain`, and `check` takes `minimize`. The Python and TypeScript wrappers have `explain()`:

```python
from leanrdf import explain
v = explain(data="chain.nt", query="query-ada-agent.nt", cert="ada-agent.json")
for s in v.raw["explanation"]["steps"]:
    print(s["id"], s["rule"], s["kind"], s["premises"])
```

An agent that has to justify an action can pass on the steps as they are, instead of paraphrasing a proof it was handed. If a user asks "why?", the answer is the proof, cut to size.

## Not yet

- A smallest certificate over all derivations. Minimization keeps what is reachable and never searches.
- Explanations of memory certificates (`--statements`) and of countermodels with `--datatypes`.
- A witness per assignment when a refuted query has blank nodes.
- An MCP `classify` tool. It needs a fast certified OWL 2 EL closure, which is one of the next topics on the roadmap.

Everything here ships in [LeanRDF 0.14.0](https://github.com/Volland/rdf-lean/releases/tag/v0.14.0). The [explanations page]({{BASE}}/docs/explanations/) lists each theorem, and `examples/explanations/` has every run above with its recorded output.
