---
title: Explanations
order: 6
summary: Minimal certificates and faithful explanations: --minimize keeps the nodes an answer needs, --explain prints the steps of the accepted certificate, and the Lean theorems that tie each step to a checked node.
---
# Explanations

An explanation answers "why is this entailed?". LeanRDF reads it off the certificate the verified checker accepted, and nothing else: each step of an explanation is a node of that certificate, with its conclusion, its rule and its premises. No story is written beside the proof, so an explanation cannot say something the proof does not.

## Minimal certificates

`Certificate.minimize q c` (in `LeanRDF/Cert/Minimize.lean`) keeps the nodes that the answers to the query `q` and the clash depend on through premises, and renumbers them in order. The roots are the nodes whose conclusion is an instance of a query triple under the certificate's mapping, and the premises of the clash. The mapping and the envelope are kept; the goals become the renumbered roots.

| Theorem | What it says |
|---|---|
| `minimize_accepted` | if `checkQuery rules g q` accepts `c`, it accepts `c.minimize q`, for every rule list, so every soundness theorem applies unchanged |
| `minimize_accepted_clash` | the same for `checkClash` |
| `minimize_length_le` | the result has no more nodes |
| `minimize_node` | each node has the conclusion and the rule of a node of `c` |
| `minimize_used` | each node is a goal, a clash premise, or a premise of a later node |

"Minimal" is **reachability-minimal** (`minimize_used`): no node can be dropped without breaking a premise or losing an answer. It is not the smallest certificate over all derivations; that would need a search, and minimization never searches.

A certificate written for many answers is cut down to one answer's derivation. In `examples/explanations/` the 84-node certificate `leanrdf-decide` wrote for 24 people becomes the 9 nodes Ada's answer needs:

```bash
leanrdf-check --data staff.nt --query query-ada-agent.nt --cert everyone-agent-v1.json \
  --minimize --emit-envelope ada-agent-min.json
# Minimized: 84 → 9 nodes; the minimized certificate is accepted (minimize_accepted)
```

`--out FILE` writes the minimized certificate as it is; `--emit-envelope FILE` writes it with an envelope bound to the data, query, rules and regime just checked. An envelope binds the query it was written for, so a certificate with an envelope is minimized for that query; a version-1 certificate binds nothing and can be minimized for any sub-query.

## Faithful explanations

`explanationOf domain q c` (in `LeanRDF/Cert/Explain.lean`) has one step per node, its kind (`fact`, `rule`, or `domain-rule` for a rule of `--axioms`), one goal per query triple with the step that concludes it, and the domain rules used. `explain_faithful` states, for every certificate `c` accepted by `checkQuery rules g q`, about the explanation of `c.minimize q`:

- every step has the conclusion and the rule of a node of `c`;
- every step's conclusion is derivable (`Derives rules g`), hence entailed under the verdict's theorem;
- every goal names a step that concludes it, and the goals are the instances of the query triples.

`explain_faithful_clash` says the same for clash certificates. Both depend on `propext`, `Classical.choice` and `Quot.sound` only.

`leanrdf-check --explain` checks the certificate, minimizes it, checks the result again, and prints it as a tree per goal. A step shown before is named, not repeated:

```
Explanation: 8 steps (the certificate had 8 nodes); every step is a node of the certificate the verified checker accepted, minimized (explain_faithful): …
Goal <http://example.org/alice> <http://example.org/mayRead> <http://example.org/spec42>:
  [7] … ex:alice ex:mayRead ex:spec42  by domain rule nda-holder-reads-design-docs (assumed) from [6] [5]
    [6] … ex:alice rdf:type ex:NDAHolder  by domain rule nda-holder (assumed) from [2] [1] [3]
      [2] … ex:alice rdf:type ex:Contractor  a fact of the data
      …
Assumptions: the domain rules nda-holder, nda-holder-reads-design-docs, trusted input
```

With `--json`, the verdict has the field `explanation`: `faithful` (the statement above), `nodes` (`before`, `after`), `goals` (`triple`, `step`), `clash`, `steps` (`id`, `conclusion`, `rule`, `kind`, `premises`) and `assumptions`. The text and JSON forms are untrusted rendering of `explanationOf`; the trust is in the check and the theorems.

**Rejected certificates** explain nothing: the verdict is `rejected` (exit 2) and the explanation is `none` (`null` in JSON).

**Refutations.** For an accepted countermodel, `--explain` lists the ground query triples the model makes false. A query triple with blank nodes fails under every assignment but has no single witness, so it is not listed.

**Decisions.** `leanrdf-decide --explain` checks its own certificate with the checker of `leanrdf-check` and explains it the same way, or lists the false triples of its countermodel.

## Agents

The MCP tool `explain` runs `leanrdf-check --explain` and returns its JSON; `check` takes `minimize` and `out`. The Python and TypeScript wrappers have `explain()` and the same arguments. See [MCP server](/docs/mcp/).

## Left out

- A smallest certificate over all derivations.
- Explanations of memory certificates (`--statements`) and of countermodels with `--datatypes`.
- A witness per assignment for refutations of queries with blank nodes.
- The MCP tool `classify`: classification needs a closure under the OWL 2 EL rules, which is fast in Elpi and slow in Lean today (131 s for the anatomy example with naive rounds).
