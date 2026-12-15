# Explanations

Why a verdict holds, read off the certificate the verified checker accepted: `leanrdf-check
--explain` minimizes the certificate (`Certificate.minimize`, accepted again by
`minimize_accepted`) and prints its steps, each a node of the certificate with its conclusion,
rule and premises (`explain_faithful`). Nothing is written beside the proof, and a certificate the
checker rejects explains nothing.

- `chain.nt`: `ex:Professor ⊑ ex:Lecturer ⊑ ex:Staff ⊑ ex:Person ⊑ ex:Agent`, and `ex:ada` is a
  professor. `query-ada-agent.nt`: `ex:ada rdf:type ex:Agent`.
- `ada-agent.json`: the certificate `leanrdf-decide --evidence` wrote for it (9 nodes).
- `ada-agent-padded.json`: a version-1 copy with three nodes no answer uses (12 nodes).
- `ada-agent-tampered.json`: node 7 with other premises.
- `staff.nt`: the same chain with 24 people; `query-everyone.nt`: each of them is an agent.
- `everyone-agent.json`: the certificate `leanrdf-decide` wrote for the 24 answers (84 nodes);
  `everyone-agent-v1.json`: the same without its envelope, so that it can be checked against one
  of the answers (an envelope binds the query it was written for).
- The NDA runs use `../domain-rules/`.

| Run | What | Outcome |
|---|---|---|
| `chain` | `--explain` on the chain | PROVEN, and a tree of 9 steps: facts of the data and `rdfs9`/`rdfs11` steps with their premises |
| `chain-json` | the same with `--json` | the field `explanation`: `steps`, `goals`, `assumptions`, sizes |
| `rules` | `--axioms rules.n3 --explain` on Alice's read | PROVEN; the two NDA steps are marked as assumed domain rules |
| `rules-refuted` | `--explain` on Dave's countermodel | REFUTED; `ex:dave ex:mayRead ex:spec42` is false in the model |
| `large-minimize` | the 84-node certificate, `--minimize --emit-envelope ada-agent-min.json` for Ada only | PROVEN; 84 → 9 nodes, written with an envelope bound to Ada's query |
| `large-explain` | `--explain` on `ada-agent-min.json` | PROVEN with a verified envelope, 9 steps |
| `padded` | `--minimize --explain` on the padded certificate | 12 → 9 nodes |
| `tampered` | `--explain` on the tampered certificate | REJECTED (exit 2); "Explanation: none" |
| `decide` | `leanrdf-decide --explain` | PROVEN, with the explanation of its own certificate, checked first |

```bash
scripts/examples.sh explanations
```

"Minimal" is reachability-minimal: every kept node is a goal or a premise of a later node
(`minimize_used`). A smaller derivation of the same answer may exist; minimization does not search.
