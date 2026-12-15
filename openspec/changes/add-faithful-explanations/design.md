## Context

- A certificate is a proof DAG: node `i` has id `i`, a conclusion, a rule name and premise ids of earlier nodes (`LeanRDF/Cert/Check.lean`). `checkQuery rules g q c` checks every node and then that each query triple, instantiated by the mapping, is an accepted conclusion; it does not read the goals or the envelope.
- `checkQuery_sound` and its regime, value and domain-rule variants turn acceptance into entailment. Every regime of `leanrdf-check` (`checkRegime`, `checkRegimeOver`, `checkRegimeUnder`) is `checkQuery` with some rule list over some graphs, and every clash check is `checkClash`.
- `leanrdf-decide` already prunes its certificates (`Certificate.prune`, untrusted, returned only when the checker accepts it). Elpi and oxilite certificates are pruned by their own tools. A certificate written for one query is accepted for any sub-query.
- An oxilite `why` tree can be circular ([[constraints#oxilite explanations can be circular]]).

## Goals / Non-Goals

**Goals:**
- A minimization whose result is accepted whenever the input is, proven once for every rule list.
- A precise, proven sense of "minimal".
- Explanations that show nodes of an accepted certificate and nothing else, with a Lean statement of that.
- `--minimize`, `--explain`, the MCP tool `explain` and the wrappers, without changing any output when the flags are absent.

**Non-Goals:**
- Globally smallest certificates (fewest nodes over all derivations): that is a search problem, and minimization never searches.
- Natural-language explanations or ontology-aware abbreviations of IRIs.
- Explanations of memory certificates (`--statements`) and per-assignment witnesses of countermodels for queries with blank nodes.
- `classify` (it needs a closure under the OWL rules; see the simplifications).

## Decisions

### Minimization by backward reachability

The roots are every node whose conclusion is an instance of a query triple under the certificate's mapping, and the premises of the clash. `markNeeded` walks the nodes from the last to the first, keeps a node when it is pending and makes its premises pending; `renumber` keeps the marked nodes in order and maps every id through a table of new ids (`rankTable`). The goals become the renumbered query roots.

`minimize_accepted` is proven by a simulation: the renumbered list is checked node by node against the original, with the invariant that the new conclusion at the new id of a kept node equals the old one (`checkNodes_renumber`). Closure under premises (`markNeeded_closed`) needs only that premises point to earlier nodes, which acceptance gives.

- **Alternative rejected:** roots from the certificate's `goals`, as `Certificate.prune` does. `checkQuery` does not read the goals, so a certificate whose goals miss a query triple would lose acceptance, and no theorem could hold for every input.
- **Alternative rejected:** a fallback that returns the input when the result is not accepted (`certifyQueryP`'s pattern). It makes acceptance trivial and says nothing about minimality; the proof shows the fallback is never needed.
- **Alternative rejected:** search for a smallest derivation. It is NP-hard in general (a set-cover over alternative derivations), would put a search in the checker's tool, and a certificate does not even hold the alternatives.

### Reachability-minimal is the claim

`minimize_used` states what "minimal" means: every node of the result is a goal, a premise of the clash, or a premise of a later node. Since premises point backward, by induction from the last node every node is used, through a chain of premises, by a root. Removing any node therefore breaks a premise reference or drops a root; but a different derivation of a root may be smaller, and that is not claimed. Duplicate conclusions that are both roots are both kept.

- **Alternative rejected:** claim "minimal" without a theorem, as a tested property only. The property is cheap to prove from the marking invariant (`markNeeded_used`), so it is proven.

### Explanations are read off accepted certificates

`explanationOf domain q c` has one step per node of `c` (with its kind: fact, rule of the regime, or domain rule named in `domain`) and one goal per query triple, with the first step concluding its instance. `leanrdf-check --explain` renders it only after the verified checker accepted the certificate and its minimization (it runs the checker on both; `minimize_accepted` proves the second passes). `explain_faithful` states, for an accepted certificate: every step of the explanation of its minimization is a node of the original (same conclusion and rule), every step's conclusion is `Derives` (hence entailed by the regime's soundness theorem), every goal has a step, and the goals are the query's instances. The text tree and the JSON are untrusted rendering of these steps: a step already shown is named, not repeated, so a DAG never becomes an exponential tree.

- **Alternative rejected:** explain by searching for a derivation (like oxilite's `why`). It can be circular or wrong, and nothing checks it.
- **Alternative rejected:** explain the certificate as given, without minimization. Steps that no goal uses are noise to a reader, and an explanation of a large shared certificate would show other answers' derivations.

### Refutations are explained by the model

For an accepted countermodel, `--explain` lists the ground query triples the model makes false, computed with the model checker's own `sHolds`. A query triple with blank nodes fails under every assignment but has no single witness, so it is not listed and the explanation says so.

- **Alternative rejected:** list a failing triple per assignment. The number of assignments is exponential in the query's blank nodes, and the list says little to a reader.

### Minimize in the checker's tool, not in decide

`--minimize` lives in `leanrdf-check`, which already holds the trusted checker, and the result is checked again before it is written. `leanrdf-decide` keeps its own pruning and gains `--explain`, which checks its certificate with the checker of `leanrdf-check` before explaining it.

- **Alternative rejected:** replace `Certificate.prune` in `leanrdf-decide` by `minimize`. It would change recorded evidence for no gain: decide's certificates are already reachability-minimal from their goals, which are its query roots.

## Constraints

- [[decisions#Axiom-clean library]] binds every theorem (must).
- [[constraints#oxilite explanations can be circular]]: an explanation is never trusted unless it is a checked certificate (must).
- The envelope is untrusted metadata the checker never reads ([[decisions#The envelope is untrusted metadata]]): minimization keeps it, and `--emit-envelope` writes a fresh one bound to the query checked.

## Risks / Trade-offs

- **A large DAG makes a long text tree.** → Shared steps are named, not repeated; indentation stops at 40 levels; the JSON form is flat.
- **Minimizing for a sub-query of the envelope's query.** → The envelope binds the original query, so such a check is rejected; the example strips the envelope of decide's certificate (a version-1 certificate binds nothing) and binds the minimized one again with `--emit-envelope`.
- **The text rendering is untrusted.** → It prints the steps of `explanationOf` and nothing else; the JSON field is the same structure, and the tests compare both with the command line.
