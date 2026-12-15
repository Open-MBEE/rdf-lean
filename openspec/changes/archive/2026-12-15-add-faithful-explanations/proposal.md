## Why

An agent that acts on a verdict, or a person who reviews one, wants to know *why* it holds. Today the only "why" LeanRDF users see comes from finders: oxilite's `why` tree can be circular even when the answer is right ([[constraints#oxilite explanations can be circular]]), and a story written beside a proof is not checked by anything. Certificates also carry nodes their goals do not need, which makes them larger to ship and harder to read. Roadmap feature F16 asks for **minimal certificates and faithful explanations**: an explanation that is read off a certificate the verified checker accepted, and checked as that certificate, never a separate narrative. F3 also left out the MCP tool `explain`.

## What Changes

- **Minimal certificates.** `Certificate.minimize q c` keeps the nodes the query (each node concluding an instance of a query triple) and the clash depend on, by backward reachability over premises, renumbers them in order and keeps the mapping and the envelope. Theorems: `minimize_accepted` (acceptance by `checkQuery rules g q` is kept, so every soundness theorem applies unchanged), `minimize_accepted_clash`, `minimize_length_le` (no larger), `minimize_node` (each node is a node of the original) and `minimize_used` (reachability-minimal: every node is a goal, a clash premise or a premise of a later node). Globally smallest proofs are not claimed.
- **Faithful explanations.** `explanationOf` reads steps (id, conclusion, rule, premises, kind fact / rule / domain-rule) and goals off a certificate. `explain_faithful` and `explain_faithful_clash`: for an accepted certificate, the explanation of its minimization has only nodes of the certificate, every step's conclusion is derivable (so entailed by the regime's theorem), and every query triple has a step.
- **Command lines.** `leanrdf-check --minimize [--out FILE]` (and `--emit-envelope` writes the minimized certificate with an envelope bound to the query checked), `leanrdf-check --explain` (text tree or the JSON field `explanation`; for an accepted countermodel, the ground query triples it makes false; for a rejected certificate, none), `leanrdf-decide --explain`. Output without the flags is unchanged.
- **MCP and wrappers.** The tool `explain` (`leanrdf-check --explain`); `minimize` and `out` on `check`; a Boolean parameter kind. Python `explain()` and TypeScript `explain()`, `minimize`/`out` on `check`.
- **Example.** `examples/explanations/`: a subclass chain, the NDA domain rules, a certificate of 84 nodes from `leanrdf-decide` minimized to 9 for one question and re-bound with `--emit-envelope`, a padded certificate (12 → 9), a tampered one, and `leanrdf-decide --explain`.

## Capabilities

### New Capabilities

(none)

### Modified Capabilities

- `certificates`: minimal certificates and faithful explanations.
- `certificate-check`: the `--minimize`, `--out` and `--explain` options and the explanations example.
- `entailment-decision`: `--explain` for `leanrdf-decide`.
- `mcp-server`: the `explain` tool, `minimize` on `check`, Boolean arguments.
- `distribution`: the wrappers' `explain` and `minimize`.

## Impact

**Roadmap:** F16, "Minimal certificates and faithful explanations"; F3's `explain` tool.

**Code:** `LeanRDF/Cert/Minimize.lean`, `LeanRDF/Cert/Explain.lean`, `Tests/Cert/Minimize.lean`; `check/LeanRDFCheck/Explain.lean`, `Cli.lean`, `Verdict.lean`, `check/CheckTestsMain.lean`; `decide/LeanRDFDecide/Cli.lean`; `mcp/LeanRDFMcp/Tools.lean`, `mcp/McpTestsMain.lean`; `wrappers/`; `trust/theorems.json`, `trust/manifest.lock.json`; `examples/explanations/`, `scripts/examples.sh`, CI.

**tg.md sections touched:** [[decisions#Explanations are read off accepted certificates]], [[decisions#Minimization by backward reachability]], the simplifications of `add-faithful-explanations`, [[simplifications#No classify tool]] and [[changes#add-faithful-explanations]].
