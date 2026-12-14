## Why

Users have business rules that no W3C semantics covers: "a contractor with an active NDA may read design documents". Today they can only bake such rules into the data, where they are invisible to the verdict, or leave LeanRDF. Roadmap feature F14 takes them as **declared axioms**: Horn rules the user names, a certificate theorem `g ∪ R ⊨ q` with `R` listed in the envelope, and a verdict that is honest about where the trust moves: to the rules the user wrote.

## What Changes

- **Semantics.** `SatisfiesRule`, `SatisfiesRules` and entailment under domain rules: `SimpleEntailsUnder`, `RDFEntailsUnder`, `RDFSEntailsUnder` (library) and `OWLEntailsUnder` (`leanrdf-check`). With no rules each is the regime's entailment (`rdfsEntailsUnder_nil` …).
- **Theorems.** Checking under `regimeRules ++ R` is sound for entailment under `R`: `checkQuery_sound_under`, `checkQuery_sound_simple_under`, `checkQuery_sound_rdf_under`, `Derives.owlFor_sound_graph_under`, `Derives.elFor_sound_graph_under`; clashes: `checkClash_sound_rdfs_under` and the `owlFor`/`elFor` variants; countermodels: `checkCountermodelUnder_sound_simple/rdf/rdfs`, which also check every rule over the model's sorts; `checkQuery_under_nil` and `checkRegimeUnder_nil` for `R = []`.
- **Syntax.** An N3 subset (`LeanRDF/Parse/Rules/N3.lean`): `@prefix`, terms read by the Turtle parser, `# name:` comments, `?v` variables, one head triple, `math:` comparisons as value guards; unsafe rules, blank nodes and duplicate names are positioned errors; input is bounded.
- **Envelope.** An optional `axioms` field (`{rules, digest}`) and the rules digest of the regime extended by `R` (`rulesDigestUnder`); `Envelope.verifyUnder` rejects an envelope whose axioms do not match the rules supplied. Certificates without axioms, version 1 or 2, and every existing digest are unchanged.
- **Tools.** `--axioms RULES.n3` for `leanrdf-check`, `leanrdf-decide` (`decideUnderWithin`; a countermodel must satisfy `R`, or the verdict is unknown), `leanrdf-policy decide` (`decideOnUnder` and its theorems) and `leanrdf-datalog`; the MCP tools `check`, `check_countermodel`, `entail`, `policy_decide` and the Python and TypeScript clients take `axioms`. Verdicts list the rules and say they are trusted input.
- **Example.** `examples/domain-rules/`: the NDA rule as a plain check and as a policy guard.

## Capabilities

### New Capabilities

- `domain-rules`: rules as declared axioms, their syntax, entailment and checking under them, the envelope, the tools and the example.

### Modified Capabilities

- `certificate-check`: envelope verification with axioms.
- `entailment-decision`: `--axioms` for the decision command line.
- `policy-decisions`: `--axioms` for `leanrdf-policy decide`.
- `mcp-server`: the `axioms` argument.
- `distribution`: the wrappers' `axioms` argument.

## Impact

**Roadmap:** F14, "Domain rules as declared axioms".

**Code:** `LeanRDF/Entailment/DomainRules.lean`, `LeanRDF/Cert/DomainRules.lean`, `LeanRDF/Model/DomainRules.lean`, `LeanRDF/Parse/Rules/N3.lean`, `LeanRDF/Cert/Envelope.lean`, `LeanRDF/Cert/Json.lean`, `LeanRDF/Entailment/Soundness.lean` (`Derives.satisfies_graph_wf`); `check/LeanRDFCheck/DomainRules.lean`, `Cli.lean`, `Verdict.lean`, `check/DatalogMain.lean`; `decide/LeanRDFDecide/DomainRules.lean`, `Cli.lean`; `policy/LeanRDFPolicy/DomainRules.lean`, `Cli.lean`; `mcp/LeanRDFMcp/Tools.lean`; `wrappers/`; `trust/`.

**tg.md sections touched:** [[decisions#Domain rules are trusted axioms]], [[decisions#N3 subset for domain rules]], [[decisions#Countermodels check domain rules over sorts]], the simplifications of `add-domain-rules`, and [[changes#add-domain-rules]].
