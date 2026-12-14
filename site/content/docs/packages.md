---
title: Packages and installation
order: 2
summary: The thirteen Lake packages, what each one contains and requires, and how to depend on them from your own project.
---
# Packages and installation

To check certificates, decide entailment or run the MCP server without a Lean toolchain, use a release tarball, the container image or a wrapper: see [Install without Lean](/docs/install/). This page is for building from source and depending on the libraries.

LeanRDF is split into packages so that you build only what you use. A Lake `require` brings in a package's whole dependency tree, so the core has no dependencies at all, and the Elpi engine is required only by the package that searches.

| Package | Directory | Requires | Contents |
|---|---|---|---|
| `leanrdf` | `.` | nothing | RDF terms, triples, graphs and datasets; N-Triples, N-Quads, Turtle and TriG; XSD values; the RDF 1.2 model theory; the 80 RDFS rules with soundness proofs; triple terms and reification; RDFC-1.0 canonicalization and graph digests; certificates, their envelopes and the verified checker; SHA-256 and a regex engine |
| `leanrdf-sparql` | `sparql/` | `leanrdf`, `leanrdf-decide` | the SPARQL 1.1 algebra, its semantics, an evaluator proven to compute it, the parser, result formats and `leanrdf-sparql`; the second library `LeanRDFSparqlEntail` runs queries under RDF, RDFS and domain rules over the closure of `leanrdf-decide` (`import LeanRDFSparql` builds nothing of `leanrdf-decide`) |
| `leanrdf-owl` | `owl/` | `leanrdf` | the OWL 2 RDF-Based conditions the rules need, 60 OWL 2 RL rules and 10 EL rules with soundness proofs |
| `leanrdf-shacl` | `shacl/` | `leanrdf` | the SHACL Core semantics, a validator proven to compute it, the shapes reader, the report and `leanrdf-shacl` |
| `leanrdf-statements` | `statements/` | `leanrdf` | tiramemsu's bitemporal statement records, their exact RDF 1.2 export and decoder, the Statement Graph criterion, the export kernel, history closure, the quoting view, memory certificates with citations and retraction impact, and `leanrdf-sg` |
| `leanrdf-check` | `check/` | `leanrdf`, `leanrdf-owl`, `leanrdf-statements` | the regimes `simple`, `rdf`, `rdfs`, `owl` and `el` under `checkRegime_sound`, the verdict vocabulary, envelope verification, memory checks in a view (`checkMemRegime_sound`) and `leanrdf-check`, with `impact`; no search |
| `leanrdf-decide` | `decide/` | `leanrdf`, `leanrdf-check` | `decideEntailment` for simple, RDF and RDFS entailment: saturation in Lean, certificates and countermodels from the closure, checked by the trusted checkers, the decidable fragment `fragment?`, and `leanrdf-decide`; no Elpi |
| `leanrdf-policy` | `policy/` | `leanrdf`, `leanrdf-shacl`, `leanrdf-check`, `leanrdf-decide` | policy decisions for tool calls: the `pol:` vocabulary with value classes, the policy shapes, `decide` with `decide_permit_sound`, `decide_deny_sound`, `permit_consistent` and `decide_inconsistent_sound`, `decideAuto` with `decideAuto_total`, and `leanrdf-policy`; no Elpi |
| `leanrdf-mcp` | `mcp/` | `leanrdf`, `leanrdf-sparql`, `leanrdf-shacl`, `leanrdf-check`, `leanrdf-decide`, `leanrdf-gate`, `leanrdf-policy` | the MCP server `leanrdf-mcp`: the command lines as Model Context Protocol tools over stdio, each result the command line's JSON verdict; no theorems of its own, no Elpi |
| `leanrdf-gate` | `gate/` | `leanrdf`, `leanrdf-shacl`, `leanrdf-statements`, `leanrdf-check` | the write gate: deltas and manifests, `admit` with `admit_conforms`, `admit_derived`, `admit_consistent` and `reject_sound`, record emission with provenance, and `leanrdf-gate`; no search |
| `leanrdf-elpi` | `elpi/` | `leanrdf`, `leanrdf-owl`, `leanrdf-statements`, lean-elpi v0.3.3 | Elpi saturation from the proven rules, certificates from closures (with citations over statement graphs, `memCertificate`), `leanrdf-demo`, `leanrdf-oxilite` and `leanrdf-classify` |
| `leanrdf-fuzz` | `fuzz/` | `leanrdf`, `leanrdf-sparql`, `leanrdf-check` | seeded differential fuzzing of the parsers against oxilite and certificate mutation testing (`leanrdf-fuzz`); a test tool, not a dependency for users |
| `leanrdf-trust` | `trust/` | every package except `leanrdf-elpi`, `leanrdf-fuzz`, `leanrdf-policy` and `leanrdf-mcp` | the trust-base manifest (`leanrdf-trust manifest`): main theorems with their axioms, `native_decide` dependencies and source digests; a release tool |

All packages use Lean 4.37.0-rc1, are version 0.11.0 and are licensed MIT OR Apache-2.0.

## Depending on LeanRDF

Add a `require` to your `lakefile.lean`. For the core, the repository root is the package:

```lean
require leanrdf from git "https://github.com/Volland/rdf-lean" @ "main"
```

For any other package, name its directory after the revision. Its own `require leanrdf from ".."` resolves inside the same checkout:

```lean
require «leanrdf-sparql» from git "https://github.com/Volland/rdf-lean" @ "main" / "sparql"
require «leanrdf-owl» from git "https://github.com/Volland/rdf-lean" @ "main" / "owl"
require «leanrdf-shacl» from git "https://github.com/Volland/rdf-lean" @ "main" / "shacl"
require «leanrdf-statements» from git "https://github.com/Volland/rdf-lean" @ "main" / "statements"
require «leanrdf-gate» from git "https://github.com/Volland/rdf-lean" @ "main" / "gate"
require «leanrdf-policy» from git "https://github.com/Volland/rdf-lean" @ "main" / "policy"
require «leanrdf-mcp» from git "https://github.com/Volland/rdf-lean" @ "main" / "mcp"
require «leanrdf-elpi» from git "https://github.com/Volland/rdf-lean" @ "main" / "elpi"
```

Use the same `lean-toolchain` as LeanRDF (`leanprover/lean4:v4.37.0-rc1`), then run `lake update` and `lake build`. A project on Lean 4.36.0 keeps its toolchain with `lake update --keep-toolchain`. Pin a commit hash instead of `main` for reproducible builds. The tag `v0.1.0` marks the first release, which had the core and Elpi packages only; `v0.2.0` moved every package to RDF 1.2, `v0.3.0` added `leanrdf-statements`, `v0.3.1` aligned it with tiramemsu, `v0.4.0` added `leanrdf-check` and certificate envelopes, `v0.5.0` added clash certificates and countermodels, `v0.5.0-lean4.37.0-rc1` is the same release on Lean 4.37.0-rc1, `v0.6.0` added `leanrdf-gate`, `v0.6.1` made the core, OWL and SHACL libraries Lean modules and added skolemization, `v0.7.0` added OWL 2 RL property chains and exposed the OWL rule definitions to importing packages, `v0.8.0` added certified memory: certificates that cite statement records, checked in a view, with retraction impact, and `v0.9.0` added `leanrdf-policy`, certified decisions for agents' tool calls, together with the ontology and verification track: datatypes, OWL list rules and full conditions, `leanrdf-decide`, RDF/XML, recursive SHACL, `leanrdf-trust` and `leanrdf-fuzz`, and `v0.10.0` added `leanrdf-mcp`, an MCP server for agents, and release tarballs, a container image and Python and TypeScript wrappers that need no Lean toolchain, and `v0.11.0` added domain rules: user Horn rules in an N3 subset as named axioms, with certificates, countermodels and policy decisions under them.

## Imports

Each package has one umbrella module that imports everything:

| Package | Import | Namespace |
|---|---|---|
| `leanrdf` | `import LeanRDF` | `LeanRDF`, with `LeanRDF.RDFS`, `LeanRDF.Cert`, `LeanRDF.NTriples`, `LeanRDF.Turtle`, `LeanRDF.Xsd`, `LeanRDF.Vocab` |
| `leanrdf-sparql` | `import LeanRDFSparql` | `LeanRDF.Sparql` |
| `leanrdf-owl` | `import LeanRDFOwl` | `LeanRDF.Owl` |
| `leanrdf-shacl` | `import LeanRDFShacl` | `LeanRDF.Shacl` |
| `leanrdf-statements` | `import LeanRDFStatements` | `LeanRDF.Statements`, with the vendored `StatementExport` |
| `leanrdf-elpi` | `import LeanRDFElpi` | `LeanRDF.Bridge`, `LeanRDF.Oxilite`, `LeanRDF.Classify` |

Smaller imports work too, for example `import LeanRDF.Parse.Turtle.Parser` alone. The module list is on the [Reference](/reference/) page.

## Executables

| Command | Package | Purpose |
|---|---|---|
| `leanrdf-demo` | `leanrdf-elpi` | RDFS entailment of a query graph, with a checked certificate |
| `leanrdf-oxilite` | `leanrdf-elpi` | certify oxilite's answers or its materialized OWL closure |
| `leanrdf-classify` | `leanrdf-elpi` | certified class hierarchy of an OWL 2 EL ontology |
| `leanrdf-sparql` | `leanrdf-sparql` | run a SPARQL 1.1 query with the proven evaluator |
| `leanrdf-shacl` | `leanrdf-shacl` | validate data against SHACL Core shapes |
| `leanrdf-sg` | `leanrdf-statements` | check, export, decode, peel and quote statement records |
| `leanrdf-decide` | `leanrdf-decide` | decide simple, RDF or RDFS entailment, with checked evidence |
| `leanrdf-policy` | `leanrdf-policy` | decide an agent's tool call against a policy base, with checked evidence |
| `leanrdf-mcp` | `leanrdf-mcp` | serve the command lines as MCP tools over stdio, for agents ([MCP server](/docs/mcp/)) |

Run them with `lake exe NAME ARGS` in their package directory, or from `.lake/build/bin/NAME` after `lake build`. See [Command-line tools](/docs/cli/).
