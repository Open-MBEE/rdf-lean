# LeanRDF

<img src="site/assets/logo.svg" alt="LeanRDF logo" width="72" align="right">

**Website, book, documentation and examples: https://volland.github.io/rdf-lean/**

LeanRDF is RDF semantics you can prove. It is a set of Lean 4 libraries with a native RDF 1.2 data model (triple terms, reification and base directions included) and the W3C semantics of RDF, RDFS, OWL 2 RL and EL, SPARQL 1.1 and SHACL Core, written as Lean definitions. Untrusted engines find answers. A verified checker, or an engine proven against the semantics, turns them into theorems.

- **Elpi finds, Lean checks.** Elpi (λProlog, through [lean-elpi](https://github.com/Volland/lean-elpi)) saturates a graph and produces a proof certificate. The checker is proven sound, so an accepted certificate gives the theorem `g.RDFSEntails q` or `g.OWLEntails q`. A bug in the search can only produce a rejected certificate, never a wrong answer.
- **oxilite finds and stores, LeanRDF proves.** [oxilite](https://oxilitedb.com), a SPARQL store on SQLite, answers queries and materializes OWL closures. LeanRDF certifies each answer from oxilite's own explanation or from Elpi, and audits the whole closure.
- **Where certificates are not enough, the engine is proven.** A certificate shows that something follows, not that nothing is missing. The SPARQL evaluator and the SHACL validator are therefore proven to compute their semantics exactly.

## What is proven

| Package | Directory | Main theorem |
|---|---|---|
| `leanrdf` | `.` | `checkQuery_sound`: an accepted certificate gives `g.RDFSEntails q`, under 80 RDFS rules each proven sound; `checkQuery_sound_rdf` and `checkQuery_sound_simple` for the RDF and simple regimes; `canonical_iso`: RDFC-1.0 canonicalization never merges blank nodes; `checkCountermodel_sound_rdfs`: a checked countermodel proves `¬ g.RDFSEntails q` |
| `leanrdf-owl` | `owl/` | `Derives.owl_sound`, `Derives.el_sound`: 60 OWL 2 RL rules and 10 EL rules proven sound for the OWL 2 RDF-Based conditions; `checkClash_sound_owl`: 12 OWL 2 RL clash rules proven sound, so an accepted clash certificate proves the data has no OWL model |
| `leanrdf-sparql` | `sparql/` | `evalN_perm`, `runQuery_answer`: the evaluator's solutions are the SPARQL 1.1 semantics, up to order; `bgp_entailed`, `bgp_complete`: under RDF and RDFS every row over the certified closure is entailed, and complete on the fragment |
| `leanrdf-shacl` | `shacl/` | `validate_conforms`, `validate_sound`: "conforms" exactly when the data conforms, and every result is a real violation |
| `leanrdf-statements` | `statements/` | `decode_toRDF`, `toRDF_decode`: tiramemsu's bitemporal statement records export to RDF 1.2 reification and decode back exactly; `criterion` and `kernel_greatest`: the paper's Statement Graph criterion and export kernel; `checkMem_sound`, `unimpacted_checks`: a certificate that cites records is an entailment of a view's export, and a correction impacts exactly the certificates that cite it |
| `leanrdf-check` | `check/` | `checkRegime_sound`: one theorem for the checking tool, giving simple, RDF, RDFS or OWL entailment from an accepted certificate; the certificate's envelope binds it to the digests of its data, query and rules |
| `leanrdf-gate` | `gate/` | `admit_conforms`, `admit_derived`, `admit_consistent`, `reject_sound`: an admitted write's post-state conforms to the shapes, its derived triples are entailed, and, under `require-model`, it has a model; every SHACL reason of a rejection is a real violation |
| `leanrdf-elpi` | `elpi/` | the untrusted search: Elpi saturation, certificates, the demo, the oxilite bridge and the classifier |

The libraries contain no `sorry` and no new axioms. They use only `propext`, `Quot.sound` and `Classical.choice`, and tests pin the axioms of every main theorem. There is no Mathlib dependency: the core package depends on nothing.

| Test suite | Result |
|---|---|
| W3C RDF 1.1 N-Triples, Turtle, N-Quads, TriG | all pass |
| W3C RDF 1.2 N-Triples, N-Quads (with canonicalization), Turtle, TriG | all pass |
| W3C RDF 1.2 Semantics | 20 run: 16 certified, 4 not derived; 9 need datatypes outside D |
| W3C RDF Dataset Canonicalization (RDFC-1.0) | 86 / 86, poison graphs included |
| W3C OWL 2 inconsistency tests | 27 decided with checked clash certificates; 91 others listed as not decided (lists, datatypes, beyond OWL 2 RL, or no RDF/XML premise) |
| W3C SPARQL 1.1 Query | 97 syntax and 257 evaluation tests pass |
| W3C SHACL Core | 98 / 98 |
| Statement graphs, exhaustive | all 406,901 graphs of at most 4 records |

## Install without Lean

Each release ships the checkers and the MCP server as executables for Linux (x86_64) and macOS (arm64) that need no Lean toolchain, a container image, and thin Python and TypeScript wrappers over their `--json` output:

```bash
gh release download v0.12.0 -R Volland/rdf-lean -p 'leanrdf-0.12.0-linux-x86_64.tar.gz' -p SHA256SUMS
sha256sum -c --ignore-missing SHA256SUMS && gh attestation verify leanrdf-0.12.0-linux-x86_64.tar.gz -R Volland/rdf-lean
tar -xzf leanrdf-0.12.0-linux-x86_64.tar.gz && export PATH="$PWD/leanrdf-0.12.0-linux-x86_64/bin:$PATH"
docker run --rm -v "$PWD:/work" ghcr.io/volland/rdf-lean leanrdf-check --data d.nt --query q.nt --cert c.json --json
pip install "git+https://github.com/Volland/rdf-lean@v0.12.0#subdirectory=wrappers/python"
```

The first release with these assets is v0.10.0. See [Install without Lean](https://volland.github.io/rdf-lean/docs/install/); `scripts/dist.sh` builds a tarball from a checkout.

For auditors and integrators, each release from the next one on also carries an assurance pack, `leanrdf-VERSION-assurance.tar.gz`: the trust-base manifest (main theorems and their axioms), the simplifications with their impact, the W3C pass report, how to verify provenance and rebuild, and an engineering mapping to EU AI Act Art. 12 and 15 and ISO/IEC 42001. See [Assurance pack](https://volland.github.io/rdf-lean/docs/assurance/); `python3 scripts/assurance.py` builds one from a checkout.

## Quick start

Install [elan](https://github.com/leanprover/elan). Every package pins Lean 4.37.0-rc1; Lean 4.36.0 is also supported and tested in CI (`scripts/toolchain.sh v4.36.0`).

```bash
git clone https://github.com/Volland/rdf-lean && cd rdf-lean
lake build && lake test
cd elpi && lake build
lake exe leanrdf-demo examples/pets.nt examples/query-mammal-owner.nt
```

```
Query instance: _:owner ↦ <http://example.org/bob>
Query instance: _:pet ↦ <http://example.org/tom>
Certificate: 6 nodes, goals [1, 4, 5]
  [4] <http://example.org/bob> rdf:type <http://example.org/Person>  (rdfs2 [2, 1])
  [5] <http://example.org/tom> rdf:type <http://example.org/Mammal>  (rdfs9 [0, 3])
Verdict: ENTAILED. The certificate was accepted by the verified checker (compiled).
```

In Lean, the same pipeline ends in a theorem:

```lean
def cert : Certificate := (entailmentCertificate g q).toOption.getD default
theorem g_entails_q : g.RDFSEntails q := checkQueryB_sound (c := cert) (by native_decide)
```

## Tools

| Command | Package | Purpose |
|---|---|---|
| `leanrdf-demo DATA.nt QUERY.nt [--profile owl] [--cert OUT.json] [--total-fuel STEPS]` | `elpi/` | RDFS or OWL entailment of a query graph, with a checked certificate; REFUTED (exit 5) with a checked countermodel; INCONSISTENT (exit 4) when the data has a checked clash |
| `leanrdf-oxilite DATA PATTERN [--profile owl]` | `elpi/` | certify oxilite's answers; `--materialized` audits its OWL closure |
| `leanrdf-classify ONTOLOGY [--total-fuel STEPS]` | `elpi/` | certified class hierarchy of an OWL 2 EL ontology |
| `leanrdf-sparql query --location FILE --query Q [--regime rdfs]` | `sparql/` | run a SPARQL 1.1 query with the proven evaluator, optionally over the certified closure under RDF, RDFS and domain rules |
| `leanrdf-shacl validate --data DATA --shapes SHAPES` | `shacl/` | SHACL Core validation, report in Turtle |
| `leanrdf-sg check\|export\|decode\|kernel\|quote FILE` | `statements/` | statement records to RDF 1.2 and back, the export kernel, the quoting view |
| `leanrdf-check --data D --query Q (--cert C \| --countermodel M) [--rules R] [--json]` | `check/` | check a certificate someone else wrote, with no search: simple, RDF, RDFS, OWL 2 RL or EL; verifies the data, query and rules digests of a version-2 certificate |
| `leanrdf-check --statements S.jsonl --view V --query Q --cert C`, `leanrdf-check impact --statements S.jsonl --from V --to V C…` | `check/` | check a memory certificate whose facts cite statement records in a view of the store; say which certificates a change of view impacts |
| `leanrdf-gate admit --store S --add A --shapes SH [--manifest M] --tx T --first-eid E [--json]` | `gate/` | admit an agent's write only with proof: SHACL on the post-state, certified derivations, clash and model checks; emits statement records with provenance |

Exit codes are the same for every tool: `0` proven or ran, `1` not derived or does not conform, `2` a certificate was rejected (a bug on the untrusted side), `3` input error. "Not derived" is never a claim that something is false, because the rules are proven sound, not complete. A search that stops at its step budget also reports not derived, with exit `1`: a resource limit is never a verdict. The budget is 30 M steps by default; `--total-fuel` raises or lowers it in `leanrdf-demo` and `leanrdf-classify`.

## Examples

[`examples/`](examples/) has a runnable example for every tool, with recorded outputs. `scripts/examples.sh` checks them, and CI runs it on every push:

- RDFS entailment on a university ontology;
- RDF 1.2 reification: annotations, reified triples and propositions;
- statement graphs: bitemporal records exported per view, decoded back, and their kernel;
- six SPARQL queries over a library;
- SHACL validation of employees;
- oxilite's OWL 2 RL answers and closure, certified from a recording (including an explanation of oxilite's that LeanRDF rejects);
- certified classification of a SNOMED-style EL ontology.

Lean examples that compile with the tests show each library from code. `elpi/BridgeTests/CustomRule.lean` walks through adding a rule of your own: the rule, its soundness proof, Elpi search and the theorem.

## Use it as a dependency

```lean
require leanrdf from git "https://github.com/Volland/rdf-lean" @ "main"
require «leanrdf-shacl» from git "https://github.com/Volland/rdf-lean" @ "main" / "shacl"
```

Sub-packages are named by their directory: `sparql`, `owl`, `shacl`, `statements`, `check`, `gate` or `elpi`. See [Packages and installation](https://volland.github.io/rdf-lean/docs/packages/).

## Build and test everything

```bash
lake build && lake test                    # leanrdf
(cd sparql && lake build && lake test)     # leanrdf-sparql, with the W3C SPARQL suite
(cd owl && lake build && lake test)        # leanrdf-owl
(cd shacl && lake build && lake test)      # leanrdf-shacl, with the W3C SHACL Core suite
(cd statements && lake build && lake test) # leanrdf-statements, with the exhaustive check
(cd check && lake build && lake test)      # leanrdf-check, with the certificate corpus
(cd gate && lake build && lake test)       # leanrdf-gate, with the write-gate example
(cd elpi && lake build && lake test)       # leanrdf-elpi
scripts/examples.sh                        # the runnable examples
```

## Read more

- **[The book](https://volland.github.io/rdf-lean/book/)**: eighteen short chapters, from triples to model theory, rules, countermodels, saying no, Elpi, certificates, your own rules, certifying oxilite, SPARQL, OWL, SHACL, statement graphs and gating agent writes, and what is proven and trusted.
- **[The documentation](https://volland.github.io/rdf-lean/docs/)**: installation, every tool, the library API of each package, the certificate format, testing and contributing.
- **[The roadmap](https://volland.github.io/rdf-lean/roadmap/)**: what was built, phase by phase.
- **Design and requirements**: decisions, constraints and simplifications are a typed graph in `tg.md/`, and the requirements are OpenSpec capabilities in `openspec/specs/`. Read them with `tg search`, `tg section` and `tg trace --gaps`.

The site is built from `site/` with `python3 site/build.py`, using the Python standard library only.

## Licence

LeanRDF is licensed under either of the [MIT licence](LICENSE-MIT) or the [Apache License 2.0](LICENSE-APACHE), at your option. The W3C test suites vendored under the packages' test data keep their own licences.
