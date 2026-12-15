---
type: Change
status: proposed
date: 2026-10-29
---
# Changes

The OpenSpec changes that build LeanRDF, one per milestone, in order. Each lives in `openspec/changes/<name>/` (`openspec/changes/archive/` once done) and is archived, and committed, when its acceptance criteria pass.

Do not start a change before the one it depends on is archived; the Elpi bridge depends on stable `Rule` definitions.

## M0 skeleton

Task 0 and the empty skeleton: [[integration-contract]], both Lake packages building and `lake test` running in each. Done on 2026-10-29 without an OpenSpec change.

- status:: applied

## add-rdf-core

M1: terms, literals, generalized triples with `WellFormed`, the opaque graph with its membership lemmas, blank-node isomorphism as a definition, and the `rdf:`, `rdfs:`, `xsd:` vocabulary.

Capability `rdf-core`. Unit tests for term equality, triples and graph operations; no `sorry`. `Literal` is declared in `Core/Term.lean` because `Term` contains it; its operations are in `Core/Literal.lean`.

- status:: archived

## add-ntriples

M2: native N-Triples parser and sorted serializer, passing the W3C `rdf-n-triples` positive and negative syntax tests, with stable round-trips.

Capability `ntriples`. Depends on [[changes#add-rdf-core]].

- status:: archived

## add-rdfs-entailment

M3: `SimpleInterp`, `RDFInterp`, `RDFSInterp` and `RDFSCore`; `Rule` with guards; `Derives`; `Derives.sound` and `Derives.sound_graph` for rdfs2, 3, 5, 7, 9 and 11; the vacuity tests.

Capabilities `rdf-semantics` and `rdfs-entailment`. See [[decisions#Semantics tested against vacuity]].

- status:: archived

## add-elpi-bridge

M4: a hand-written Elpi term encoding, generated `step` clauses, the `saturate.elpi` driver and closure readout; subclass and domain/range golden cases.

Capability `elpi-bridge`, in the `leanrdf-elpi` package.

- status:: archived

## add-certificates

M5: certificate format and JSON, `check` and `check_sound`, the CertifyingDatalog exporter, negative tests on tampered certificates, and the end-to-end test from N-Triples to `Derives`.

Capability `certificates`.

- status:: archived

## add-rdfs-full

The remaining RDFS 1.1 patterns (`rdfs1`, `rdfD2`, `GrdfD1`, `rdfs4a` to `rdfs13`) with their guards and the finite axiomatic triples, each proven sound.

Extends `rdfs-entailment`. Comes after [[changes#add-certificates]] and before the demo, so the demo shows a full closure.

- status:: archived

## add-demo

M6: `lake exe leanrdf-demo` per [[decisions#Demo never claims non-entailment]], with an example ontology and queries.

- status:: archived

## add-turtle

M7: native Turtle parser on the W3C `rdf-turtle` suite.

Capability `turtle`. See [[decisions#N-Triples first, native Turtle later]].

- status:: archived

## release-v0-1

P0: licence `MIT OR Apache-2.0`, package metadata, CI for both packages, the public repository and the `v0.1.0` release.

Capability `release`. Starts the roadmap of [[decisions#LeanRDF is the proof layer for oxilite]]. See [[decisions#Dual licence, CI and a tagged release]]. Released on 2026-10-30.

- status:: archived

## add-datasets

P1: `Quad` and `Dataset`, N-Quads and TriG with the W3C suites.

Capability `datasets`. See [[decisions#Datasets as sets of quads]] and [[decisions#TriG on the Turtle statement parser]], which supersede [[decisions#No datasets in v0.x]].

- status:: archived

## add-xsd-values

P1: XSD value spaces, canonical forms with round-trip proofs, and comparison with numeric promotion.

Capability `xsd-values`. See [[decisions#Exact XSD values with proven canonical forms]].

- status:: archived

## add-oxilite-certify

P2: certify oxilite's RDFS answers from its `why` trees or with Elpi; `leanrdf-oxilite`.

Capability `oxilite-bridge`. Depends on [[changes#release-v0-1]]. See [[decisions#Two ways to certify oxilite's answers]].

- status:: archived

## add-sparql-algebra

P3: package `leanrdf-sparql` with the §18 algebra semantics, expressions, a regex engine and an evaluator proven against the semantics.

Capability `sparql-algebra`. Depends on [[changes#add-datasets]] and [[changes#add-xsd-values]]. See [[decisions#Layers as packages in one repository]] and [[decisions#A proven reference evaluator for SPARQL]].

- status:: archived

## add-sparql-syntax

P3: SPARQL 1.1 parser and translation, result formats, `leanrdf-sparql`, the W3C query tests and a differential report against oxilite.

Capability `sparql-syntax`. Depends on [[changes#add-sparql-algebra]]. See [[decisions#SPARQL syntax, extensions and the W3C suite]].

- status:: archived

## add-owl-rl

P4: package `leanrdf-owl` with the OWL 2 RDF-Based conditions and the fixed-arity OWL 2 RL rules proven sound; OWL why trees and materialized inferences from oxilite certified.

Capabilities `owl-rl` and `oxilite-bridge`. Depends on [[changes#add-oxilite-certify]]. See [[decisions#OWL 2 RL as sound rules over a subset of the RDF-Based conditions]].

- status:: archived

## add-shacl-core

P5: package `leanrdf-shacl` with the SHACL Core semantics, a validator proven against it and the W3C core tests.

Capability `shacl-core`. Depends on [[changes#add-datasets]], [[changes#add-xsd-values]] and the regex engine of [[changes#add-sparql-algebra]]. See [[decisions#SHACL Core with a validator proven against its semantics]].

- status:: archived

## add-owl-el

P6: EL completion rules proven sound and certified classification with `leanrdf-classify`.

Capability `owl-el`. Depends on [[changes#add-owl-rl]]. See [[decisions#EL classification by fixed-length lists and certified subsumptions]].

- status:: archived

## add-rdf12-core

R1: `Term.triple`, `Literal.dirLang`, recursive `WellFormed`, `Basic`, isomorphism through triple terms, `IT` in simple interpretations, N-Triples and N-Quads 1.2, and opaque pass-through in every package.

Capabilities `rdf-core`, `ntriples`, `datasets`, `rdf-semantics`, `elpi-bridge`, `certificates`, `sparql-algebra`, `sparql-syntax`, `shacl-core`, `oxilite-bridge`. Depends on [[changes#add-owl-el]]. See [[decisions]].

- status:: archived

## add-rdf12-syntax

R2: Turtle and TriG 1.2, covering version directives, `LANG_DIR`, triple terms, reified triples and annotations desugared by §7.3, plus the W3C RDF 1.2 Turtle and TriG suites.

Capabilities `turtle` and `datasets`. Depends on [[changes#add-rdf12-core]]. See [[decisions#Reification as sugar in the statement parser]].

- status:: archived

## add-rdf12-semantics

R3: the RDF and RDFS layers of RDF 1.2 Semantics: `rdf:dirLangString` recognized, `rdfs:Proposition`, the new axioms, rdfs14 and rdfs14a proven sound, and the W3C RDF 1.2 semantics tests. Release v0.2.0.

Capabilities `rdf-semantics`, `rdfs-entailment` and the bridge capabilities. Depends on [[changes#add-rdf12-syntax]]. See [[decisions]].

- status:: archived

## add-statement-graphs

S1: package `leanrdf-statements`, adding bitemporal statement records, views, the exact reifier export to RDF 1.2, the paper's kernel, criterion, history and quoting results, and `leanrdf-sg`. Release v0.3.0.

Capabilities `statement-graphs` and `release`. Depends on [[changes#add-rdf12-semantics]]. See [[decisions]] and [[concepts]].

- status:: archived

## align-sg-with-tiramemsu

S2: valid time exported as `tm:validFromMs` and `tm:validToMs`, apart from tiramemsu's `xsd:dateTime` virtual predicates; tiramemsu's `tm export --format sg-nt12` recorded and checked byte for byte. Release v0.3.1.

Capabilities `statement-graphs` and `release`. Depends on [[changes#add-statement-graphs]]. See [[decisions#Valid time under its own names]].

- status:: archived

## add-certificate-check

F1 of the agentic roadmap (`docs/ROADMAP.md`): package `leanrdf-check` with the verified checker and no search, five regimes, `checkRegime_sound`, `leanrdf-check` with a JSON verdict, and a recorded certificate corpus.

Capability `certificate-check`. Depends on [[changes#align-sg-with-tiramemsu]]. See [[decisions#A checker package without the search]].

- status:: archived

## add-certificate-envelope

F2: SHA-256 in the core, RDFC-1.0 canonicalization with an isomorphism theorem, graph digests, certificate version 2 with an envelope that `leanrdf-check` verifies. Release v0.4.0.

Capabilities `rdf-canonicalization`, `certificates`, `certificate-check` and `release`. Depends on [[changes#add-certificate-check]]. See [[decisions#The envelope is untrusted metadata]] and [[decisions#RDFC-1.0 written in the core, with an isomorphism theorem]].

- status:: archived

## add-inconsistency-certificates

F4: clash certificates whose acceptance proves that the data has no model, the fixed-arity OWL 2 RL rules that conclude `false`, and the `inconsistent` verdict (exit 4).

Capabilities `inconsistency`, `owl-rl` and `certificate-check`. Depends on [[changes#add-certificate-envelope]]. See [[decisions#Clash rules are a separate rule kind]] and [[decisions#Inconsistency is checked before entailment]].

- status:: archived

## add-countermodels

F5: finite countermodels checked by a verified model checker, so `refuted` (exit 5) proves non-entailment for the simple, RDF and RDFS regimes. Release v0.5.0.

Capabilities `countermodels`, `certificate-check` and `release`. Depends on [[changes#add-inconsistency-certificates]].

- status:: archived

## add-write-gate

F6: `leanrdf-gate`, admission control for agent writes: SHACL on the post-state, certificates for derived triples, a clash check, and statement records that cite the certificates. Release v0.6.0.

Capabilities `write-gate` and `release`. Depends on [[changes#add-countermodels]]. Built on Lean 4.37.0-rc1, not the v4.35.0 its tasks named, because the repository moved first. See [[decisions#The gate checks and never searches]] and [[decisions#Admission is a pure function with theorems]].

- status:: applied

## add-proof-carrying-memory

F7: certificates whose facts cite statement records, checked in a view of a statement graph, with retraction impact. Release v0.8.0.

Capabilities `certified-memory` and `release`. Depends on [[changes#add-write-gate]]. Built on the commit after `add-rdfs-decision-procedure`, so the version bump covers `leanrdf-decide` too. See [[decisions#Citations live beside the certificate]], [[decisions#Memory checks run on the export]], [[decisions#Strict citations make impact exact]] and [[decisions#Memory in the statements package, its command in check]].

- status:: archived

## add-policy-decisions

F9: a minimal policy vocabulary and certified PERMIT, DENY and NOT DECIDED decisions for an agent's tool calls. Release v0.9.0.

Capabilities `policy-decisions` and `release`. Depends on [[changes#add-proof-carrying-memory]], [[changes#add-value-comparison-guards]] and `add-rdfs-decision-procedure` (V1). Implemented on `feat/add-policy-decisions`: the package `policy/` (`leanrdf-policy`), value classes, decisions within V1's fragment, a pruned query search in `LeanRDF/Model/Check.lean`, and `examples/policy-guard/`. See [[decisions#Applicability is entailment of a match pattern]], [[decisions#Value classes as computed facts]], [[decisions#Decisions within the fragment]] and [[concepts#Policy decision]].

- status:: archived

## add-d-entailment

O1a (roadmap F8): five XSD datatypes recognized in the semantics: `XsdInterp ds`, entailment over a chosen datatype set, and value normalization. Ontology and verification track, proposed on 2026-12-12; see `docs/ROADMAP.md` §8.

Ill-typed `xsd:string` literals have no value, so XSD interpretations over `xsd:string` exist.

Capabilities `xsd-values` and `rdf-semantics`. Implemented on `feat/add-d-entailment`: `LeanRDF/Xsd/Recognized.lean`, `LeanRDF/Semantics/Xsd.lean`, `DateTime.parse_canonical` (the canonical `dateTime` now keeps its timezone), the small-model field `ds` and `Tests/Semantics/XsdModel.lean`.

- status:: archived

## add-datatype-rules

O1b: datatype rules over recognized datatypes, GrdfD1 in every position inside `rdfsRulesOver`, checking modulo values, ill-typed literal clashes and `--datatypes`. Ontology and verification track, proposed on 2026-12-12; see `docs/ROADMAP.md` §8.

`rdfsRules` and its digest are unchanged.

Capabilities `rdfs-entailment`, `certificates`, `inconsistency`, `certificate-check` and `rdf-semantics`. Depends on [[changes#add-d-entailment]]. Implemented on `feat/add-datatype-rules`: the guards `valueIn` and `containsIllTyped`, `rdfRulesOver`, `rdfsRulesOver`, `checkQueryOver`, `dClashRulesOver`, `leanrdf-check --datatypes`, and the W3C tests `opaque-literal` and `malformed-literal`.

- status:: archived

## add-value-comparison-guards

O1d: comparison guards over exact XSD values in rules, for the numeric and temporal conditions of policy decisions (F9). Ontology and verification track, proposed on 2026-12-12; see `docs/ROADMAP.md` §8.

Capabilities `xsd-values` and `rdfs-entailment`. Depends on [[changes#add-datatype-rules]]. Implemented on `feat/add-value-comparison-guards`: `DateTime.Lt` and `DateTime.compare?_spec`, `DValue.Lt`, `DValue.compare?` and `DValue.compare?_spec`, the guard `valueCompare` with `CmpOp` and `GArg`, its rendering, the Elpi tables `rdf.cmp-<op>`, `Guard.valueCompare_denote` and `checkQueryOver_sound_with`.

- status:: archived

## add-datatype-countermodels

O1c: countermodels over recognized datatypes, so that REFUTED can be stated over a chosen `ds`. Ontology and verification track, proposed on 2026-12-12; see `docs/ROADMAP.md` §8.

Capabilities `countermodels` and `certificate-check`. Depends on [[changes#add-datatype-rules]], [[changes#add-triple-term-sorts]] and [[changes#add-rdfs-decision-procedure]].

Implemented on `feat/add-datatype-countermodels`: the value kinds and `kindOfLitOver`, `WellFormedOver ds` (with `WellFormed := WellFormedOver []`), `dinterpOver`, `checkCountermodelOver` with its soundness and consistency theorems, `findCountermodelOver` on normalized graphs, the `datatypes` field of the countermodel JSON, countermodels with `leanrdf-check --datatypes`, and the suite runner over each test's `ds`.

- status:: archived

## add-list-rule-expansion

O2: OWL 2 RL and EL rules with `rdf:List` premises expanded per list length occurring in the data, from templates whose every instance is proven sound. Ontology and verification track, proposed on 2026-12-12; see `docs/ROADMAP.md` §8.

Capabilities `owl-rl`, `owl-el`, `certificate-check` and `elpi-bridge`.

- status:: archived

## complete-owl-conditions

O3: the OWL 2 RDF-Based conditions transcribed in full as `OWLCondsFull`, with both directions of every iff, and `OWLCondsFull.toOWLConds`. Ontology and verification track, proposed on 2026-12-12; see `docs/ROADMAP.md` §8.

Capabilities `owl-rl` and `certificate-check`.

- status:: archived

## add-shacl-recursion

O4: recursive shapes graphs validated under a well-founded fixpoint semantics, with a second proven validator; the tree validator and its theorems stay. Ontology and verification track, proposed on 2026-12-12; see `docs/ROADMAP.md` §8.

Capabilities `shacl-core` and `write-gate`. `readSchema`, `Typing` and `validateSchema` with `validateSchema_conforms`, `validateSchema_sound` and `validateSchema_undetermined`; the gate validates against a `Schema`. See [[decisions#Recursive shapes by the well-founded violation fixpoint]].

- status:: archived

## add-triple-term-sorts

O5: countermodel presentations key triple-term sorts by the sorts of their components. Ontology and verification track, proposed on 2026-12-12; see `docs/ROADMAP.md` §8.

Capabilities `countermodels`.

- status:: archived

## tighten-lexical-checks

O6: well-typed strings become part of `DInterp`, so the RDFS clash theorem loses its assumption; RFC 3987 IRIs and BCP 47 language tags. Ontology and verification track, proposed on 2026-12-12; see `docs/ROADMAP.md` §8.

Capabilities `rdf-semantics`, `inconsistency`, `countermodels`, `rdf-core`, `ntriples` and `turtle`.

- status:: archived

## add-rdfs-decision-procedure

V1: `leanrdf-decide`, a decision procedure for simple, RDF and RDFS entailment that is never UNKNOWN on a stated fragment. Ontology and verification track, proposed on 2026-12-12; see `docs/ROADMAP.md` §8.

Capabilities `entailment-decision`.

- status:: archived

## shrink-trusted-base

V2: a kernel-checkable path for small certificates and the CertifyingDatalog cross-check of the certificate corpus in CI. Ontology and verification track, proposed on 2026-12-12; see `docs/ROADMAP.md` §8.

Capabilities `kernel-check`, `certificates` and `certificate-check`. Implemented on `feat/shrink-trusted-base`: `LeanRDF.Cert.Kernel`, `checkRegimeK`, `--emit-lean` with nine kernel replays in `check/CheckTests/Kernel/`, `scripts/native_decide.py`, the full Datalog export and the `datalog` CI job. It closes the simplification *Proposition rules are not exported to Datalog*.

- status:: archived

## prove-rdfc-canonicity

V3: RDFC-1.0 canonicity proven for datasets whose first-degree hashes are distinct. Ontology and verification track, proposed on 2026-12-12; see `docs/ROADMAP.md` §8.

Capabilities `rdf-canonicalization`. Steps 2 to 4 of §4.4.3 became pure functions with byte-identical output; `canonicalNQuadsWith_iso`, `Dataset.digest_iso` and `Graph.digest_iso` hold for isomorphic datasets in the fragment, which `firstDegreeDistinct` decides (33 of 64 W3C evaluation tests).

- status:: archived

## add-trust-manifest

V4 (part of roadmap F12): a machine-readable trust-base manifest generated in CI from the axioms of every main theorem. Ontology and verification track, proposed on 2026-12-12; see `docs/ROADMAP.md` §8.

Capabilities `trust-manifest`. Implemented on `feat/add-trust-manifest`: the package `trust/` (`leanrdf-trust manifest` and `comparator`), `trust/theorems.json` with 78 main theorems, the committed `trust/manifest.lock.json`, the library axiom check, the pin check and the `trust` CI job.

- status:: archived

## add-differential-testing

V5: seeded differential fuzzing of the parsers against oxilite, and certificate mutation testing for `leanrdf-check`. Ontology and verification track, proposed on 2026-12-12; see `docs/ROADMAP.md` §8.

Capabilities `differential-testing`; also changes `rdf-xml`, `turtle`, `sparql-syntax` and `certificate-check` for the seven LeanRDF bugs the fuzzer found. Depends on [[changes#add-rdf-xml]] and [[changes#complete-sparql-datasets]].

- status:: archived

## add-rdf-xml

V6a: an RDF/XML reader in the core on its own XML reader, checked on the W3C RDF/XML suites; the W3C SPARQL skip list becomes empty. Ontology and verification track, proposed on 2026-12-12; see `docs/ROADMAP.md` §8.

Capabilities `rdf-xml` and `sparql-syntax`.

- status:: archived

## complete-sparql-datasets

V6b: SPARQL `FROM` and `FROM NAMED` with a proven query dataset, loaded from the store or from files; every W3C evaluation test compared with oxilite. Ontology and verification track, proposed on 2026-12-12; see `docs/ROADMAP.md` §8.

Capabilities `sparql-algebra` and `sparql-syntax`. Depends on [[changes#add-rdf-xml]].

- status:: archived

## perf-10x

Performance and robustness work on branch `perf/10x`, from four streams merged on 2026-11-25: Elpi search, trusted core, proven engines, robust I/O. Only Lean and Elpi code.

Every main theorem keeps its statement and pinned axioms, and every golden is unchanged. Done without an OpenSpec change. The bench is `scripts/bench/bench.py`.

See [[decisions#Lean-driven rounds over interned terms]], [[decisions#Fast trusted code proven equal to its specification]] and [[decisions#Bounded input and bounded echo]]. Branch `perf/fix-paths` then made constant-endpoint `p+` and `p*` searches: see [[decisions#Property paths searched from a constant endpoint]].

On 2026-11-26 `perf/fix-paths` and then `perf/fix-closure` were merged into `perf/10x` with `--no-ff`: see [[decisions#The two audited fixes merged unchanged]].

- status:: applied

## fix-closure

Transitive rules out of Elpi's joins past a threshold, on branch `perf/fix-closure` from `perf/10x`: long `subClassOf` and `subPropertyOf` chains and cycles no longer exhaust the search budget.

A query pair with both ends blank is derived from the values the other query triples allow, so its verdicts match c41e68d. Only untrusted search changed. Reproducers are `scripts/bench/gen.py scchain|sccycle|spchain|trpchain|sachain|elchain`.

See [[decisions#Transitive rules in Lean past a threshold]].

- status:: applied

## fix-rdf12-dirlang-sparql

PR #1: SPARQL string functions and `GROUP_CONCAT` accept `rdf:dirLangString` literals and keep their tag and direction, and the query parser reads `LANG_DIR`.

The N-Triples serializer and Turtle parser reject subtags longer than eight characters. Done without an OpenSpec change.

Capabilities `sparql-algebra`, `sparql-syntax`, `ntriples` and `turtle`. Depends on [[changes#add-rdf12-syntax]]. Listed in `CHANGELOG.md` with [[changes#perf-10x]].

- status:: applied

## lean-module-system

PR #7, closing issue #6, by Nicolas Rouquette: every file of `LeanRDF`, `LeanRDFOwl` and `LeanRDFShacl` is a Lean module, and CI also builds every package on Lean 4.36.0. Release v0.6.1.

Done without an OpenSpec change. See [[decisions#Core, OWL and SHACL libraries are Lean modules]]. Listed in `CHANGELOG.md` under 0.6.1.

- status:: applied

## fix-rdfc-lazy-permutations

PR #8, by Nicolas Rouquette: RDFC-1.0 reads the orders of a hash group one at a time, so it reaches its work limit before it runs out of memory. Labels and digests are unchanged. Release v0.6.1.

Done without an OpenSpec change. Merged before #7, which carries the same commits; see [[decisions#RDFC orders of a hash group read one at a time]].

- status:: applied

## add-skolemization

PR #9, by Nicolas Rouquette: `skolemize` and `unskolemize` by the well-known `genid` path, with round-trip and groundness theorems. Release v0.6.1.

Capability `datasets`, requirement *Skolemization*, added without a change folder. Depends on [[changes#lean-module-system]]. See [[decisions#Skolemization by the well-known path]].

- status:: applied


## add-owl-property-chains

PR #11, by Nicolas Rouquette: `prp-spo2` of OWL 2 RL as `prp-spo2-2` and `prp-spo2-3`, each proven sound against `OWLConds.propertyChain`. Release v0.7.0.

Capability `owl-rl`, requirement *Property chains*, added without a change folder. See [[decisions#Property chains as one rule per length]].

- status:: applied

## owl-expose-rules

PR #10, by Nicolas Rouquette: the rule files of `leanrdf-owl` are exposed and their pattern helpers public in `LeanRDF.Owl.Build`, so that packages outside LeanRDF can prove a rule is in a rule set and use it in `Derives`. Release v0.7.0.

Done without an OpenSpec change. Depends on [[changes#add-owl-property-chains]] and [[changes#lean-module-system]]. See [[decisions#Core, OWL and SHACL libraries are Lean modules]].

- status:: applied

## add-mcp-server

F3, its MCP half: `leanrdf-mcp`, an MCP server over stdio whose tools are LeanRDF's command lines, each result the command line's JSON verdict.

Capabilities `mcp-server`, `shacl-core` and `sparql-syntax` (`--json` for `leanrdf-shacl` and `leanrdf-sparql`), and `release` (the package list). Depends on [[changes#add-policy-decisions]]. Implemented on `feat/add-mcp-server`: the package `mcp/` (`leanrdf-mcp`), `examples/mcp/`, and the CI job `mcp`. See [[decisions#The MCP server passes verdicts through]], [[decisions#Only input errors are tool errors]], [[decisions#JSON verdicts for SHACL and SPARQL]] and [[simplifications#No classify tool]].

- status:: archived

## add-distribution

F13: LeanRDF's checkers and MCP server without a Lean toolchain: release tarballs for Linux x86_64 and macOS arm64, a container image, and Python and TypeScript wrappers over the `--json` command lines.

Capability `distribution`. Depends on [[changes#add-mcp-server]]. Implemented on `feat/add-distribution`: `scripts/dist.sh`, `scripts/dist-smoke.sh`, `.github/workflows/release.yaml`, `Dockerfile`, `wrappers/python/`, `wrappers/typescript/`, and the CI job `dist`. See [[decisions#Release the checkers, not the Elpi tools]], [[decisions#Statically linked executables in a tarball]], [[decisions#Publish only on a tag push]], [[decisions#A container image without an entrypoint]], [[decisions#Wrappers spawn the command lines]] and [[simplifications#No Windows builds]].

- status:: archived

## add-domain-rules

F14: domain rules as declared axioms. Users write Horn rules in an N3 subset, and every verdict that uses them is a theorem `g ∪ R ⊨ q` with `R` named in the envelope.

Capability `domain-rules`, with changes to `certificate-check`, `entailment-decision`, `policy-decisions`, `mcp-server` and `distribution`. Depends on [[changes#add-policy-decisions]], [[changes#add-mcp-server]] and [[changes#add-distribution]]. Implemented on `feat/add-domain-rules`: entailment under domain rules and its checkers in `LeanRDF/` and `check/`, `--axioms` for `leanrdf-check`, `leanrdf-decide`, `leanrdf-policy decide` and `leanrdf-datalog`, the `axioms` argument of the MCP tools and the wrappers, and `examples/domain-rules/`. See [[decisions#Domain rules are trusted axioms]], [[decisions#N3 subset for domain rules]], [[decisions#Countermodels check domain rules over sorts]] and [[simplifications#An N3 subset for domain rules]].

- status:: archived

## add-sparql-entailment

F10: SPARQL under entailment regimes. The proven evaluator runs over the certified closure of `leanrdf-decide` under RDF, RDFS and domain rules, and each answer says whether it is complete for the regime.

Capability `sparql-entailment`, with changes to `sparql-syntax`, `mcp-server` and `distribution`. Depends on [[changes#add-domain-rules]]. Implemented on `feat/add-sparql-entailment`: the closure and its theorems in `sparql/LeanRDFSparql/Entail/`, `--regime` and `--axioms` for `leanrdf-sparql query`, the `regime` and `axioms` arguments of the MCP tool `query` and the wrappers, and `examples/sparql-entailment/`. See [[decisions#SPARQL under a regime runs over the decide closure]], [[decisions#Completeness of a regime query is decided per answer]], [[decisions#Regime queries live in a second library of leanrdf-sparql]] and [[simplifications#No OWL 2 RL regime for SPARQL]].

- status:: archived

## add-assurance-pack

F12: the assurance pack. Each release carries `leanrdf-VERSION-assurance.tar.gz`, which packages the evidence of the release so that a third party can read and check it without building.

It holds the trust-base manifest, the simplifications with their impact, the W3C report, release digests, provenance and reproducibility instructions, and an engineering mapping to EU AI Act Art. 12 and 15 and ISO/IEC 42001.

Capability `assurance-pack`. Depends on [[changes#add-trust-manifest]] and [[changes#add-distribution]]. Implemented on `feat/add-assurance-pack`: `scripts/assurance.py` with its templates and tests, a step in the release workflow's Linux leg, a dry-run pack in the `trust` CI job, and `check_assurance_pack` in the release contract. See [[decisions#The assurance pack reads what the build already checks]], [[decisions#The assurance pack travels with the tarballs]], [[decisions#The compliance mapping points to evidence only]] and [[simplifications#Release tarballs are not bit-reproducible]].

- status:: archived

## add-faithful-explanations

F16: minimal certificates and faithful explanations, and the MCP tool `explain` that F3 left out. Explanations are read off certificates the verified checker accepted, never written beside them.

Capabilities `certificates`, `certificate-check`, `entailment-decision`, `mcp-server` and `distribution`. Depends on [[changes#add-domain-rules]] and [[changes#add-mcp-server]]. Implemented on `feat/add-faithful-explanations`: `LeanRDF/Cert/Minimize.lean` and `Explain.lean`, `--minimize`, `--out` and `--explain` for `leanrdf-check`, `--explain` for `leanrdf-decide`, the MCP tool `explain`, the wrappers' `explain`, and `examples/explanations/`. See [[decisions#Minimization by backward reachability]], [[decisions#Explanations are read off accepted certificates]], [[decisions#Refutations are explained by the model]], [[simplifications#Reachability-minimal certificates only]], [[simplifications#Refutations explained by ground query triples only]] and [[simplifications#No classify tool]].

- status:: proposed

