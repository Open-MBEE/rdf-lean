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

F7: certificates whose facts cite statement records, checked in a view of a statement graph, with retraction impact. Release v0.7.0.

Capabilities `certified-memory` and `release`. Depends on [[changes#add-write-gate]].

- status:: proposed

## add-policy-decisions

F9: a minimal policy vocabulary and certified PERMIT, DENY and NOT DECIDED decisions for an agent's tool calls. Release v0.8.0.

Capabilities `policy-decisions` and `release`. Depends on [[changes#add-proof-carrying-memory]].

- status:: proposed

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

