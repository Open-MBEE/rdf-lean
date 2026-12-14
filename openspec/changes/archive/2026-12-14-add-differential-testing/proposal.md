## Why

Every guarantee LeanRDF gives is about the graph the parser produced and the certificate the reader produced. Neither is proven. The N-Triples, N-Quads, Turtle and TriG parsers are hand-written recursive descent with `partial` loops ([[decisions#Recursive-descent N-Triples parser]]); the SPARQL parser is the same kind of code; the certificate reader is `Certificate.parse` over `Lean.Json`. They are tested on the W3C suites and on fixed files: the 37 files of `check/CheckTests/data/`, the recorded oxilite fixtures, and `check/CheckTests/Robust.lean`, which runs a seeded generator over 3,000 byte strings for the UTF-8 check only.

A parser bug moves the proof onto the wrong data. The theorem still holds, but for a graph the user did not write. A reader bug can make `leanrdf-check` crash, hang, or accept input that is not JSON. Fixed tests find the bugs someone thought of.

oxilite, the user's Oxigraph-compatible store, parses the same formats with Oxigraph's parsers (`oxrdfio` and `spargebra` with the `rdf-12` and `sparql-12` features). It is already the second engine of `scripts/sparql-diff.sh` and of the oxilite fixtures. This change adds a deterministic, seeded fuzzer that compares LeanRDF's parsers with oxilite's on generated and mutated documents, and a certificate mutation tester for `leanrdf-check` that needs no second engine.

## What Changes

- A new Lake package `fuzz/` (`leanrdf-fuzz`), requiring `leanrdf`, `leanrdf-sparql` and `leanrdf-check`. It is test tooling and not part of any trusted tool.
- A SplitMix64 generator (`LeanRDFFuzz.Rng`, new). Case `k` of seed `s` is generated from `SplitMix64(s, k)` alone, so any case can be rerun by itself.
- Generators for N-Triples, N-Quads, Turtle, TriG and SPARQL, from a grammar with weights. They cover RDF 1.2 triple terms, reifiers, annotations, directional language tags, long strings, escapes, collections and property paths. Mutators work over the W3C test files already in the repository.
- Three oracles for parsers:
  - **self-consistency**, with no second engine: a parsed document serialized as N-Quads and parsed again gives the same dataset;
  - **oxilite, documents:** oxilite loads the document and returns every quad; both sides are compared by RDFC-1.0 canonical N-Quads (`canonicalNQuads`); acceptance must agree;
  - **oxilite, SPARQL:** acceptance of the query must agree; for accepted `SELECT` queries in the evaluator's fragment, answers on a generated dataset are compared as in `scripts/SparqlDiff.lean`.
- Certificate mutation testing for `leanrdf-check`, through `Cli.run` in the same process:
  - generated certificates: small graphs from templates (subclass, subproperty, domain and range chains, reified triple terms), with the certificate the generator builds; each must be accepted;
  - structural mutants that must be rejected by construction: a fact not in the graph, a forward premise, an unknown rule, a goal that is not a node, a conclusion with a fresh IRI, a changed envelope digest;
  - byte mutants of recorded query certificates: they may be accepted only if a strict JSON parser accepts the bytes and the in-process `checkQuery` agrees.
- A failure is minimized, and stored in `fuzz/corpus/` with the outcome of each engine. `lake test` replays the corpus without oxilite.
- CI budget:
  - a `fuzz` job on every push and pull request, with no oxilite: corpus replay, 1,000 self-consistency cases per format and 2,000 certificate mutants, seed `0x1EAF`, at most 15 minutes;
  - a weekly workflow `fuzz-oxilite.yaml`: builds oxilite at the commit pinned in `fuzz/OXILITE_REV`, runs 500 cases per format with the seed of the ISO week, at most 60 minutes, and is not a required check.
- `scripts/fuzz.sh OXILITE [--seed S] [--cases N] [--format F] [--case K]` for local runs.

## Capabilities

### New Capabilities

- `differential-testing`: the seeded generator, the parser oracles (self-consistency, oxilite on documents, oxilite on SPARQL), certificate mutation testing and reader strictness, minimization and the regression corpus, the CI budget, and the command line.

### Modified Capabilities

None. The parsers and `leanrdf-check` keep their requirements. A bug the fuzzer finds is fixed under the requirement it breaks.

## Impact

**Roadmap:** Ontology/verification track, item V5. No dependency on other changes of the track. `add-rdf-xml` (V6a) adds RDF/XML and `complete-sparql-datasets` (V6b) adds `FROM`; once each lands, the generators can include it. `shrink-trusted-base` (V2) adds `datalog.tsv`; its certificates can be seeds for mutation once both land.

**Code:**
- new package `fuzz/` (`lakefile.lean`, `lean-toolchain`, `lake-manifest.json`, `LeanRDFFuzz/{Rng,Gen/Rdf,Gen/Sparql,Gen/Cert,Mutate,Oxilite,Oracle,Minimize,Corpus,Cli}.lean`, `FuzzMain.lean`, `FuzzTests/`, `corpus/`, `known-differences.tsv`, `OXILITE_REV`);
- `scripts/fuzz.sh`; `scripts/toolchain.sh` covers the new package;
- CI: the `fuzz` job in `ci.yaml`, and `.github/workflows/fuzz-oxilite.yaml`;
- docs: `site/content/docs/testing.md`.

**tg.md sections touched:**
- binding decisions: [[decisions#Recursive-descent N-Triples parser]], [[decisions#TriG on the Turtle statement parser]], [[decisions#LeanRDF is the proof layer for oxilite]], [[decisions#Digests over RDFC-1.0 canonical N-Quads]], [[decisions#Bounded input and bounded echo]], [[decisions#The envelope is untrusted metadata]], [[decisions#Elpi finds, Lean checks]], [[decisions#Layers as packages in one repository]];
- binding constraints: [[constraints#RDF 1.2 N-Triples grammar]], [[constraints#RDF 1.2 N-Quads grammar]], [[constraints#Turtle 1.2 grammar]], [[constraints#TriG 1.2 grammar]], [[constraints#SPARQL grammar]], [[constraints#RDFC-1.0]];
- related simplification, not changed: [[simplifications#Canonicity is tested, not proven]];
- new decisions: *SplitMix64 with per-case seeds*, *Canonical N-Quads as the comparison*, *oxilite through its command line*, *What counts as a failure*, *Must-reject mutants by construction*, *Minimization*, *A strict JSON parser as the reader's oracle*, *oxilite weekly, the rest on every push*, *A fuzz package*;
- new constraint: *oxilite command line*;
- `tg.md/changes.md` gains `add-differential-testing`.

**Requirements:**
- added: [[openspec:differential-testing#Seeded generation]], [[openspec:differential-testing#Parser self-consistency]], [[openspec:differential-testing#Document differential against oxilite]], [[openspec:differential-testing#SPARQL differential against oxilite]], [[openspec:differential-testing#Certificate mutation]], [[openspec:differential-testing#Reader strictness]], [[openspec:differential-testing#Minimized regression corpus]], [[openspec:differential-testing#Fuzzing CI budget]], [[openspec:differential-testing#Fuzz command line]];
- depends on: [[openspec:ntriples#Round-trip stability]], [[openspec:sparql-syntax#Differential run against oxilite]], [[openspec:certificate-check#Certificate corpus]], [[openspec:certificate-check#Envelope verification]].
