## Context

- Parse entry points: `NTriples.parse` (to `Graph`), `NQuads.parse`, `Turtle.parse` (`parseTriples`, `parseTriG`), `TriG.parse` (to `Dataset`), `RdfXml.parse` (`parseTriples`, from `add-rdf-xml`), and `parseQuery` in `sparql/LeanRDFSparql/Parser.lean`, which reads `FROM` and `FROM NAMED` (answered over `queryDataset` since `complete-sparql-datasets`). Each takes `maxDepth`, by default `NTriples.defaultMaxTermDepth = 1024` ([[decisions#Bounded input and bounded echo]]). None has a proof ([[decisions#Recursive-descent N-Triples parser]]).
- Serializers: `Graph.toNTriples`, `Dataset.toNQuads`. Canonical form: `canonicalNQuads` (RDFC-1.0, `LeanRDF/Canon/Rdfc.lean`), with `canonical_iso` proving the output isomorphic to the input. Canonicity itself is tested, not proven ([[simplifications#Canonicity is tested, not proven]]).
- `leanrdf-check` runs in process through `LeanRDF.Check.Cli.run : List String → IO (UInt32 × String)`. Its exit codes are 0 proven, 1 unknown, 2 rejected, 3 input error, 4 inconsistent, 5 refuted.
- `check/CheckTests/Robust.lean` already uses a linear congruential generator with a fixed seed, for UTF-8 only.
- oxilite's command line (`crates/oxilite-cli/src/main.rs` in the oxilite repository) has `load --location DB --file F [--format FMT]`, `query --location DB --query Q --results-format tsv|json|…`, and the `load` flag `--no-system-graphs`, which `scripts/SparqlDiff.lean` passes. It has no `dump` or `convert` command. It parses with `oxrdfio` 0.2 and `spargebra` 0.4 with the RDF 1.2 and SPARQL 1.2 features.
- oxilite is not installed in CI today. The oxilite fixtures are recorded with `scripts/oxilite-fixtures.sh` and replayed by `lake test`.

## Goals / Non-Goals

**Goals:**
- Find parser and reader bugs that no fixed test covers, and keep each one as a regression test.
- Every run is reproducible from its seed, case by case.
- A bounded, deterministic cost on every push, with no Rust toolchain in the main CI.

**Non-Goals:**
- Proving the parsers. That is a larger change.
- Fuzzing the proven parts (the checkers, the SPARQL evaluator, the SHACL validator) for soundness. Their soundness is a theorem. The certificate mutation tests target the unproven parts: the JSON reader, the envelope, the command line.
- Coverage-guided fuzzing (AFL, libFuzzer). Lean has no instrumentation for it.

## Decisions

### SplitMix64 with per-case seeds

`LeanRDFFuzz.Rng` implements SplitMix64 over `UInt64`. Case `k` of a run with seed `s` starts from the state `mix(s + k · 0x9E3779B97F4A7C15)`, and draws everything from it. A failure report prints `seed`, `case`, the format and the generator version.

- **Alternative rejected:** `IO.rand` or `stdNext`. `IO.rand` is not seeded per case, and `StdGen`'s algorithm is not promised stable across Lean versions.
- **Alternative rejected:** one stream for the whole run. Case 4,000 would then need cases 0 to 3,999 to be generated first.
- **Reason:** SplitMix64 is a fixed, published algorithm in a few lines, and gives the same output on every platform. `--case K` reruns one case.

### Canonical N-Quads as the comparison

Two parses agree when the RDFC-1.0 canonical N-Quads of their datasets are equal strings. LeanRDF's dataset is canonicalized directly. oxilite's quads are read from its SPARQL 1.2 JSON results with `Answer.ofJson` (triple terms and base directions included), built into a `Dataset`, and canonicalized by the same code. The first draft read TSV with `NTriples.parseTerm`; task 1.2 found that oxilite writes numeric literals in TSV in Turtle's short form (`01`, also inside triple terms), which no N-Triples term parser reads.

- **Alternative rejected:** compare sorted N-Quads text. Blank-node labels differ between engines.
- **Alternative rejected:** a graph isomorphism search. It is exponential in the worst case, and RDFC already exists.
- **Reason:** follows [[decisions#Digests over RDFC-1.0 canonical N-Quads]]. Equal canonical forms imply isomorphic datasets, by `canonical_iso` on both sides. Unequal forms of isomorphic datasets would be an RDFC canonicity bug, which is itself worth reporting. Reading oxilite's terms uses LeanRDF's own term parser; that parser is the best-tested one (W3C N-Triples suite), and a bug in it shows up as a disagreement, not as a silent pass.

### oxilite through its command line

For each document case, the fuzzer:
1. creates a fresh store in a temporary directory;
2. runs `oxilite load --location DB --no-system-graphs --file case.<ext>`;
3. runs `oxilite query --location DB --no-system-graphs --results-format json` with `SELECT ?s ?p ?o ?g WHERE { { ?s ?p ?o } UNION { GRAPH ?g { ?s ?p ?o } } }`, which returns every quad of the default graph and of every named graph, with its graph.

A load error counts as a rejection. Generated documents use absolute IRIs or declare `@base`, because the base of a loaded file is not set from the command line. For SPARQL, `oxilite query` runs on an empty store; an error whose message comes from the parser counts as a rejection, any other error is reported as `oxilite-error` and not compared.

- **Alternative rejected:** link Oxigraph's parsers into a Rust test harness. LeanRDF would gain a Rust build, and the comparison would be with Oxigraph, not with oxilite.
- **Reason:** [[decisions#LeanRDF is the proof layer for oxilite]] says LeanRDF talks to oxilite only through its command line and tools. `scripts/SparqlDiff.lean` already does this. The flags are recorded as the new constraint *oxilite command line*.

### What counts as a failure

| Oracle | Failure |
|---|---|
| any LeanRDF parse | an uncaught exception; a case slower than 5 s; a parse error without a line and column |
| self-consistency | a parsed dataset, serialized with `Dataset.toNQuads` and parsed with `NQuads.parse`, has a different `toList` |
| oxilite, documents | one engine accepts and the other rejects; both accept with different canonical N-Quads |
| oxilite, SPARQL | acceptance differs; both accept a `SELECT` in the fragment and the answers differ as multisets up to blank-node renaming |
| generated certificate | `leanrdf-check` does not exit 0 |
| structural mutant | `leanrdf-check` does not exit 2, or exits 3 for a mutant that is well-formed JSON |
| byte mutant of a query certificate | exit not in {0, 2, 3}; a case slower than 5 s; output over 64 KiB; exit 0 while the strict JSON oracle rejects the bytes; exit 0 while the in-process `checkQuery` on `Certificate.parse` of the bytes does not accept |

A disagreement with oxilite fails the run unless `fuzz/known-differences.tsv` classifies it: by the SHA-256 of its minimized case, or by a row `lean:TEXT` or `oxilite:TEXT` that matches every disagreement whose LeanRDF or oxilite outcome (message or canonical N-Quads) contains `TEXT` (see Amendments), with a class: `leanrdf-bug` (to be fixed, and then removed), `oxilite-difference` or `spec-ambiguity`, and a note. These are the classes of `sparql/diff-report.md`.

- **Reason:** each row names a property LeanRDF claims somewhere: well-formed output, round-trip stability ([[openspec:ntriples#Round-trip stability]]), bounded input and echo, exit codes. A difference with oxilite is not by itself a LeanRDF bug, so it is classified, never ignored.

### Must-reject mutants by construction

Structural mutants are built so that the checker must reject them, whatever the certificate:
- a `fact` node whose conclusion uses an IRI under `urn:leanrdf-fuzz:` (not in the graph);
- a premise id greater than or equal to the node's own id;
- a rule name not in any rule list;
- a goal id equal to the number of nodes;
- a rule node whose conclusion is replaced by a triple with a fresh `urn:leanrdf-fuzz:` IRI; no rule head can produce it, since its premises do not contain that IRI and no rule constant is that IRI;
- an envelope whose `graph` digest has one hex digit changed.

- **Alternative rejected:** random field changes with an oracle that recomputes acceptance. The oracle would be the checker itself.
- **Reason:** the expected verdict is known without running a checker, so the test checks `leanrdf-check` and not a copy of it.

### A strict JSON parser as the reader's oracle

When a byte mutant is accepted, the fuzzer runs `python3 -I -c` with `json.loads`, configured to reject `NaN`, `Infinity` and duplicate keys, on the same bytes. If Python rejects them, `leanrdf-check` accepted input that is not RFC 8259 JSON, which is a failure.

- **Alternative rejected:** a second JSON parser in Lean. It would share Lean's string handling.
- **Reason:** an independent, widely used parser. Python 3 is already on the CI image (`scripts/check_release.py`). It runs only for accepted byte mutants, which are few.

### oxilite weekly, the rest on every push

- `fuzz` job (every push and pull request, in `ci.yaml`): `lake test` in `fuzz/`. It replays `fuzz/corpus/`, runs 1,000 self-consistency cases per document format and 2,000 certificate cases (generated, structural and byte mutants), all with seed `0x1EAF`. `timeout-minutes: 15`. The counts are fixed, so the work is the same on every run.
- `fuzz-oxilite.yaml` (weekly schedule and `workflow_dispatch`): installs Rust, builds `oxilite-cli` at `fuzz/OXILITE_REV` with a cargo cache, runs `scripts/fuzz.sh` with 500 cases per format (N-Triples, N-Quads, Turtle, TriG, SPARQL) and seed `YYYYWW` of the run date, `timeout-minutes: 60`. It uploads the report and the minimized cases, and is not a required check.

- **Alternative rejected:** oxilite in every pull request. Building it adds a Rust toolchain and minutes to each run, and a change in oxilite could block LeanRDF's pull requests.
- **Alternative rejected:** a time budget ("fuzz for 10 minutes"). The number of cases would depend on the machine, so a run could not be repeated.
- **Reason:** the main CI stays Lean-only and deterministic, as with the recorded oxilite fixtures. New seeds each week find new cases. A case found by the weekly run is added to the corpus and from then on runs on every push.

### Minimization

A failing case is shrunk with delta debugging: remove statements, then tokens, then characters, keeping the failure of the same oracle with the same outcome pair. The minimized case, its seed and case number, the oracle and each engine's outcome are written to `fuzz/corpus/<format>/<sha256>.{ext,json}`. Replay compares LeanRDF's outcome with the recorded one, and needs no oxilite.

- **Reason:** short cases are easier to classify, and the SHA-256 of a minimized case is a stable key for `known-differences.tsv`.

### A fuzz package

The fuzzer is a new Lake package, `fuzz/` (`leanrdf-fuzz`), requiring `leanrdf`, `leanrdf-sparql` and `leanrdf-check` by path.

- **Alternative rejected:** tests inside `check/` and `sparql/`. `check/` would then require SPARQL, and the trusted tool would carry fuzzing code.
- **Reason:** follows [[decisions#Layers as packages in one repository]]. Nothing in a trusted tool changes.

## Constraints

- [[constraints#RDF 1.2 N-Triples grammar]], [[constraints#RDF 1.2 N-Quads grammar]], [[constraints#Turtle 1.2 grammar]] and [[constraints#TriG 1.2 grammar]] bind the generators: a generated valid document follows them, and a disagreement is classified against them.
- [[constraints#SPARQL grammar]] binds the query generator and the classification of SPARQL disagreements.
- [[constraints#RDFC-1.0]] binds the comparison.
- New: *oxilite command line*. `load --location --file [--format] [--no-system-graphs]`, `query --location --query --results-format`, as of the commit in `fuzz/OXILITE_REV`. It constrains [[openspec:differential-testing#Document differential against oxilite]] and [[openspec:differential-testing#SPARQL differential against oxilite]].
- RFC 8259 (JSON) binds [[openspec:differential-testing#Reader strictness]].

## Risks / Trade-offs

- **Noise from oxilite differences.** Oxigraph-family parsers may differ from LeanRDF on IRI checks or literal normalization, and the fuzzer would find the same difference in many forms. → Classified differences are keyed by minimized case; the generator takes `--exclude <production>` to leave out a construct whose difference is classified, and the exclusions are listed in the report.
- **oxilite may normalize what it stores.** A store on SQLite may canonicalize literals or drop duplicate quads in ways a parser does not. → Such a difference is classified `oxilite-difference` with the reason, not counted as a parser bug.
- **No per-case preemption.** Pure Lean code cannot be interrupted, so a hang ends only at the job timeout. → The fuzzer prints each case's seed and number before running it, so the last line of a timed-out job names the case.
- **The SPARQL rejection test reads error text.** oxilite's parse errors are recognised by their message. → The recognised prefixes are in `LeanRDFFuzz/Oxilite.lean`, with a test on recorded messages; unrecognised errors are reported, not compared.
- **Generators find what they can generate.** → Mutation of the W3C files adds inputs the grammar would not produce, and the weights are reviewed when a bug class is found.

## Amendments made during implementation

The change was written before V6a (RDF/XML) and V6b (`FROM`, `FROM NAMED`) and before O6's stricter RFC 3987 and BCP 47 checks; roadmap §8 asks V5 to cover them.

- **RDF/XML and `FROM` generators.** `--format rdf` generates RDF/XML (typed nodes, nesting, `rdf:parseType` Resource, Literal, Collection and Triple, `rdf:ID`, `rdf:li`, `xml:lang`, `its:dir`, `rdf:version`) and runs the same oracles as the other document formats; generated queries may carry `FROM` and `FROM NAMED` naming graphs of the generated dataset. Generated documents keep to O6's checks except in the productions `iri-edge` and `lang-edge`.
- **The SPARQL comparison is JSON, over one store.** Task 1.2 found that `oxilite query` writes numbers in TSV in Turtle short form, so the oracle reads `--results-format json`; and that `--no-system-graphs` must be passed to `query` as well as `load`. A query runs on a store loaded with the case's dataset, not an empty one.
- **The answer comparison moved to `sparql/LeanRDFSparql/Compare.lean`**, not into `LeanRDFFuzz` (task 3.3): `SparqlTests` uses it too, and `sparql/` cannot require `fuzz/` without a cycle. `scripts/SparqlDiff.lean` and `LeanRDFFuzz` import it.
- **Classes of differences.** One oxilite difference recurs in many minimized forms (for example quick-xml reading attributes without white space between them), so a row of `known-differences.tsv` may key a class of differences by a text of one engine's outcome (`lean:TEXT`, `oxilite:TEXT`) as well as by a SHA-256; format `*` matches every format. Minimization keeps the kind of both engines' messages, so that it does not wander to another difference.
- **Recorded oxilite outcomes.** `--record FILE` saves every oxilite call keyed by the SHA-256 of its kind and input, and `--replay-oxilite FILE` answers from that table, so the oxilite scenarios run in `lake test` without oxilite. `leanrdf-fuzz record` records the fixtures under `FuzzTests/data/fixtures/`; `scripts/fuzz.sh OXILITE --record` runs it.
- **Panics fail the run.** `leanrdf-fuzz` runs itself again with `LEAN_ABORT_ON_PANIC=1`, so that a panic in a parser (which Lean otherwise prints and goes on from) ends the run with a non-zero status; the last case printed names the input.
- **LeanRDF bugs found and fixed** (each with a regression test and a corpus case):
  1. RDF/XML: an IRI formed from a namespace name and a local name was not checked against RFC 3987 (`xmlns:rdf="p: "`), so `Dataset.toNQuads` wrote an unreadable IRI (self-consistency).
  2. SPARQL: `LIMIT` and `OFFSET` without an integer panicked in `toNat!` and were read as 0.
  3. Certificates: a query certificate whose goal names no node was accepted (exit 0); `leanrdf-check` now rejects it with exit 2 and the reason `goal N is not a node`. The spec gains the scenario *A goal that is not a node is rejected*.
  4. Turtle, TriG, RDF/XML and SPARQL: a relative reference whose first segment has a colon (`<1:>`, `<1http://e/>`) was resolved against the base, which hid the colon; `Rfc3987.checkRefScheme` now rejects it (RFC 3987 `ipath-noscheme`).
  5. SPARQL: an IRI in a query was not checked against RFC 3987 (`<http:]//e/b>`); it is now, as in Turtle.
  6. XML reader: the XML declaration was skipped up to `?>`, so `<?xml version="1.0"|?>` was read; it now follows production [23].
  7. SPARQL: two triple patterns without a `.` between them (`{ ?a <p:b> ?c ?d <p:b> ?e }`, also in a `CONSTRUCT` template) were read; productions [55] and [74] ask for the `.`.
  8. SPARQL: a keyword had to end at a word boundary, so `FROMNAMED<g>` was rejected (the weekly run of seed 202651, rq case 1532). Terminals are read by the longest match (§19.8, note 3), and no terminal is `FROMNAMED`, so it is `FROM NAMED`; `kwAhead` now yields only to a prefixed name or a longer keyword. This breaks [[openspec:sparql-syntax#SPARQL parsing]], which gains the scenario *Keywords by the longest match*.
- **tg.md edges to unarchived requirements.** `tg check` does not resolve `[[openspec:differential-testing#...]]` from `tg.md/` until the change is archived, so the `constrains` edges of task 8.2 point at the decisions that realize those requirements, with a `note` naming the requirement.

## Open Questions

Answered during implementation:


- Does `oxilite query` return quads of named graphs from a pattern over `GRAPH ?g` and the default graph together, under its default dataset settings? Yes, with `--no-system-graphs` on `query`: the `UNION` query of step 3 returns the default graph's triples unbound in `?g` and every named graph's quads with their graph.
- Which oxilite commit to pin first? The latest release, oxilite 0.10.0 at `34138d395aa2019a59555f005d49dcf47a6f3180`, written to `fuzz/OXILITE_REV`.
