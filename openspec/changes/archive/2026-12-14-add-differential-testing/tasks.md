## 1. Package and oxilite interface

- [x] 1.1 `fuzz/lakefile.lean` (`leanrdf-fuzz`, the current version; requires `leanrdf` from `..`, `leanrdf-sparql` from `../sparql`, `leanrdf-check` from `../check`; lib `LeanRDFFuzz`, tests `FuzzTests`, `lean_exe leanrdf-fuzz`, `testDriver`), `lean-toolchain`, `lake-manifest.json`; add `fuzz/` to `scripts/toolchain.sh`
- [x] 1.2 Check by hand, on the pinned oxilite commit, the `load` and `query` flags and whether one query returns default-graph and named-graph quads with their graph; write `fuzz/OXILITE_REV`; record the constraint *oxilite command line*
- [x] 1.3 `LeanRDFFuzz/Oxilite.lean`: run `load` and `query` in a temporary store, read the quads as SPARQL JSON results (TSV writes numbers in Turtle short form; see design, Amendments), recognise parse errors by message prefix (with a test on recorded messages)

## 2. Generation

- [x] 2.1 `LeanRDFFuzz/Rng.lean`: SplitMix64 and per-case seeds; annotate with `@tg: implements:: [[openspec:differential-testing#Seeded generation]]`
- [x] 2.2 `LeanRDFFuzz/Gen/Rdf.lean`: weighted grammar generators for N-Triples, N-Quads, Turtle, TriG and RDF/XML (RDF 1.2 triple terms, reifiers, annotations, directional language tags, escapes, collections), with `--exclude`
- [x] 2.3 `LeanRDFFuzz/Gen/Sparql.lean`: queries in the evaluator's fragment, with `FROM` and `FROM NAMED`, and small datasets to run them on
- [x] 2.4 `LeanRDFFuzz/Mutate.lean`: byte, token and line mutators over the W3C files under `Tests/data/` and `sparql/SparqlTests/data/`, and over recorded certificates

## 3. Oracles

- [x] 3.1 `LeanRDFFuzz/Oracle.lean`: self-consistency through `Dataset.toNQuads` and `NQuads.parse`, the 5-second case limit, positioned errors; annotate `[[openspec:differential-testing#Parser self-consistency]]`
- [x] 3.2 The document oracle with `canonicalNQuads` on both sides and `known-differences.tsv`; annotate `[[openspec:differential-testing#Document differential against oxilite]]`
- [x] 3.3 The SPARQL oracle, reusing the answer comparison of `scripts/SparqlDiff.lean` (moved into `sparql/LeanRDFSparql/Compare.lean`, imported by the script, `SparqlTests` and `LeanRDFFuzz`; see design, Amendments); annotate `[[openspec:differential-testing#SPARQL differential against oxilite]]`
- [x] 3.4 `LeanRDFFuzz/Gen/Cert.lean`: template graphs and their certificates, the six structural mutants; run through `LeanRDF.Check.Cli.run`; annotate `[[openspec:differential-testing#Certificate mutation]]`
- [x] 3.5 Byte mutants with the exit, time and output bounds, the `python3 -I` strict JSON oracle and the in-process `checkQuery` agreement; annotate `[[openspec:differential-testing#Reader strictness]]`

## 4. Minimization, corpus and command line

- [x] 4.1 `LeanRDFFuzz/Minimize.lean` (delta debugging by statements, tokens, characters) and `Corpus.lean` (write and replay `fuzz/corpus/`); annotate `[[openspec:differential-testing#Minimized regression corpus]]`
- [x] 4.2 `LeanRDFFuzz/Cli.lean`, `FuzzMain.lean` (`parsers`, `certs`, `replay` and the options), `scripts/fuzz.sh`; annotate `[[openspec:differential-testing#Fuzz command line]]`

## 5. Tests

- [x] 5.1 `FuzzTests/`: one test per scenario of `Seeded generation`, `Parser self-consistency`, `Certificate mutation`, `Reader strictness`, `Minimized regression corpus` and `Fuzz command line`, each with `@tg: verifies:: [[openspec:differential-testing#<Requirement>#<Scenario>]]` directly above it
- [x] 5.2 The scenarios of `Document differential against oxilite` and `SPARQL differential against oxilite` as replay tests over recorded oxilite outcomes in `FuzzTests/data/` (recorded with `scripts/fuzz.sh --record`), so they run without oxilite; annotate each scenario
- [x] 5.3 This change promises no theorem; no axiom pin is added. Check that `fuzz/` adds no `native_decide` and no `axiom`

## 6. CI

- [x] 6.1 The `fuzz` job in `.github/workflows/ci.yaml` (`lake-package-directory: fuzz`, `timeout-minutes: 15`); annotate the test driver with `@tg: implements:: [[openspec:differential-testing#Fuzzing CI budget]]` and `verifies` for `#The push job is deterministic`
- [x] 6.2 `.github/workflows/fuzz-oxilite.yaml` (weekly schedule, `workflow_dispatch`, Rust toolchain, cargo cache, `cargo install --git https://github.com/Volland/oxilite --rev $(cat fuzz/OXILITE_REV) oxilite-cli`, `scripts/fuzz.sh` with seed `YYYYWW`, `timeout-minutes: 60`, report and corpus upload); annotate `#The weekly run uploads its report` in `scripts/fuzz.sh`
- [x] 6.3 Run the weekly workflow once by hand; classify every disagreement, fix LeanRDF bugs under the requirement they break, and commit the minimized cases and `known-differences.tsv`. Dispatched on main as https://github.com/Volland/rdf-lean/actions/runs/49308805784 (seed 202651, 2000 cases per format): certificates 0 unclassified; parsers 13 unclassified, 439 classified. Twelve are oxilite differences, now in `known-differences.tsv`; one, `FROMNAMED` (rq case 1532), was a LeanRDF bug, fixed (design, Amendments, item 8). Rerun locally at `fuzz/OXILITE_REV` on seed 202651: the fix reached two more oxilite differences (rq cases 185 and 315, `GROUPBY`), classified; 0 unclassified, 451 classified. The 15 minimized cases are in `fuzz/corpus/`

## 7. Docs

- [x] 7.1 `site/content/docs/testing.md`: the oracles, the failure table, how to rerun a case, and how to classify a difference

## 8. tg.md

- [x] 8.1 Record the decisions *SplitMix64 with per-case seeds*, *Canonical N-Quads as the comparison*, *oxilite through its command line*, *What counts as a failure*, *Must-reject mutants by construction*, *Minimization*, *A strict JSON parser as the reader's oracle*, *oxilite weekly, the rest on every push* and *A fuzz package* in `tg.md/decisions.md`, with `- motivated_by::` edges to [[decisions#LeanRDF is the proof layer for oxilite]], [[decisions#Digests over RDFC-1.0 canonical N-Quads]], [[decisions#Recursive-descent N-Triples parser]], [[decisions#Bounded input and bounded echo]] and [[decisions#Layers as packages in one repository]], and `- introduced_by::` the change
- [x] 8.2 Add the constraint *oxilite command line* to `tg.md/constraints.md` (`source:` `crates/oxilite-cli/src/main.rs` at `fuzz/OXILITE_REV`), with `- constrains::` edges to [[openspec:differential-testing#Document differential against oxilite]] and [[openspec:differential-testing#SPARQL differential against oxilite]] `{strength: must}`; add `- constrains:: [[openspec:differential-testing#Document differential against oxilite]] {strength: must}` to [[constraints#RDFC-1.0]]
- [x] 8.3 No simplification is closed; update [[simplifications#Canonicity is tested, not proven]] to say that the fuzzer also exercises canonicity on generated datasets
- [x] 8.4 Add `differential-testing` to the `openspec:` frontmatter of `tg.md/decisions.md`; add `add-differential-testing` to `tg.md/changes.md`
- [x] 8.5 Run `tg check`, `tg ontology check` and `tg trace differential-testing --gaps`, and close every gap
