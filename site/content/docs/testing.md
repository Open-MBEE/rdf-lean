---
title: Testing and CI
order: 13
summary: What each package's test suite checks, the W3C suites, axiom guards, the trust-base manifest, recorded fixtures, the examples script and the CI jobs.
---
# Testing and CI

Tests in LeanRDF are mostly Lean code that must compile: `#guard` checks evaluated at build time, theorems about concrete data, and `#print axioms` guards. `lake test` builds a package's test library and runs its test driver. A failed check is a build error that names the file and line.

## Test suites

| Package | Driver | What it covers |
|---|---|---|
| `leanrdf` | `Tests` | terms, literals, graphs and isomorphism; N-Triples, Turtle, N-Quads and TriG parsing and writing; the W3C syntax and evaluation suites of all four; XSD values; regex; the semantics, the small model and countermodels; every RDFS rule on examples; certificates and tampered certificates; the guide snippets |
| `leanrdf-sparql` | `SparqlTests` | mappings and the algebra semantics; the evaluator against the semantics; the parser; the W3C SPARQL 1.1 query suite (syntax and evaluation); the guide examples |
| `leanrdf-owl` | `OwlTests` | the OWL model and countermodels; OWL 2 RL and EL certificates; rule counts; axiom guards |
| `leanrdf-shacl` | `shaclW3C` | shape reading and the semantics on scenarios; the oxilite comparison; axiom guards; the guide examples; then the W3C SHACL Core suite as compiled code |
| `leanrdf-statements` | `statementsTests` | every spec scenario; golden exports per view; tiramemsu's recorded `tm export --format sg-nt12` files, decoded and exported back byte for byte; the `leanrdf-sg` scenarios; the guide example; then, compiled, an exhaustive check over all 406,901 statement graphs of at most four records (kernel against brute force, quoting, `decode` against `toRDF`) |
| `leanrdf-elpi` | `BridgeTests` | Elpi encoding and decoding; saturation, including cycles; every RDFS rule through Elpi; end-to-end certificates; the demo; oxilite replay under RDFS and OWL; classification; the custom-rule example |

Scenario tests carry `@tg: verifies::` annotations that point to the OpenSpec scenario they prove, so `tg trace --gaps` reports any scenario that no test proves.

## The W3C suites

The suites are vendored under each package's test data, with their licences, and are read at build time through `input_dir`, so a change to the data rebuilds the tests.

| Suite | Result |
|---|---|
| RDF 1.1 N-Triples | 70 / 70 |
| RDF 1.1 Turtle | 313 / 313 |
| RDF 1.1 N-Quads, TriG | all pass |
| RDF 1.1 RDF/XML | 126 evaluation and 40 negative tests, empty skip list |
| RDF 1.2 RDF/XML | 29 evaluation and 2 negative tests, empty skip list |
| SPARQL 1.1 Query | 97 syntax and 267 evaluation tests pass, empty skip list |
| SHACL Core | 98 / 98, empty skip list |

A test on a skip list that starts passing fails the build, so a skip list cannot outlive its reason.

## Axiom guards

Each package has an `Axioms.lean` that runs `#print axioms` on its main theorems and compares the output with the expected list, usually `propext`, `Classical.choice` and `Quot.sound`. A proof that picks up `sorryAx`, a new axiom or a `native_decide` axiom changes the output and fails the build.

## native_decide and its reasons

Theorems about small certificates on literal data are proven with `decide +kernel` through the kernel checker (see [certificates](/docs/certificates/#the-kernel-path)). Every other `native_decide` in a test file has a comment `-- native: <reason>` on the line above it, with one of these reasons:

| Reason | Meaning |
|---|---|
| `hash-index` | the computation runs on hash maps or sets: countermodels, SHACL, statement graphs |
| `parsed-data` | the data comes from a parser (`nt "…"`), Elpi or a search, which the kernel cannot run |
| `guard` | a rule guard the kernel does not reduce: `containerMembership`, `illTypedString` |
| `string-op` | a `String` operation the kernel does not reduce, such as `String.toLower` |
| `size` | the certificate is over the bounds of `Certificate.isSmallK` |

`scripts/native_decide.py` checks this, and that no library file uses `native_decide`; the core CI job runs it and its tests (`scripts/test_native_decide.py`).

## The trust-base manifest

`trust/` (`leanrdf-trust`) writes one JSON file that says, for a commit, which theorems LeanRDF claims, which axioms each one uses, what depends on `native_decide`, and which sources the trusted tools are built from. It loads every proven package with its test library and reads the axioms with `Lean.collectAxioms`, the function behind `#print axioms`. Nothing in the file is written by hand.

```sh
scripts/trust-prebuild.sh                 # each package and its test library, in its own directory
cd trust
lake exe leanrdf-trust manifest --out trust-manifest.json
lake exe leanrdf-trust comparator --out comparator   # comparator.json per package, for lake comparator --paranoid
```

The `trust` CI job runs these steps and uploads `trust-manifest.json` as the `trust-manifest` artifact, then builds a dry-run [assurance pack](/docs/assurance/) from it (artifact `assurance-pack`). The fields:

| Field | What it holds |
|---|---|
| `manifestVersion`, `commit`, `toolchain` | the format version (1), the git commit and the contents of `lean-toolchain` |
| `packages` | each package: name, directory, version and the SHA-256 of its `lake-manifest.json` |
| `permittedAxioms` | `propext`, `Classical.choice`, `Quot.sound`: the only axioms library code may use |
| `theorems` | each main theorem of `trust/theorems.json`: its claim, the requirement it implements, where it is declared, its axioms (sorted), and `clean` when they are among the three |
| `nativeDecide` | every declaration, library or test, whose axioms include a `native_decide` axiom (`<decl>._native.native_decide.ax_…`), with its file, line and the `-- native:` reasons. A theorem that only uses such a theorem is listed too |
| `executables` | `leanrdf-check`, `-sparql`, `-shacl`, `-sg` and `-gate`: the theorems their verdicts stand for, every project source file the root module imports with its SHA-256, and `digest`, the SHA-256 of their `sha256sum` lines sorted by path |
| `simplifications` | each section of `tg.md/simplifications.md`, with its `impact` and `source` |

The run exits 1, and prints each problem, when:
- a name in `theorems.json` is not a theorem of the package it is listed under;
- a declaration of a library module uses an axiom other than the three, for example `sorryAx` or a `native_decide` axiom (test modules are exempt);
- a `#print axioms` pin in a test file disagrees with `collectAxioms`, or a pin in an `Axioms.lean` names an unlisted theorem;
- the output does not match `trust/manifest.schema.json`;
- the theorem and `native_decide` part differs from `trust/manifest.lock.json`. A line such as `~ theorems LeanRDF.Cert.checkQuery_sound: axioms [Classical.choice, Quot.sound, propext] -> [Classical.choice, Quot.sound, propext, sorryAx]` names the change. When the change is intended, run `manifest --update-lock` and commit the lock with it, so the review shows it.

To add a main theorem, add one entry to `trust/theorems.json` and update the lock. `scripts/trust-digests.sh` checks five of the file digests against `sha256sum`.

## Recorded fixtures

External engines are not run in CI, except CertifyingDatalog in the `datalog` job. Their outputs are recorded and replayed:

| Fixtures | Recorded by | Replayed by |
|---|---|---|
| `elpi/BridgeTests/data/oxilite/*/` | `scripts/oxilite-fixtures.sh` | `BridgeTests/Oxilite.lean`, `OxiliteOwl.lean` |
| `shacl/ShaclTests/data/oxilite/*/` | `scripts/shacl-oxilite-fixtures.sh` | `ShaclTests/Oxilite.lean` |
| `examples/owl-rl-family/recorded/` | `scripts/examples-record.sh` | `scripts/examples.sh` |
| `sparql/diff-report.md` | `scripts/sparql-diff.sh` | read by people, committed |

## Differential fuzzing

The `fuzz/` package (`leanrdf-fuzz`) generates documents, queries and certificates from a seed, and checks them against oracles. Case `k` of seed `s` depends only on `s`, `k`, the format and the generator version (SplitMix64 per case), so every case reruns by itself.

| Oracle | Failure |
|---|---|
| any LeanRDF parse | a panic; a case slower than 5 s; a parse error without a line and column |
| self-consistency | `Dataset.toNQuads` then `NQuads.parse` gives a different dataset |
| oxilite, documents (N-Triples, N-Quads, Turtle, TriG, RDF/XML) | one engine accepts and the other rejects; both accept with different RDFC-1.0 canonical N-Quads |
| oxilite, SPARQL | acceptance differs; the answers of a `SELECT` differ (as multisets up to blank nodes, as sequences under `ORDER BY`) |
| generated certificate | `leanrdf-check` does not exit 0 |
| structural mutant (six kinds) | `leanrdf-check` does not exit 2 |
| byte mutant of a certificate | exit not 0, 2 or 3; slower than 5 s; output over 64 KiB; accepted while Python's strict `json.loads` or the in-process check rejects it |

```sh
cd fuzz
lake exe leanrdf-fuzz parsers --cases 1000                       # self-consistency only
lake exe leanrdf-fuzz parsers --oxilite PATH --format rdf --cases 500
lake exe leanrdf-fuzz certs --cases 2000
lake exe leanrdf-fuzz replay                                     # the corpus
scripts/fuzz.sh PATH --seed 202650 --cases 2000                  # what the weekly job runs
```

A failure prints the seed, the case number, the format and the generator version, and the minimized input. To rerun a case, give the same seed, format and number: `lake exe leanrdf-fuzz parsers --oxilite PATH --seed 202650 --format trig --case 17`. `--save` keeps each unclassified failure under `fuzz/corpus/<format>/<sha256>`, with its seed, oracle, outcomes and expected outcome, and `lake test` replays the corpus.

To classify a difference with oxilite, add a row to `fuzz/known-differences.tsv`: the key (the SHA-256 of the minimized case, or `lean:TEXT` / `oxilite:TEXT` for every difference whose outcome contains `TEXT`), the format (or `*`), a class and a note. The classes are those of `sparql/diff-report.md`: `leanrdf-bug` (fix it under the requirement it breaks, with a regression test, then remove the row), `oxilite-difference` and `spec-ambiguity`. `--exclude PRODUCTION` leaves a construct out of generation; the report lists the exclusions. The tests replay recorded oxilite outcomes (`FuzzTests/data/oxilite.json`, from `scripts/fuzz.sh PATH --record`), so `lake test` needs no oxilite.

The fuzzer found seven LeanRDF bugs, all fixed with regression tests: unchecked RDF/XML name IRIs, `LIMIT` without an integer, a certificate goal that is not a node, relative references with a colon in the first segment, unchecked IRIs in SPARQL queries, a skipped XML declaration, and triple patterns without a `.` between them.

## Examples

`scripts/examples.sh` runs every example in `examples/` with the built tools and compares the output, including the exit code, with `examples/*/expected/*.txt`. `scripts/examples.sh --update` rewrites the expected files after an intended change. Review the diff before you commit it. Pass `sparql`, `shacl`, `elpi` or `statements` to run one group.

## CI

`.github/workflows/ci.yaml` runs on every push to `main` and every pull request, with one job per package:

| Job | Steps |
|---|---|
| core | `lake build`, `lake test`, `scripts/check_release.py`, `scripts/native_decide.py` |
| sparql | `lake build`, `lake test`, `scripts/examples.sh sparql` |
| owl | `lake build`, `lake test` |
| shacl | `lake build`, `lake test`, `scripts/examples.sh shacl` |
| elpi | `lake build`, `lake test`, the demo, the EL classification, `scripts/examples.sh elpi` |
| statements | `lake build`, `lake test`, `scripts/examples.sh statements` |
| fuzz | `lake build`, `lake test`: corpus replay, 1,000 self-consistency cases per document format and 2,000 certificate cases, seed `0x1EAF`, 15 minutes at most |
| check | `lake build`, `lake test`, `scripts/examples.sh check`, `scripts/emit-kernel.sh` with `git diff --exit-code` on `check/CheckTests/Kernel/` |
| datalog | builds CertifyingDatalog at `crosscheck/datalog/REV` (cached, 60 minutes at most) and runs `crosscheck/datalog/check-corpus.sh` on `check/CheckTests/data/datalog.tsv` |
| trust | `scripts/trust-prebuild.sh`, `lake build` and `lake test` in `trust/`, `leanrdf-trust manifest` against the lock, `scripts/trust-digests.sh`, and the manifest uploaded as an artifact |

`.github/workflows/fuzz-oxilite.yaml` runs weekly (and by hand): it builds oxilite at `fuzz/OXILITE_REV`, caches it, runs `scripts/fuzz.sh` with the week as seed (`YYYYWW`) for at most 60 minutes, and uploads `fuzz/report.md`, `fuzz/report-certs.md` and the new corpus cases.

`.github/workflows/pages.yml` builds this site with `python3 site/build.py` and publishes it on pushes that change `site/`.
