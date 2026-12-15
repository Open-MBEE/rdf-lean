## Context

- `leanrdf-trust manifest` (package `trust/`, change `add-trust-manifest`) writes the trust-base manifest: the main theorems of `trust/theorems.json` with their axioms read by `Lean.collectAxioms`, every `native_decide` with its reason, the five trusted executables with the SHA-256 of each source file, and the simplifications with their impact. It needs every proven package built with its test library (`scripts/trust-prebuild.sh`), and fails when the axiom part differs from `trust/manifest.lock.json`.
- Every W3C runner checks its suite at build time and pins its counts with `#guard_msgs` (for example `/-- info: (126, 40) -/` for RDF/XML), except SHACL Core, whose test driver prints `W3C SHACL Core: N passed, M skipped` and exits 1 on a failure. A failing test, or a different count, fails the build. The Elpi suites (RDF 1.2 Semantics, countermodels, OWL 2 inconsistency) live in `leanrdf-elpi`, which the release does not build.
- `scripts/dist.sh` builds the release tarballs; `.github/workflows/release.yaml` builds them on Linux and macOS, and its `publish` job writes `SHA256SUMS` from the `.tar.gz.sha256` files of the artifacts, attests `out/*.tar.gz` with `actions/attest-build-provenance` and uploads them. `scripts/check_release.py` checks the workflow's contract with needles.
- A parallel release (0.12.0) edits the "Push to ghcr.io" step of `release.yaml` and `VERSION`, `RELEASES` and the needles of `check_release.py`.

## Goals / Non-Goals

**Goals:**
- One file per release that a third party can read without building, every part generated from the tagged commit or pointing to a check on it.
- No new trusted code, and no second source of truth: the pack reads the manifest, the simplifications and the pinned counts.
- The pack attached and attested exactly like the executables.
- A cheap check on every pull request that the pack still builds.

**Non-Goals:**
- Bit-reproducible release tarballs (measured and recorded instead; see [[simplifications#Release tarballs are not bit-reproducible]]).
- Code signing of the executables ([[simplifications#No code signing of the executables]]).
- Building the Elpi suites in the release ([[simplifications#Some W3C counts are checked in CI, not in the pack build]]).
- Legal conclusions about the EU AI Act or ISO/IEC 42001.

## Decisions

### The assurance pack reads what the build already checks

The W3C report reads the counts the runners pin with `#guard_msgs`, from a table in `scripts/assurance.py` that names, per suite, the runner, the `#eval` each count comes from and what each component means. For the syntax suites it compares the counts with the suite's generated `index.txt` and fails on a difference. SHACL Core is run (`lake test` in `shacl/`). The simplifications are read from `tg.md/simplifications.md` with the reading of `trust/LeanRDFTrust/Simplifications.lean` and compared with the manifest's list.

- **Alternative rejected:** a `--report` flag for every runner, printing JSON. The runners run at build time inside `#eval`; a report mode would need a second entry point per suite and would duplicate the counts the `#guard_msgs` already pin and the build already checks.
- **Alternative rejected:** run every suite again in the release. The Elpi suites need `lean-elpi`, which the release does not build, and the others are checked by building their test libraries, which the pack's build does.
- **Alternative rejected:** copy the counts into a hand-written file. It would drift from the runners.

### The assurance pack travels with the tarballs

The Linux leg of the `binaries` job builds the pack after the smoke test and writes its tarball and `.sha256` to `dist/`, so the existing artifact carries it to the `publish` job, which lists it in `SHA256SUMS`, attests it and uploads it with no change. The job's timeout rises from 120 to 180 minutes for the extra build.

- **Alternative rejected:** a separate `assurance` job that the `publish` job needs. It would change the `needs` of `publish`, which the release contract pins, and duplicate the build of the proven packages.
- **Alternative rejected:** build the pack in the `publish` job. That job holds `contents: write` and `id-token: write`; a long build with those permissions widens what a compromised build step could do.

### The compliance mapping points to evidence only

`compliance-mapping.md` maps EU AI Act Art. 12 (record-keeping) and Art. 15 (accuracy, robustness, cybersecurity) and ISO/IEC 42001 Annex A controls to files and outputs that exist in the release, cites articles and controls by number with a short paraphrase only, says "not provided" where LeanRDF offers nothing, and says that it is an engineering mapping, not legal advice. LeanRDF is a component: the obligations fall on the provider or organization that uses it.

- **Alternative rejected:** quote the regulation. Quotations would need to be kept exact across amendments and translations, and invite reading the mapping as a legal opinion.
- **Alternative rejected:** a conformity checklist. A component cannot conform on behalf of a system.

### Templates for the prose, generated JSON for the data

The prose files (`README.md`, `provenance.md`, `reproducibility.md`, `compliance-mapping.md`) are templates in `scripts/assurance/` with `{{VERSION}}`, `{{COMMIT}}`, `{{TOOLCHAIN}}`, `{{DATE}}` and `{{THEOREMS}}`; an unfilled placeholder fails the script. The data files are generated. The pack tarball has sorted entries, owner 0 and the commit time on every entry, and gzip with the commit time, so the same files give the same bytes.

## Constraints

- No new dependency: Python 3 standard library only, as `scripts/check_release.py`.
- Avoid the lines the 0.12.0 release edits: the "Push to ghcr.io" step and the existing needles.

## Risks / Trade-offs

- The table of suites in `scripts/assurance.py` must follow the runners. A renamed `#eval` or a changed tuple fails the script (and its CI step), not silently.
- The Linux release leg gets slower by the build of the proven packages' test libraries.
- The reproducibility record is one experiment on one machine; it is dated and says what was not measured.
