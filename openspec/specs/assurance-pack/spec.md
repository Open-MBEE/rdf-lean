# assurance-pack Specification

## Purpose

The assurance pack: per release, the evidence a third party needs to read and check LeanRDF without building it — the trust-base manifest, the simplifications with their impact, the W3C report, release digests, provenance and reproducibility instructions, and an engineering mapping to EU AI Act Art. 12 and 15 and ISO/IEC 42001 — attached to the release under its checksums and provenance.

## Requirements

### Requirement: Assurance pack script
`scripts/assurance.py` SHALL write the assurance pack of the release version `LeanRDF.release` to a directory (default `assurance/`): a README, the trust manifest and its summary, the simplifications, the W3C report, the reproducibility, provenance and compliance pages, `index.json`, and the release digests when given `--dist`. A full run SHALL build what it reads; `--dry-run` SHALL run no Lean and mark the pack as a dry run. The script SHALL exit 1 on a failed check and 2 on a usage error.

#### Scenario: A dry run builds nothing and says so
- **WHEN** `python3 scripts/assurance.py --dry-run --out DIR` runs without Lean
- **THEN** it exits 0, DIR holds every file of the pack except `release-digests.json`, `index.json` has `dryRun: true` and `trustManifest: "lock"`, and `trust-manifest.md` says that it summarizes the lock

#### Scenario: A wrong version fails
- **WHEN** the script runs with `--version v0.0.0`
- **THEN** it exits 1 and names the release version

### Requirement: Trust manifest in the pack
`trust-manifest.json` SHALL be the output of `leanrdf-trust manifest` for the checked-out commit, or a file given with `--trust-manifest`; in a dry run without one, the lock `trust/manifest.lock.json`, marked as such. A manifest for another commit SHALL fail the script. `trust-manifest.md` SHALL summarize the theorems, their axioms, the `native_decide` declarations and the trusted executables.

#### Scenario: The full pack carries the generated manifest
- **WHEN** the script runs without `--dry-run` and `--trust-manifest` on a commit whose manifest matches its lock
- **THEN** `index.json` has `trustManifest: "generated"`, and `trust-manifest.json` names that commit and lists the trusted executables

### Requirement: Simplifications with their impact
`simplifications.json` SHALL list every `##` section of `tg.md/simplifications.md` with its title, leading paragraph, `impact::`, `source::`, `deviates_from::` and `explained_by::` targets, and SHALL describe each impact class. `simplifications.md` SHALL group them by impact. A section whose impact is not a described class, or a list that differs from the trust manifest's, SHALL fail the script.

#### Scenario: Every section is in the pack
- **WHEN** the simplifications are read
- **THEN** there is one entry per `##` section, each with a described impact, a source and a summary

### Requirement: W3C report
`w3c-report.json` SHALL give passed, failed, skipped and unknown counts, with the counts per kind of test, the skip reasons and where they were checked, for each W3C suite LeanRDF runs, and totals. Counts SHALL be the values each runner pins with `#guard_msgs`, except SHACL Core, read from `lake test` in `shacl/` and not run in a dry run. A pinned count that differs from the suite's generated `index.txt` SHALL fail the script.

#### Scenario: Every suite is reported
- **WHEN** a dry run writes the report
- **THEN** every suite above is listed, every suite that ran has a positive passed count and 0 failed, and SHACL Core is marked not run

#### Scenario: Counts are the pinned counts
- **WHEN** a runner pins `(2, 1)` for its positive and negative syntax tests, and `3` after a printed note for its evaluation tests
- **THEN** the report has 2, 1 and 3 for those kinds and 6 passed

#### Scenario: A count that disagrees with the suite index fails
- **WHEN** a runner pins 2 positive tests and the suite's `index.txt` lists 1
- **THEN** the script reports the difference and exits 1

#### Scenario: SHACL counts come from the suite run
- **WHEN** `--shacl-log` names a file with the line `W3C SHACL Core: 98 passed, 0 skipped`
- **THEN** the report has 98 passed and 0 skipped for SHACL Core

### Requirement: Release digests
With `--dist DIR`, `release-digests.json` SHALL list each tarball staged by `scripts/dist.sh` in DIR with its SHA-256 and the SHA-256 of each file of its `SHA256SUMS`.

#### Scenario: Digests of the staged executables are recorded
- **WHEN** DIR holds a staged `leanrdf-V-OS-ARCH/SHA256SUMS` and its tarball
- **THEN** the file lists the tarball, its SHA-256, and every line of `SHA256SUMS`

### Requirement: Pack index
`index.json` SHALL list every other file of the pack with its SHA-256, size and a description, and SHALL record the version, commit, commit date, whether the pack is a dry run, where the trust manifest came from and whether the SHACL suite ran. The script SHALL remove only the files of an earlier pack from its output directory.

#### Scenario: Every file is listed with its digest
- **WHEN** a pack is written
- **THEN** the files of the directory are those of `index.json` and `index.json` itself, and each digest is the SHA-256 of its file

### Requirement: Reproducible pack tarball
`--tarball DIR` SHALL write `DIR/leanrdf-VERSION-assurance.tar.gz`, a gzip tarball of the pack under `leanrdf-VERSION-assurance/` with sorted entries, owner 0 and the commit time on every entry and in the gzip header, and `DIR/leanrdf-VERSION-assurance.tar.gz.sha256`. The same files SHALL give the same bytes.

#### Scenario: The same files give the same bytes
- **WHEN** the tarball of the same files is written twice, with the names in a different order
- **THEN** both tarballs are byte-identical, their entries are sorted, and each `.sha256` names its tarball's digest

### Requirement: Compliance mapping
`compliance-mapping.md` SHALL state that it is an engineering mapping and not legal advice, and that the obligations fall on the provider or organization using LeanRDF. It SHALL map EU AI Act Article 12, Article 15 and ISO/IEC 42001 Annex A controls to evidence that exists in the release, cite them by number with a paraphrase only, and say "not provided" where LeanRDF offers nothing.

#### Scenario: The mapping says it is not legal advice
- **WHEN** a pack is written
- **THEN** `compliance-mapping.md` says "not legal advice", covers Article 12, Article 15 and ISO/IEC 42001, and has rows marked "Not provided"

### Requirement: Release attaches the pack
The Linux leg of the `binaries` job of `.github/workflows/release.yaml` SHALL build the pack after the smoke test with `--dist dist --tarball dist`, and with `--version` of the tag when publishing, so that the `publish` job lists `leanrdf-VERSION-assurance.tar.gz` in `SHA256SUMS`, records its SLSA build provenance and uploads it to the release with the executables.

#### Scenario: The pack is attached and attested with the tarballs
- **WHEN** `scripts/check_release.py` runs
- **THEN** the release workflow builds the pack in the Linux leg after the smoke test into `dist/`, and its `publish` job writes `SHA256SUMS` from every `.tar.gz.sha256`, attests `out/*.tar.gz` and uploads `out/*.tar.gz`

### Requirement: Pack on pull requests
CI SHALL run `scripts/test_assurance.py`, and SHALL build a dry-run pack from the trust manifest the `trust` job generates and upload it as the artifact `assurance-pack`.

#### Scenario: CI builds a dry-run pack
- **WHEN** `scripts/check_release.py` runs
- **THEN** `ci.yaml` runs `scripts/test_assurance.py` and `scripts/assurance.py --dry-run --trust-manifest trust/trust-manifest.json`, and uploads `assurance-pack`
