---
title: Assurance pack
order: 13
summary: The per-release bundle for auditors and integrators. It holds the trust-base manifest, the simplifications, the W3C report, provenance, reproducibility, and a mapping to the EU AI Act and ISO/IEC 42001.
---
# Assurance pack

From the next release on, every release has a file `leanrdf-VERSION-assurance.tar.gz` next to its tarballs. It gathers what LeanRDF claims, what those claims rest on, what is left out and how it was tested, for a reader who will not build LeanRDF. None of it is new evidence. Each file is generated from the tagged commit by `scripts/assurance.py`, or tells you how to check something there.

## What each file says

| File | What it says | How you check it |
|---|---|---|
| `trust-manifest.json`, `trust-manifest.md` | Every main theorem with its claim, the requirement it implements and its axioms. Also every `native_decide` with its reason, and the five trusted executables with the SHA-256 of each source file. This is the output of `leanrdf-trust manifest` ([Testing and CI](/docs/testing/#the-trust-base-manifest)) | Regenerate it from the tag. The `trust` CI job fails if the theorems, axioms or `native_decide` list differ from `trust/manifest.lock.json` |
| `simplifications.json`, `.md` | Each knowing departure from the W3C texts in `tg.md/simplifications.md`, with its impact class: soundness-neutral, incompleteness, scope, interoperability or assurance | Read the section on the tag. Code that implements one carries a `SIMPLIFICATION:` comment |
| `w3c-report.json`, `.md` | Passed, failed, skipped and unknown tests for each W3C suite, and the reason for each skip | Run `lake test` in the suite's package on the tag |
| `release-digests.json` | The SHA-256 of each executable in the Linux tarball that the pack was built with | Compare it with your own build |
| `provenance.md` | How to check `SHA256SUMS` and the SLSA build provenance | `sha256sum -c`, `gh attestation verify` |
| `reproducibility.md` | How to rebuild the executables and compare digests, and what has been measured | `scripts/dist.sh` on the tag |
| `compliance-mapping.md` | An engineering mapping to the EU AI Act, Articles 12 and 15, and to ISO/IEC 42001 Annex A. It is not legal advice | |
| `index.json` | Every other file with its SHA-256 and size, and how the pack was made | Section 4 of `provenance.md` |

## The W3C report

Each W3C runner checks its suite while its test library builds, and pins the counts with `#guard_msgs`. A build therefore fails if a count changes or a test fails. The report reads those pinned counts. For the syntax suites it also checks them against the suite's generated `index.txt`, and a disagreement stops the script. The SHACL Core suite prints its counts from `lake test` in `shacl/`, and the script runs it. Each suite names where it was checked: in the pack's own build (the packages built by `scripts/trust-prebuild.sh`, and SHACL), or in a CI job (the Elpi suites: RDF 1.2 Semantics, its countermodels and the OWL 2 inconsistency tests).

## Checking a release

```sh
V=0.12.0   # the release to check
gh release download v$V -R Volland/rdf-lean
sha256sum -c SHA256SUMS
gh attestation verify leanrdf-$V-assurance.tar.gz -R Volland/rdf-lean
tar -xzf leanrdf-$V-assurance.tar.gz && cd leanrdf-$V-assurance
python3 -c 'import hashlib,json; [print(hashlib.sha256(open(f["path"],"rb").read()).hexdigest()==f["sha256"], f["path"]) for f in json.load(open("index.json"))["files"]]'
```

Then read `trust-manifest.md`, `simplifications.md` and `w3c-report.md`, in that order. `provenance.md` and `reproducibility.md` say how to tie the executables to the tagged source.

## Reproducibility

On macOS arm64, two clean builds of the 0.11.0 commit in different directories gave byte-identical executables. The `.tar.gz` files that hold them differed, because `tar` records file times. Compare the `SHA256SUMS` inside a tarball, not the tarball's own digest. Linux builds and builds on a second machine have not been compared yet; `reproducibility.md` records each measurement. The pack tarball itself has sorted entries and fixed times, so the same files give the same bytes.

## Building a pack

```sh
scripts/dist.sh --out dist                               # optional: for release-digests.json
python3 scripts/assurance.py --dist dist --tarball dist  # builds, generates, checks; writes assurance/
python3 scripts/assurance.py --dry-run                   # no Lean: the lock instead of the manifest, SHACL not run
```

A full run calls `scripts/trust-prebuild.sh`, `leanrdf-trust manifest` and `lake test` in `shacl/`. It exits 1 when the manifest differs from the lock or the simplifications, when a pinned count disagrees with its suite index, or when `--version` is not the release version. `--trust-manifest FILE` and `--shacl-log FILE` reuse outputs made elsewhere. In the release workflow, the Linux leg of the `binaries` job builds the pack after the smoke test. The `publish` job then puts it into `SHA256SUMS`, the provenance and the release, with the tarballs. On every pull request, the `trust` CI job builds a dry-run pack from the manifest it has just generated and uploads it as the artifact `assurance-pack`.

## The compliance mapping

LeanRDF is a component, not an AI system. Articles 12 and 15 of the EU AI Act apply to providers of high-risk AI systems, and ISO/IEC 42001 applies to an organization's management system. The mapping therefore lists evidence that such a provider or organization can cite:

- for record-keeping: JSON verdicts, certificate envelopes with RDFC-1.0 digests, and the write gate's records;
- for accuracy and robustness: the theorems, the declared simplifications, the W3C report, and mutation and differential testing;
- for the supply chain: digests and provenance.

Each row names a file that exists in the release. Where LeanRDF offers nothing, for example log retention or the accuracy of a whole AI system, the row says "not provided". The articles and controls are cited by number with a short paraphrase of their subject. Check them against the official texts.
