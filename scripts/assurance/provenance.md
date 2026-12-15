# Provenance of LeanRDF {{VERSION}}

How to check that a release file is the one the release workflow built from commit `{{COMMIT}}`. The checks need `sha256sum` (or `shasum -a 256`) and, for the provenance, the GitHub CLI `gh` with the `attestation` command.

## What is published

The release `v{{VERSION}}` of `Volland/rdf-lean` carries:

| File | Built by |
|---|---|
| `leanrdf-{{VERSION}}-linux-x86_64.tar.gz` | `.github/workflows/release.yaml`, job `binaries`, on `ubuntu-latest` |
| `leanrdf-{{VERSION}}-darwin-arm64.tar.gz` | the same job on `macos-latest` |
| `leanrdf-{{VERSION}}-assurance.tar.gz` | the same job on `ubuntu-latest`, by `scripts/assurance.py` (this pack) |
| `SHA256SUMS` | job `publish`: the SHA-256 of every tarball above |

Every tarball listed in `SHA256SUMS` has a SLSA build provenance attestation, made by `actions/attest-build-provenance` in the job `publish` and signed with a short-lived Sigstore certificate bound to the workflow run. No long-lived signing key exists. The executables themselves are not code-signed: on macOS they carry an ad hoc signature only, which says nothing about who built them.

The container image `ghcr.io/volland/rdf-lean:{{VERSION}}` is built from the same commit by the job `image`. It has no attestation; check the tarballs, or build the image yourself with `docker build .`.

## 1. Digests

```sh
gh release download v{{VERSION}} -R Volland/rdf-lean
sha256sum -c SHA256SUMS            # or: shasum -a 256 -c SHA256SUMS
```

Every line must say `OK`. Each executable tarball also holds its own `SHA256SUMS` over `bin/`, the licences and the README:

```sh
tar -xzf leanrdf-{{VERSION}}-linux-x86_64.tar.gz
(cd leanrdf-{{VERSION}}-linux-x86_64 && sha256sum -c SHA256SUMS)
```

A matching digest shows that the file is the one published, not who built it. The attestation adds that.

## 2. Build provenance

```sh
gh attestation verify leanrdf-{{VERSION}}-linux-x86_64.tar.gz -R Volland/rdf-lean \
  --signer-workflow Volland/rdf-lean/.github/workflows/release.yaml
```

Repeat for each tarball. A successful verification shows that the file was built by a run of `release.yaml` in `Volland/rdf-lean`. With `--format json`, the statement names the commit the run built; compare it with `{{COMMIT}}`. A release completed by a manual dispatch from `main` with the input `tag` names the run from `main` and builds the tag's commit (see `docs/releases/`).

## 3. Source

The tag `v{{VERSION}}` names commit `{{COMMIT}}`. `trust-manifest.json` in this pack lists, for each trusted executable, the SHA-256 of every source file it is built from. Recompute them from a checkout of the tag:

```sh
git clone https://github.com/Volland/rdf-lean && cd rdf-lean && git checkout v{{VERSION}}
scripts/trust-digests.sh path/to/trust-manifest.json
```

`scripts/trust-digests.sh` compares five of those digests with coreutils `sha256sum`, an implementation independent of LeanRDF's own SHA-256.

## 4. This pack

`index.json` lists every other file of the pack with its SHA-256:

```sh
python3 - <<'EOF'
import hashlib, json
for f in json.load(open("index.json"))["files"]:
    ok = hashlib.sha256(open(f["path"], "rb").read()).hexdigest() == f["sha256"]
    print("OK " if ok else "BAD", f["path"])
EOF
```

To rebuild the pack from the tag, see `reproducibility.md`.
