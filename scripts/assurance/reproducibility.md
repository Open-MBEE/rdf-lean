# Reproducibility of LeanRDF {{VERSION}}

How to rebuild the release executables from the tag and compare them with the published ones, and what has been measured. In short: the executables have rebuilt bit for bit in the one experiment made; the tarballs that hold them have not, because they record file times. Compare the executables, not the tarballs.

## Rebuild and compare

You need git, elan (it installs the toolchain `{{TOOLCHAIN}}` named in `lean-toolchain`), a C toolchain with `strip`, and the platform of the tarball you compare with: Linux x86_64 or macOS arm64.

```sh
git clone https://github.com/Volland/rdf-lean && cd rdf-lean && git checkout v{{VERSION}}
git rev-parse HEAD                    # {{COMMIT}}
scripts/dist.sh                       # builds and stages dist/leanrdf-{{VERSION}}-OS-ARCH/
gh release download v{{VERSION}} -R Volland/rdf-lean -p 'leanrdf-{{VERSION}}-linux-x86_64.tar.gz'
tar -xzf leanrdf-{{VERSION}}-linux-x86_64.tar.gz -C /tmp
diff /tmp/leanrdf-{{VERSION}}-linux-x86_64/SHA256SUMS dist/leanrdf-{{VERSION}}-linux-x86_64/SHA256SUMS
```

`SHA256SUMS` inside a tarball lists the SHA-256 of each executable in `bin/`, the licences and the README. An empty `diff` means every executable you built is byte-identical to the published one. `release-digests.json` in this pack holds the same list for the Linux tarball the pack was built with.

## What was measured

| Date | Platform | Experiment | Result |
|---|---|---|---|
| 2026-12-14 | macOS arm64 (one machine), toolchain `leanprover/lean4:v4.37.0-rc1`, release 0.11.0, commit `0cee86d` | `scripts/dist.sh` in a worktree, then in a fresh clone in another directory with no `.lake/` (a full rebuild of all 560 build jobs) | All eight executables, the licences and the README byte-identical (equal `SHA256SUMS`); the two `.tar.gz` files differ |

Not measured: Linux, a second machine, or a different version of the system C toolchain. The release workflow builds on GitHub's `ubuntu-latest` and `macos-latest` images, whose compilers and system libraries change over time; a rebuild on a different image may differ in the executables even when the Lean output is the same. Unstripped executables (`scripts/dist.sh --no-strip`) were not compared.

## Why the tarballs differ

`scripts/dist.sh` packs with the system `tar` and `gzip`, which record each file's modification time and owner. Two builds at different times give different tarballs from identical files. The SHA-256 of a tarball therefore identifies the published file (see `provenance.md`), and the `SHA256SUMS` inside it identifies its contents.

## This pack

The pack tarball `leanrdf-{{VERSION}}-assurance.tar.gz` is written by `scripts/assurance.py --tarball DIR` with sorted entries, owner 0, and every time set to the commit time, so the same files give the same bytes. Its files are generated from the commit. The exceptions are `release-digests.json`, which records the executables of the build it ran with, and the SHACL counts, which come from running the suite. To rebuild it from the tag:

```sh
scripts/dist.sh --out dist
python3 scripts/assurance.py --dist dist --tarball dist
```
