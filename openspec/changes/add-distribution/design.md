## Context

- Seven command lines of LeanRDF print a JSON verdict with `--json`, and `leanrdf-mcp` serves them as MCP tools. Each is a `lean_exe` in its own package: `leanrdf-check` (`check/`), `leanrdf-decide` (`decide/`), `leanrdf-shacl` (`shacl/`), `leanrdf-sparql` (`sparql/`), `leanrdf-gate` (`gate/`), `leanrdf-policy` (`policy/`), `leanrdf-sg` (`statements/`), `leanrdf-mcp` (`mcp/`). `leanrdf-shacl`, `leanrdf-sparql` and `leanrdf-sg` are not default targets, so they are built by name.
- Lean's `leanc` links the Lean runtime and the compiled libraries statically. On macOS arm64 an executable links only `/usr/lib/libc++.dylib` and `/usr/lib/libSystem.B.dylib` (checked with `otool -L`); on Linux, Lean's toolchain links against the C library only (checked with `ldd` in the image build). Each executable is about 120 MB, 86 MB stripped, because each carries the runtime and the `Lean` library that `Lean.Json` pulls in.
- CI installs elan and the pinned toolchain with `leanprover/lean-action@v1`; the `lean-4-36` job uses it with `auto-config: false` to install the toolchain only. `scripts/check_release.py` enforces the workflows' contract, including the Node 24 action majors (`NODE24`).

## Goals / Non-Goals

**Goals:**
- Check a certificate, decide, validate, query, gate, decide a policy or serve MCP with no Lean toolchain ([[constraints#No Lean toolchain to check]]).
- Assets a third party can verify: checksums and SLSA build provenance, built by a public workflow from the tagged commit.
- Python and TypeScript callers get the same argument names and the same verdicts as MCP clients.

**Non-Goals:**
- Windows, Linux arm64 and macOS x86_64 builds.
- The Elpi tools, which need lean-elpi's native code.
- Publishing the wrappers to PyPI or npm; signing or notarizing the macOS executables; reproducible (bit-for-bit) builds.

## Decisions

### Release the checkers, not the Elpi tools

The tarball holds the seven command lines with `--json` and `leanrdf-mcp`. The Elpi tools (`leanrdf-demo`, `leanrdf-oxilite`, `leanrdf-classify`) need lean-elpi and its native Elpi build; the test, benchmark, fuzzing and trust-manifest executables are for maintainers. Rejected: shipping everything, which would bring lean-elpi's native build into both release platforms for tools whose answers the shipped checkers check anyway. Motivated by [[decisions#Elpi finds, Lean checks]] and [[decisions#An MCP server package without Elpi]]. Recorded as [[simplifications#No Elpi tools in the release]].

### Statically linked executables in a tarball

`scripts/dist.sh` builds each executable in its package, copies it, strips it (on macOS then signs it ad hoc, since `strip` invalidates the signature that arm64 requires), and fails if `ldd` or `otool -L` shows a shared library outside the system's. The tarball adds the licences, a README and `SHA256SUMS`. Rejected: shipping the Lean toolchain's shared libraries next to the executables, which is unnecessary because Lean links its runtime statically; a single multi-call executable, which would change every command line's name and its tests; xz or zstd compression, which `tar` on every platform does not read by default. Motivated by [[constraints#No Lean toolchain to check]].

### Publish only on a tag push

Every run of `release.yaml` builds and smoke-tests both tarballs and the image and uploads the tarballs as workflow artifacts. Publishing (provenance, release assets, the image push) happens only for a tag `v*` pushed, or dispatched with `dry_run` false on a tag, and first checks that the tag is `v` + `LeanRDF.release`. The `publish` job alone has `contents: write`, `id-token: write` and `attestations: write`; the `image` job alone has `packages: write`. When the tag has no release yet, a draft is made for the maintainer to publish. Rejected: publishing from `main` or on every dispatch, which would let an untagged commit become a release asset. Motivated by [[decisions#Layers as packages in one repository]] (one version, one tag) and the existing release contract.

### A container image without an entrypoint

The image runs any of the eight executables: the command names it (`docker run IMAGE leanrdf-check …`, `docker run -i IMAGE leanrdf-mcp`), and the default command is `leanrdf-check --help`. Rejected: `ENTRYPOINT ["leanrdf-mcp"]`, which would make the checkers awkward to reach; an image per executable. The final stage is `debian:bookworm-slim` with a non-root user (uid 10001) and `/work` as working directory for mounted files. The build stage runs `scripts/dist.sh`, so the image and the Linux tarball are built the same way.

### Wrappers spawn the command lines

The Python and TypeScript wrappers build the command line from the MCP server's parameter lists (the same keys, flags, kinds, order and `--json` last), run the executable as a subprocess and parse its standard output. A `Verdict` carries `verdict`, `exit`, `theorem` (or the first of `theorems`) and `raw`. Exit 3 raises; everything else is returned, as in [[decisions#Only input errors are tool errors]], and no verdict is added or rephrased, as in [[decisions#The MCP server passes verdicts through]]. Rejected: an MCP client in each wrapper, which would add a protocol layer for no extra guarantee; a native binding through Lean's FFI, which would need a Lean toolchain to build. The executables are found in `LEANRDF_BIN`, else on `PATH`.

## Constraints

- [[constraints#No Lean toolchain to check]]: the roadmap's F13 requirement; binds the linkage check and the smoke test.
- GitHub Actions: actions on Node 24 majors (`check_release.py`'s `NODE24`); `actions/attest-build-provenance` needs `id-token: write` and `attestations: write`.

## Risks / Trade-offs

- [The Linux executables need a newer glibc than a user's system] → built on `ubuntu-latest`; Lean's toolchain links against the C library it ships headers for. The container image avoids the question.
- [Tarballs are large, about 250 MB compressed] → each executable carries the Lean runtime; documented. A multi-call executable is possible later.
- [The macOS executables are not notarized] → signed ad hoc; a browser download needs the quarantine attribute removed, documented on the install page.
- [A wrapper's mapping drifts from the MCP server's] → both wrappers test the MCP server's own argument-mapping expectations, and every tool on the examples.
