---
title: Install without Lean
order: 2
summary: Release tarballs for Linux and macOS, the container image, and the Python and TypeScript wrappers. No Lean toolchain is needed to check.
---
# Install without Lean

Checking a certificate, deciding an entailment, validating with SHACL or serving the checkers over MCP needs no Lean toolchain. Each release ships the trusted checkers and the agent surface as prebuilt executables, a container image, and thin Python and TypeScript wrappers over their `--json` output. To use the libraries from Lean, or the Elpi tools, see [Packages and installation](/docs/packages/).

| Executable | What it does |
|---|---|
| `leanrdf-check` | check a certificate, a countermodel or a memory certificate, with no search; `impact` of a change of view |
| `leanrdf-decide` | decide simple, RDF or RDFS entailment, with evidence the checkers accept |
| `leanrdf-shacl` | validate data against SHACL Core shapes |
| `leanrdf-sparql` | run a SPARQL 1.1 query with the proven evaluator |
| `leanrdf-gate` | admit an agent's write to a statement-graph memory |
| `leanrdf-policy` | decide an agent's tool call against a policy base |
| `leanrdf-sg` | check, export, decode, peel and quote statement records |
| `leanrdf-mcp` | the checkers as [MCP tools](/docs/mcp/) over stdio |

Not included: `leanrdf-demo`, `leanrdf-oxilite` and `leanrdf-classify`, which need lean-elpi's native code, and the test, benchmark, fuzzing and trust-manifest tools. There are no Windows builds.

## Release tarballs

Each release on [GitHub](https://github.com/Volland/rdf-lean/releases) has `leanrdf-VERSION-linux-x86_64.tar.gz`, `leanrdf-VERSION-darwin-arm64.tar.gz` and `SHA256SUMS`. A tarball holds `bin/` with the eight executables, the two licence files, a README and its own `SHA256SUMS`.

```bash
V=0.10.0; P=linux-x86_64        # or darwin-arm64
gh release download v$V -R Volland/rdf-lean -p "leanrdf-$V-$P.tar.gz" -p SHA256SUMS
sha256sum -c --ignore-missing SHA256SUMS       # macOS: shasum -a 256 -c --ignore-missing SHA256SUMS
gh attestation verify leanrdf-$V-$P.tar.gz -R Volland/rdf-lean
tar -xzf leanrdf-$V-$P.tar.gz
export PATH="$PWD/leanrdf-$V-$P/bin:$PATH"
leanrdf-check --data university.nt --query query.nt --cert cert.json --json
```

`gh attestation verify` checks the SLSA build provenance that the release workflow records: that the tarball was built by `.github/workflows/release.yaml` of this repository, from the tagged commit.

The executables link Lean's runtime statically. On Linux they need only the C library (glibc) and its companions; on macOS only `libc++` and `libSystem`, which every Mac has. The macOS executables are signed ad hoc, not notarized: a tarball downloaded with a browser may need `xattr -d com.apple.quarantine bin/*`; one downloaded with `gh` or `curl` does not.

## Container image

The image `ghcr.io/volland/rdf-lean` (tags `VERSION` and `latest`, linux/amd64) is a slim Debian with the same eight executables on `PATH`, run as an unprivileged user in `/work`. It has no entrypoint: the command names the executable.

```bash
docker run --rm -v "$PWD:/work" ghcr.io/volland/rdf-lean:0.10.0 \
  leanrdf-check --data university.nt --query query.nt --cert cert.json --json
docker run --rm -i -v "$PWD:/work" ghcr.io/volland/rdf-lean:0.10.0 leanrdf-mcp   # MCP over stdio
```

Build it yourself with `docker build -t leanrdf .` in a checkout: the first stage installs the pinned toolchain and runs `scripts/dist.sh`, the second keeps only the executables.

## Python

The package `leanrdf` (Python 3.9 or later, standard library only) is installed from the repository; it is not on PyPI.

```bash
pip install "git+https://github.com/Volland/rdf-lean@v0.10.0#subdirectory=wrappers/python"
```

```python
import leanrdf   # finds the executables in $LEANRDF_BIN, else on PATH
v = leanrdf.entail(data="pets.nt", query="query-tom-dog.nt")
v.verdict, v.exit, v.theorem       # 'refuted', 5, ...
```

The functions `check`, `check_countermodel`, `impact`, `entail`, `validate`, `query`, `gate` and `policy_decide` take the MCP server's arguments and map them to the same flags. Every verdict but `input-error` is returned as a `Verdict`; `unknown` never means `refuted`. Exit code 3 raises `LeanRDFInputError`. See [`wrappers/python/README.md`](https://github.com/Volland/rdf-lean/tree/main/wrappers/python).

## TypeScript

The package `@leanrdf/client` (Node.js 18 or later, no runtime dependencies) is installed from a checkout; it is not on npm.

```bash
cd rdf-lean/wrappers/typescript && npm install && npm run build
cd /your/project && npm install /path/to/rdf-lean/wrappers/typescript
```

```ts
import { validate } from "@leanrdf/client";
const v = await validate({ data: "employees.ttl", shapes: "shapes.ttl" });
if (v.verdict === "rejected") console.log(v.raw.results);
```

The same functions, in camel case where the MCP name has an underscore (`checkCountermodel`, `policyDecide`), with the same semantics: only `input-error` rejects. See [`wrappers/typescript/README.md`](https://github.com/Volland/rdf-lean/tree/main/wrappers/typescript).

## Building a tarball

`scripts/dist.sh` builds the executables in their packages, strips them, checks that they link only system libraries, and writes `dist/leanrdf-VERSION-OS-ARCH.tar.gz` with its `.sha256`. `scripts/dist-smoke.sh TARBALL` unpacks it in a temporary directory and runs every executable with an empty environment, so that no Lean toolchain can be found. CI runs both on Linux, then the wrappers' tests against the staged executables.
