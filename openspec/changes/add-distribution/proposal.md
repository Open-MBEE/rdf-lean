## Why

Using LeanRDF today needs elan, the pinned Lean toolchain and a `lake build` of several packages (roadmap gap 10). Agent frameworks in Python and TypeScript, and MCP clients, cannot adopt it as a dependency on those terms. The checkers already speak JSON (`--json`, F1 and F3) and the MCP server exists (`add-mcp-server`), so what is missing is delivery: executables that run where no Lean is installed, an image, and thin wrappers. Checking a certificate should need nothing but the checker.

## What Changes

- `scripts/dist.sh`: builds the trusted checkers and the agent surface (`leanrdf-check`, `leanrdf-decide`, `leanrdf-shacl`, `leanrdf-sparql`, `leanrdf-gate`, `leanrdf-policy`, `leanrdf-sg`, `leanrdf-mcp`) in their packages, strips them, checks that they link only system libraries, and packs `dist/leanrdf-VERSION-OS-ARCH.tar.gz` with `LICENSE-MIT`, `LICENSE-APACHE`, a README and `SHA256SUMS`, plus the tarball's `.sha256`. The version is `LeanRDF.release`.
- `scripts/dist-smoke.sh`: unpacks a tarball outside the repository and runs every executable with an empty environment (`PATH=/usr/bin:/bin`), including a real check, a decision, a SHACL validation, a SPARQL query, an input error and an MCP session.
- `.github/workflows/release.yaml`: on a tag push `v*` and on `workflow_dispatch` (`dry_run`, default true). Tarballs for Linux x86_64 (`ubuntu-latest`) and macOS arm64 (`macos-latest`) on the pinned toolchain, uploaded as workflow artifacts; the container image built and run. On a tag push only: SLSA build provenance (`actions/attest-build-provenance`), the tarballs and `SHA256SUMS` attached to the tag's release with `gh release upload`, and the image pushed to `ghcr.io/volland/rdf-lean:VERSION` and `:latest`.
- `Dockerfile`, `.dockerignore`: a multi-stage image; the build stage installs elan and the pinned toolchain and runs `scripts/dist.sh`, the final stage is `debian:bookworm-slim` with the executables only, a non-root user and no entrypoint.
- `wrappers/python/` (package `leanrdf`, Python ≥ 3.9, standard library only) and `wrappers/typescript/` (`@leanrdf/client`, Node.js ≥ 18, ESM, no runtime dependencies): `check`, `check_countermodel`, `impact`, `entail`, `validate`, `query`, `gate` and `policy_decide`, mapping arguments to flags exactly as `leanrdf-mcp` does, returning the verdict, exit code, theorem and the raw JSON; only exit 3 raises. Tests against the staged executables on `examples/`. Not published; manual publishing is documented.
- CI job `dist` (Linux): `scripts/dist.sh`, the smoke test and both wrappers' tests. `scripts/check_release.py`: the `dist` job, `check_release_workflow` and `check_distribution`.
- Docs: `site/content/docs/install.md`, README, `packages.md`, `cli.md`, CHANGELOG (Unreleased), `docs/ROADMAP.md`, the site roadmap.

## Capabilities

### New Capabilities

- `distribution`: the release executables, the tarball, running without a Lean toolchain, the release workflow, the container image, the language wrappers and their manual publishing.

### Modified Capabilities

None. The `release` capability's contract (versions, CI, tagged releases) is unchanged; `check_release.py` enforces the new files under `distribution`.

## Impact

**Roadmap:** F13 (`docs/ROADMAP.md` §5), after F3's MCP server.

**Code:** new `scripts/dist.sh`, `scripts/dist-smoke.sh`, `.github/workflows/release.yaml`, `Dockerfile`, `.dockerignore`, `wrappers/python/`, `wrappers/typescript/`; changed `.github/workflows/ci.yaml`, `scripts/check_release.py`, `.gitignore`.

**tg.md sections touched:**
- binding decisions: [[decisions#Layers as packages in one repository]], [[decisions#An MCP server package without Elpi]], [[decisions#The MCP server passes verdicts through]], [[decisions#Only input errors are tool errors]], [[decisions#One verdict vocabulary for every tool]];
- new decisions: *Release the checkers, not the Elpi tools*, *Statically linked executables in a tarball*, *Publish only on a tag push*, *A container image without an entrypoint*, *Wrappers spawn the command lines*;
- a new constraint: *No Lean toolchain to check*;
- new simplifications: *No Windows builds*, *No Elpi tools in the release*, *Wrappers not on PyPI or npm*;
- requirements added: [[openspec:distribution#Release executables]], [[openspec:distribution#Release tarball]], [[openspec:distribution#No Lean toolchain needed]], [[openspec:distribution#Release workflow]], [[openspec:distribution#Tag publishing]], [[openspec:distribution#Container image]], [[openspec:distribution#Language wrappers]], [[openspec:distribution#Wrapper verdicts]], [[openspec:distribution#Manual publishing]].

**Trusted base:** unchanged. The executables are the ones CI tests; stripping removes symbols only. The wrappers, like the MCP server's mapping, add no verdict or theorem.
