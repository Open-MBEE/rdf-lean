## 1. Tarball

- [x] 1.1 Check the `lean_exe` names in the lakefiles: `leanrdf-check`, `leanrdf-decide`, `leanrdf-shacl`, `leanrdf-sparql`, `leanrdf-gate`, `leanrdf-policy`, `leanrdf-sg`, `leanrdf-mcp`; the Elpi, test, bench, fuzz and trust executables stay out
- [x] 1.2 Check the linkage of a built executable (`otool -L` on macOS, `ldd` in the image build): system libraries only, so nothing of the toolchain is shipped
- [x] 1.3 `scripts/dist.sh`: version from `LeanRDF.release`, build, strip (ad hoc signature on macOS), linkage check, licences, README, `SHA256SUMS`, tarball and `.sha256`; annotate `[[openspec:distribution#Release executables]]`, `[[openspec:distribution#Release tarball]]` and `[[openspec:distribution#No Lean toolchain needed]]`
- [x] 1.4 `scripts/dist-smoke.sh`: unpack outside the repository, `env -i PATH=/usr/bin:/bin`, every executable, a real check, a decision, a validation, a query, an input error and an MCP session; annotate `[[openspec:distribution#No Lean toolchain needed#The executables run with an empty environment]]`
- [x] 1.5 Run both on macOS arm64

## 2. Workflow and image

- [x] 2.1 `.github/workflows/release.yaml`: tag `v*` and `workflow_dispatch` (`dry_run`, default true); matrix `ubuntu-latest`, `macos-latest`; `leanprover/lean-action@v1` as in CI; tag check; artifacts; on a tag push only provenance, `gh release upload` of the tarballs and `SHA256SUMS`, and the image push
- [x] 2.2 `Dockerfile` (multi-stage, `debian:bookworm-slim`, non-root, no entrypoint) and `.dockerignore`; build and run it locally
- [x] 2.3 `scripts/check_release.py`: `check_release_workflow` (triggers, publish conditions, permissions, Node 24 majors) and `check_distribution` (files, executables, versions, no runtime dependencies or publish scripts); annotate `[[openspec:distribution#Release workflow]]` and its scenarios

## 3. Wrappers

- [x] 3.1 `wrappers/python/`: `leanrdf` with `Verdict`, `LeanRDFInputError`, `LeanRDFNotFoundError`, `command_line`, `call` and the eight functions, `pyproject.toml` (setuptools, Python ≥ 3.9); annotate `[[openspec:distribution#Language wrappers]]`
- [x] 3.2 `wrappers/typescript/`: `@leanrdf/client`, ESM, `execFile`, typed arguments and results, TypeScript the only development dependency (Node declarations in `src/node.d.ts`)
- [x] 3.3 Tests (unittest, `node --test`): the MCP server's argument-mapping expectations, bad arguments, a missing executable, and every tool on `examples/`, skipped without executables; annotate each with `verifies:: [[openspec:distribution#Language wrappers#…]]`
- [x] 3.4 READMEs with manual publishing; no publishing workflow; annotate `[[openspec:distribution#Manual publishing]]`

## 4. CI and docs

- [x] 4.1 CI job `dist`: `scripts/dist.sh`, `scripts/dist-smoke.sh`, the Python and TypeScript tests against the staged executables; `check_release.py` checks the job
- [x] 4.2 `site/content/docs/install.md`; README; `packages.md`, `cli.md`; CHANGELOG (Unreleased); `docs/ROADMAP.md`; `site/content/roadmap.md`; `.gitignore` for `dist/` and the wrappers' build outputs

## 5. tg.md

- [x] 5.1 Decisions *Release the checkers, not the Elpi tools*, *Statically linked executables in a tarball*, *Publish only on a tag push*, *A container image without an entrypoint*, *Wrappers spawn the command lines*; `distribution` in the `openspec:` frontmatter of `decisions.md`
- [x] 5.2 Constraint *No Lean toolchain to check*; simplifications *No Windows builds*, *No Elpi tools in the release*, *Wrappers not on PyPI or npm*
- [x] 5.3 `add-distribution` in `tg.md/changes.md`
- [x] 5.4 `tg check`, `tg ontology check`, `tg trace distribution --gaps`, `openspec validate add-distribution --strict`
