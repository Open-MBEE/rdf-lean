## 1. Script

- [x] 1.1 `scripts/assurance.py`: the trust manifest (generated, given or the lock), its summary, the simplifications, the W3C report from the pinned counts with the index cross-check and the SHACL run, release digests, templates, `index.json`, the reproducible tarball; annotate each part with `@tg: implements::` on its requirement
- [x] 1.2 `scripts/assurance/`: `README.md`, `provenance.md`, `reproducibility.md`, `compliance-mapping.md` templates
- [x] 1.3 `scripts/test_assurance.py`: dry run, wrong version, every suite, SHACL log, pinned counts, index disagreement, simplifications, tarball reproducibility, compliance scope, release digests; each test with `@tg: verifies::` on its scenario

## 2. Release and CI

- [x] 2.1 `.github/workflows/release.yaml`: the step "Assurance pack (Linux only)" after the smoke test, `--version "$TAG"` when publishing; timeout 180
- [x] 2.2 `.github/workflows/ci.yaml`: `scripts/test_assurance.py` in `core`; a dry-run pack in `trust` from the generated manifest, uploaded as `assurance-pack`
- [x] 2.3 `scripts/check_release.py`: `check_assurance_pack`

## 3. Measure

- [x] 3.1 Run the script end to end for 0.11.0; build the pack twice and compare the tarballs
- [x] 3.2 Build `scripts/dist.sh` twice (worktree, fresh clone) and compare the executables and tarballs; record the result in `reproducibility.md`

## 4. Docs and graph

- [x] 4.1 `site/content/docs/assurance.md`, a link from `testing.md`, README, CHANGELOG (Unreleased), ROADMAP status
- [x] 4.2 `tg.md`: the decisions, the simplifications and the change, as typed sections with `motivated_by`, `deviates_from`, `explained_by` and `introduced_by` edges
- [x] 4.3 Run `tg check`, `tg ontology check`, `openspec validate add-assurance-pack --strict`, `python3 scripts/check_release.py`, `python3 site/build.py`
