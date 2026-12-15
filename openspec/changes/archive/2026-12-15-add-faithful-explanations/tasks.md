## 1. Library

- [x] 1.1 `LeanRDF/Cert/Minimize.lean`: `keptBelow`, `rankTable`, `renumber`, `markNeeded`, `Certificate.minimize`; `checkNodes_renumber`, `checkNodes_spec`, `markNeeded_closed`, `markNeeded_used`
- [x] 1.2 `minimize_accepted`, `minimize_accepted_clash`, `minimize_length_le`, `minimize_node`, `minimize_used`
- [x] 1.3 `LeanRDF/Cert/Explain.lean`: `Step`, `Goal`, `Explanation`, `explanationOf`; `explain_faithful`, `explain_faithful_clash`
- [x] 1.4 `Tests/Cert/Minimize.lean`: minimization, reachability, a kernel proof through `minimize_accepted`, explanations, `#print axioms` pins

## 2. Command lines

- [x] 2.1 `leanrdf-check --minimize [--out FILE]`, with `--emit-envelope` writing the minimized certificate; the minimization is checked again
- [x] 2.2 `leanrdf-check --explain`: text tree and JSON `explanation`; refutations by the model; none for a rejected certificate (`check/LeanRDFCheck/Explain.lean`)
- [x] 2.3 `leanrdf-decide --explain`
- [x] 2.4 Check tests: minimize and explain on the corpus, clash certificates, input errors, unchanged output without the flags

## 3. Agent surface

- [x] 3.1 MCP: the `explain` tool, `minimize` and `out` on `check`, the Boolean kind; tests; the recorded session's `tools/list`
- [x] 3.2 Python and TypeScript: `explain`, `minimize`, `out`; tests against `scripts/dist.sh` executables

## 4. Example, trust and docs

- [x] 4.1 `examples/explanations/` with recorded outputs, `scripts/examples.sh explanations`, a step in the `decide` CI job
- [x] 4.2 The new theorems in `trust/theorems.json`; `trust/manifest.lock.json` regenerated
- [x] 4.3 Docs: the site page, `cli.md`, `mcp.md`, `CHANGELOG.md`, `docs/ROADMAP.md`; `tg.md` decisions, simplifications and the change entry
- [x] 4.4 Measure whether `classify` needs Elpi; record it as left out
