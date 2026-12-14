## 1. Closure and theorems

- [x] 1.1 `sparql/LeanRDFSparql/Entail/Closure.lean`: `closure`, `closure_entails`, `closure_entails_triple`, `bgp_entailed`, `positive_entailed`, `withDefault`, `regimeGraph`, `executeRegimeRows`, `regimeRows_answer`; annotate with `@tg: implements:: [[openspec:sparql-entailment#Certified closure]]` and `[[openspec:sparql-entailment#Regime soundness]]`
- [x] 1.2 `sparql/LeanRDFSparql/Entail/Complete.lean`: `saturate_mono`, `VocabComplete`, `vocabComplete?`, `vocabComplete?_iff`, `fragment_of_vocab`, `closure_complete`, `bgp_complete`; annotate with `@tg: implements:: [[openspec:sparql-entailment#Completeness on the fragment]]`
- [x] 1.3 `sparql/LeanRDFSparql/Run.lean`: `answerOf`, shared by `executeWith` and the regime command

## 2. Command line

- [x] 2.1 `sparql/LeanRDFSparql/Entail/Run.lean`: `--regime`, `--axioms`, the regime verdict, `completeness`; annotate with `@tg: implements:: [[openspec:sparql-entailment#Regime command line]]` and `[[openspec:sparql-entailment#Domain rules in a regime query]]`
- [x] 2.2 `sparql/lakefile.lean`: require `leanrdf-decide`, the library `LeanRDFSparqlEntail`; `SparqlMain.lean` calls `SparqlEntail.runCommand`

## 3. MCP and wrappers

- [x] 3.1 `mcp/LeanRDFMcp/Tools.lean`: `regime` and `axioms` for `query`; MCP tests; `examples/mcp` session re-recorded
- [x] 3.2 Python and TypeScript `query`: `regime` and `axioms`; wrapper tests

## 4. Tests, example and trust

- [x] 4.1 `sparql/SparqlTests/Entail.lean`: `#print axioms` pins and scenarios, each with `@tg: verifies::` on its scenario
- [x] 4.2 `examples/sparql-entailment/` with recorded outputs, `scripts/examples.sh sparql-entailment` (annotated with `@tg: implements:: [[openspec:sparql-entailment#Entailment example]]`), CI step
- [x] 4.3 The new theorems in `trust/theorems.json`, `TrustAll.lean`, the executable's theorems; `trust/manifest.lock.json` regenerated

## 5. Docs and graph

- [x] 5.1 `site/content/docs/sparql-entailment.md`, `cli.md`, `mcp.md`, CHANGELOG, ROADMAP status
- [x] 5.2 `tg.md`: the decisions, the constraint, the simplifications and the change, as typed sections with `motivated_by`, `constrains`, `deviates_from` and `explained_by` edges; `sparql-entailment` in the `openspec:` frontmatter of the SPARQL section
- [x] 5.3 Run `tg check`, `tg ontology check` and `tg trace sparql-entailment --gaps` and close every gap
