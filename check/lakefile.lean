import Lake

open Lake DSL

/-- The certificate checker as a tool: the verified checker of the core, the OWL rules of
`leanrdf-owl`, the memory check of `leanrdf-statements`, and nothing that searches. Requires no
lean-elpi, so the program an agent or auditor installs to check certificates contains only
trusted code and the parsers. -/
package «leanrdf-check» where
  testDriver := "checkTests"
  version := v!"0.11.0"
  description := "Check LeanRDF certificates for simple, RDF, RDFS, OWL 2 RL and EL entailment, and memory certificates over statement records, with no search in the trusted tool."
  keywords := #["rdf", "certificates", "verification", "proof-checking", "agents"]
  homepage := "https://volland.github.io/rdf-lean/"
  license := "MIT OR Apache-2.0"
  licenseFiles := #["../LICENSE-MIT", "../LICENSE-APACHE"]
  leanOptions := #[⟨`autoImplicit, false⟩]

require leanrdf from ".."
require «leanrdf-owl» from "../owl"
-- @tg: implements:: [[openspec:certified-memory#Memory command line]] {note: "the memory check of leanrdf-statements"}
require «leanrdf-statements» from "../statements"

@[default_target] lean_lib LeanRDFCheck

/-- The recorded certificate corpus, read by the tests. -/
input_dir checkTestData where
  path := "CheckTests/data"
  text := true

lean_lib CheckTests where
  globs := #[.andSubmodules `CheckTests]
  needs := #[checkTestData]

/-- `lake test`: builds the scenario tests and runs the corpus through the command line. -/
lean_exe checkTests where
  root := `CheckTestsMain

/-- `lake exe leanrdf-check --data D --query Q --cert C [--rules R] [--json]`, or with
`--statements S.jsonl --view V` in place of `--data`, and `lake exe leanrdf-check impact …`. -/
@[default_target] lean_exe «leanrdf-check» where
  root := `CheckMain

/-- `lake exe leanrdf-io-bench STAGE FILE`: timings of parsing, digests and certificate JSON,
for `scripts/bench/bench.py`. A benchmark helper, not part of the trusted tool. -/
lean_exe «leanrdf-io-bench» where
  root := `IoBenchMain

/-- `lake exe leanrdf-datalog --rules R --data D --cert C [--out OUT.json]`: a certificate as a
CertifyingDatalog `GraphProblemInput`, for the `datalog` CI job
(`crosscheck/datalog/check-corpus.sh`). A cross-check helper, not part of the trusted tool. -/
lean_exe «leanrdf-datalog» where
  root := `DatalogMain
