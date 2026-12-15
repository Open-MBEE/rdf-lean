import Lake

open Lake DSL

/-- SPARQL 1.1 for LeanRDF: the algebra, its semantics and a reference evaluator proven to
compute it. Kept apart from `leanrdf` so that the core package stays small. -/
package «leanrdf-sparql» where
  testDriver := "SparqlTests"
  version := v!"0.13.1"
  description := "SPARQL 1.1 algebra semantics and a proven reference evaluator for LeanRDF."
  keywords := #["rdf", "sparql", "semantics", "verification"]
  homepage := "https://volland.github.io/rdf-lean/"
  license := "MIT OR Apache-2.0"
  licenseFiles := #["../LICENSE-MIT", "../LICENSE-APACHE"]
  leanOptions := #[⟨`autoImplicit, false⟩]

require leanrdf from ".."
/- The entailment regimes (`LeanRDFSparql.Entail`) read the saturation of `leanrdf-decide`.
`LeanRDFSparql` imports nothing of it, so a user of the algebra and the evaluator builds no
module of `leanrdf-decide`, `leanrdf-check`, `leanrdf-owl` or `leanrdf-statements`. -/
require «leanrdf-decide» from "../decide"

@[default_target] lean_lib LeanRDFSparql

/-- SPARQL under the RDF and RDFS entailment regimes (F10): the evaluator over the certified
closure of `leanrdf-decide`, its soundness and its completeness on the fragment. -/
@[default_target] lean_lib LeanRDFSparqlEntail where
  roots := #[`LeanRDFSparql.Entail]

/-- The vendored W3C SPARQL 1.1 tests, read by `SparqlTests.W3C` at build time. -/
input_dir sparqlTestData where
  path := "SparqlTests/data"
  text := true

lean_lib SparqlTests where
  globs := #[.andSubmodules `SparqlTests]
  needs := #[sparqlTestData]

/-- `lake exe leanrdf-sparql query --location FILE --query Q [--results-format F]
[--regime simple|rdf|rdfs] [--axioms RULES.n3] [--json]`. -/
lean_exe «leanrdf-sparql» where
  root := `SparqlMain
