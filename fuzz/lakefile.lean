import Lake

open Lake DSL

/-- Differential and mutation testing for LeanRDF: seeded generators for N-Triples, N-Quads,
Turtle, TriG, RDF/XML and SPARQL, oracles against oxilite and against LeanRDF itself, and
certificate mutation testing for `leanrdf-check`. Test tooling: no trusted tool requires it. -/
package «leanrdf-fuzz» where
  testDriver := "fuzzTests"
  version := v!"0.14.0"
  description := "Seeded differential fuzzing of the LeanRDF parsers against oxilite, and certificate mutation testing for leanrdf-check."
  keywords := #["rdf", "fuzzing", "differential-testing", "testing"]
  homepage := "https://volland.github.io/rdf-lean/"
  license := "MIT OR Apache-2.0"
  licenseFiles := #["../LICENSE-MIT", "../LICENSE-APACHE"]
  leanOptions := #[⟨`autoImplicit, false⟩]

require leanrdf from ".."
require «leanrdf-sparql» from "../sparql"
require «leanrdf-check» from "../check"

@[default_target] lean_lib LeanRDFFuzz

lean_lib FuzzTests where
  globs := #[.andSubmodules `FuzzTests]

/-- `lake test`: corpus replay, the fixed-seed push budget and the scenario tests. -/
lean_exe fuzzTests where
  root := `FuzzTestsMain

/-- `lake exe leanrdf-fuzz parsers|certs|replay [options]`. -/
@[default_target] lean_exe «leanrdf-fuzz» where
  root := `FuzzMain
