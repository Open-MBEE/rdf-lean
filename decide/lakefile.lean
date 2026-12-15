import Lake

open Lake DSL

/-- The decision procedure for simple, RDF and RDFS entailment: saturation in Lean, certificates
and countermodels from the closure, checked by the trusted checkers of `leanrdf-check`, and a
completeness theorem on a decidable fragment. Requires neither lean-elpi nor any other search
engine, and adds nothing to the trusted checker. -/
package «leanrdf-decide» where
  testDriver := "decideTests"
  version := v!"0.14.0"
  description := "Decide simple, RDF and RDFS entailment with checked evidence, complete on a stated fragment."
  keywords := #["rdf", "rdfs", "entailment", "decision-procedure", "verification"]
  homepage := "https://volland.github.io/rdf-lean/"
  license := "MIT OR Apache-2.0"
  licenseFiles := #["../LICENSE-MIT", "../LICENSE-APACHE"]
  leanOptions := #[⟨`autoImplicit, false⟩]

require leanrdf from ".."
require «leanrdf-check» from "../check"

@[default_target] lean_lib LeanRDFDecide

lean_lib DecideTests where
  globs := #[.andSubmodules `DecideTests]

/-- `lake test`: builds the scenario tests. -/
lean_exe decideTests where
  root := `DecideTestsMain

/-- `lake exe leanrdf-decide --data D --query Q [--rules simple|rdf|rdfs] [--json]`. -/
@[default_target] lean_exe «leanrdf-decide» where
  root := `DecideMain
