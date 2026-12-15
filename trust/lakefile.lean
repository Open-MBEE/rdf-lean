import Lake

open Lake DSL

/-- The trust-base manifest: which theorems LeanRDF claims, which axioms each rests on, which
declarations depend on `native_decide`, and which sources the trusted executables are built
from. It imports every proven package with its test library and reads the axioms with
`Lean.collectAxioms`, the function `#print axioms` runs. Requires every proven package and not
`leanrdf-elpi`, which is untrusted; nothing requires this package. -/
-- @tg: implements:: [[openspec:trust-manifest#Manifest generation]] {note: "the package and its targets"}
package «leanrdf-trust» where
  testDriver := "trustTests"
  version := v!"0.14.0"
  description := "A machine-readable trust-base manifest for LeanRDF: main theorems with their axioms, native_decide dependencies and source digests of the trusted tools."
  keywords := #["rdf", "verification", "trusted-base", "axioms", "audit"]
  homepage := "https://volland.github.io/rdf-lean/"
  license := "MIT OR Apache-2.0"
  licenseFiles := #["../LICENSE-MIT", "../LICENSE-APACHE"]
  leanOptions := #[⟨`autoImplicit, false⟩]

require leanrdf from ".."
require «leanrdf-owl» from "../owl"
require «leanrdf-sparql» from "../sparql"
require «leanrdf-shacl» from "../shacl"
require «leanrdf-statements» from "../statements"
require «leanrdf-check» from "../check"
require «leanrdf-gate» from "../gate"
require «leanrdf-decide» from "../decide"

/-- The generator: reads an environment, writes the manifest. Imports `Lean` and the core
(for `LeanRDF.Canon.sha256`) only; the proven packages are loaded at run time. -/
@[default_target] lean_lib LeanRDFTrust

/-- One module importing every library and test library of the proven packages. Building it
builds all of them; the generator loads it with `Lean.importModules`. -/
@[default_target] lean_lib TrustAll

/-- The fixtures and lock files read by the tests. -/
input_dir trustTestData where
  path := "TrustTests/data"
  text := true

lean_lib TrustTests where
  globs := #[.andSubmodules `TrustTests]
  needs := #[trustTestData]

/-- `lake test`: builds the scenario tests (checked at build time) and runs the generator on
the whole project. -/
lean_exe trustTests where
  root := `TrustTestsMain
  supportInterpreter := true

/-- `lake exe leanrdf-trust manifest [--out FILE] [--update-lock] | comparator --out DIR`. -/
@[default_target] lean_exe «leanrdf-trust» where
  root := `TrustMain
  supportInterpreter := true
