import Lake

open Lake DSL

/-- The write gate: admission control for agent writes to a statement-graph memory. A delta is
admitted only when the post-state conforms to the shapes (proven SHACL validator), every derived
triple carries a certificate the verified checker accepts against the post-state, and no supplied
clash certificate is accepted; under `require-model`, a model of the post-state is also checked.
It never searches: finders supply the certificates. -/
-- @tg: implements:: [[openspec:release#Write gate release]]
-- @tg: implements:: [[openspec:release#Release version]]
package «leanrdf-gate» where
  testDriver := "gateTests"
  version := v!"0.13.0"
  description := "Admission control for agent writes: SHACL on the post-state, certified derivations, clash and model checks, and statement records with provenance, proven."
  keywords := #["rdf", "shacl", "certificates", "agents", "memory", "verification"]
  homepage := "https://volland.github.io/rdf-lean/"
  license := "MIT OR Apache-2.0"
  licenseFiles := #["../LICENSE-MIT", "../LICENSE-APACHE"]
  leanOptions := #[⟨`autoImplicit, false⟩]

require leanrdf from ".."
require «leanrdf-shacl» from "../shacl"
require «leanrdf-statements» from "../statements"
require «leanrdf-check» from "../check"

@[default_target] lean_lib LeanRDFGate

lean_lib GateTests where
  globs := #[.andSubmodules `GateTests]

/-- `lake test`: builds the scenario tests (checked at build time) and runs the command-line
cases of `examples/write-gate/`. -/
lean_exe gateTests where
  root := `GateTestsMain

/-- `lake exe leanrdf-gate admit …`. -/
@[default_target] lean_exe «leanrdf-gate» where
  root := `GateMain
