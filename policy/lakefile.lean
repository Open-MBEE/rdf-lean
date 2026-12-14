import Lake

open Lake DSL

/-- Certified policy decisions for agent tool calls: a minimal policy vocabulary checked with the
proven SHACL validator, match patterns whose RDFS entailment says that a rule applies, value
classes decided by comparison guards, and a decision function whose PERMIT, DENY and
INCONSISTENT outcomes are theorems. Within the fragment of `leanrdf-decide`, the decision is
total. It never searches: finders supply the evidence. -/
-- @tg: implements:: [[openspec:release#Policy decisions release]] {note: "version 0.9.0; tagged after the change is archived"}
-- @tg: implements:: [[openspec:release#Release version]]
package «leanrdf-policy» where
  testDriver := "policyTests"
  version := v!"0.11.0"
  description := "Certified PERMIT, DENY and NOT DECIDED for agent tool calls: a policy vocabulary, SHACL-checked policies, value classes, and decisions proven sound over RDFS."
  keywords := #["rdf", "rdfs", "policy", "odrl", "agents", "certificates", "verification"]
  homepage := "https://volland.github.io/rdf-lean/"
  license := "MIT OR Apache-2.0"
  licenseFiles := #["../LICENSE-MIT", "../LICENSE-APACHE"]
  leanOptions := #[⟨`autoImplicit, false⟩]

require leanrdf from ".."
require «leanrdf-shacl» from "../shacl"
require «leanrdf-check» from "../check"
require «leanrdf-decide» from "../decide"

@[default_target] lean_lib LeanRDFPolicy

lean_lib PolicyTests where
  globs := #[.andSubmodules `PolicyTests]

/-- `lake test`: builds the scenario tests (checked at build time) and runs the command-line
cases of `examples/policy-guard/`. -/
lean_exe policyTests where
  root := `PolicyTestsMain

/-- `lake exe leanrdf-policy decide|patterns|graph …`. -/
@[default_target] lean_exe «leanrdf-policy» where
  root := `PolicyMain
