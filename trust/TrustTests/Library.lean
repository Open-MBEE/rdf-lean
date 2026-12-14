import TrustTests.Support

/-! The library axiom check, on a fixture library (`TrustTests/data/FixtureLibrary.lean.in`)
elaborated into a scratch environment, not by breaking the real library. -/

namespace LeanRDF.Trust.Tests

open Lean Elab Command

/-- The violations of the fixture library: its declarations, all taken as library code. It is
elaborated on a fresh import of `Init`, not on the environment of this file, whose kernel
checking is still running while the test runs. -/
def fixtureViolations : CommandElabM (Array Violation) := do
  let src ← IO.FS.readFile "TrustTests/data/FixtureLibrary.lean.in"
  initSearchPath (← findSysroot)
  unsafe enableInitializersExecution
  let env₀ ← importModules #[{ module := `Init }] {} (loadExts := true)
  let opts := Elab.async.set {} false
  let (env, _) ← Lean.Elab.process src env₀ opts (fileName := "FixtureLibrary.lean")
  let decls := env.constants.map₂.toList.filterMap fun (c, _) =>
    if c.getRoot == `Fixture then some (c, `FixtureLibrary) else none
  libraryViolations decls.toArray (fun _ => true) (axiomsOf env)

-- @tg: verifies:: [[openspec:trust-manifest#Library axiom check#A sorry in the library fails the run]] {level: unit}
#eval show CommandElabM Unit from do
  let vs ← fixtureViolations
  expect (vs.any fun v => v.decl == `Fixture.with_sorry && v.axioms.contains `sorryAx)
    s!"with_sorry is not reported with sorryAx: {vs.map (·.render)}"
  expect (!vs.any (·.decl == `Fixture.fine)) "a clean theorem is reported"

-- @tg: verifies:: [[openspec:trust-manifest#Library axiom check#native_decide in the library fails the run]] {level: unit}
#eval show CommandElabM Unit from do
  let vs ← fixtureViolations
  expect (vs.any fun v => v.decl == `Fixture.with_native && v.axioms.any isNativeAxiom)
    s!"with_native is not reported with its native_decide axiom: {vs.map (·.render)}"
  -- test modules are exempt: the same declarations under a test-module predicate pass
  let none ← libraryViolations (vs.map fun v => (v.decl, `FixtureTests)) isLibraryModule
    (fun _ => pure #[`sorryAx])
  expect none.isEmpty "a test module is checked"

end LeanRDF.Trust.Tests
