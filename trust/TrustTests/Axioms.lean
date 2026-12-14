import TrustAll
import TrustTests.Support

/-! Theorem axioms and `native_decide` dependencies. -/

namespace LeanRDF.Trust.Tests

open Lean Elab Command

-- @tg: verifies:: [[openspec:trust-manifest#Theorem axioms#checkQuery_sound is clean]] {level: unit}
#eval show CommandElabM Unit from do
  let t : MainTheorem :=
    { name := `LeanRDF.Cert.checkQuery_sound, package := "leanrdf", claim := "-",
      requirement := "openspec:certificates#Checker soundness" }
  let j ← theoremEntry (← getEnv) t
  let axs ← IO.ofExcept (j.getObjValAs? (Array String) "axioms")
  expect (axs == #["Classical.choice", "Quot.sound", "propext"]) s!"axioms {axs}"
  expect ((j.getObjValAs? Bool "clean").toOption == some true) "checkQuery_sound is not marked clean"
  expect ((j.getObjValAs? String "file").toOption == some "LeanRDF/Cert/Check.lean") s!"file {j.compress}"
  -- `clean` is exactly "among the three"
  expect (!isClean #[`propext, `sorryAx]) "sorryAx counted as clean"
  expect (isClean #[`propext]) "propext alone not clean"

-- @tg: verifies:: [[openspec:trust-manifest#native_decide dependencies#A countermodel test depends on native_decide]] {level: unit}
#eval show CommandElabM Unit from do
  let native ← nativeDecls (← getEnv) (← repoRoot)
  match native.find? (·.name == `LeanRDF.Tests.Countermodels.pets_not_tom_dog) with
  | none => throwError "pets_not_tom_dog is not in nativeDecide"
  | some e =>
    expect (e.file == "Tests/Model/Countermodels.lean") s!"file {e.file}"
    expect (e.reasons == #["hash-index"]) s!"reasons {e.reasons}"
    expect (e.line > 0) "no line"
  -- it depends indirectly too: the RDF form reuses the RDFS theorem
  expect (native.any (·.name == `LeanRDF.Tests.Countermodels.pets_not_tom_dog_rdf))
    "an indirect use is not found"
  -- both name forms count
  expect (isNativeAxiom `Lean.ofReduceBool) "Lean.ofReduceBool is not a native_decide axiom"
  expect (isNativeAxiom "t._native.native_decide.ax_1_1".toName) "the 4.37 form is not a native_decide axiom"
  expect (!isNativeAxiom `propext) "propext counted as native_decide"

-- @tg: verifies:: [[openspec:trust-manifest#native_decide dependencies#A docstring mention is not a dependency]] {level: unit}
#eval show CommandElabM Unit from do
  let native ← nativeDecls (← getEnv) (← repoRoot)
  expect (!native.any (·.name == `LeanRDF.Cert.checkQueryB)) "checkQueryB is listed"
  let doc ← findDocString? (← getEnv) `LeanRDF.Cert.checkQueryB
  expect (((doc.getD "").splitOn "native_decide").length > 1)
    "the docstring of checkQueryB no longer mentions native_decide: pick another example"
  -- the text scan ignores comments
  expect (!mentionsNative (codeLines "-- by native_decide\n/-- uses native_decide -/")[0]!) "comment"
  expect (mentionsNative "  exact (by native_decide)") "a use is not seen"

end LeanRDF.Trust.Tests

/-! This change promises no new theorem. The pin below fails here first when a toolchain
renames the auxiliary axiom that `native_decide` adds. -/

/--
info: 'LeanRDF.Tests.Countermodels.pets_not_tom_dog' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 LeanRDF.Tests.Countermodels.pets_not_tom_dog._native.native_decide.ax_1_1]
-/
#guard_msgs in
#print axioms LeanRDF.Tests.Countermodels.pets_not_tom_dog
