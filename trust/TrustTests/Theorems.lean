import TrustAll
import TrustTests.Support

/-! The list of main theorems (`trust/theorems.json`). -/

namespace LeanRDF.Trust.Tests

open Lean Elab Command

-- @tg: verifies:: [[openspec:trust-manifest#Main theorem list#Every listed name resolves]] {level: unit}
#eval show CommandElabM Unit from do
  let root ← repoRoot
  let ts ← readTheorems (root / theoremsPath)
  let errs := checkTheorems (← getEnv) ts
  expect errs.isEmpty s!"theorems.json does not resolve: {errs}"
  -- a name that is not in the environment is named in the failure
  let bad := ts.push { name := `LeanRDF.Cert.no_such_theorem, package := "leanrdf",
                       claim := "-", requirement := "openspec:certificates#Checker soundness" }
  let errs := checkTheorems (← getEnv) bad
  expect (errs.size == 1 && (errs[0]!.splitOn "LeanRDF.Cert.no_such_theorem").length > 1)
    s!"a missing theorem is not reported: {errs}"
  -- so is a definition listed as a theorem, and a theorem listed under the wrong package
  let errs := checkTheorems (← getEnv) #[
    { name := `LeanRDF.Cert.checkQueryB, package := "leanrdf", claim := "-",
      requirement := "openspec:certificates#Checker" },
    { name := `LeanRDF.Cert.checkQuery_sound, package := "leanrdf-owl", claim := "-",
      requirement := "openspec:certificates#Checker soundness" }]
  expect (errs.size == 2) s!"a definition or a wrong package is not reported: {errs}"

-- @tg: verifies:: [[openspec:trust-manifest#Main theorem list#The comparator theorems are listed]] {level: unit}
#eval show CommandElabM Unit from do
  let root ← repoRoot
  let ts ← readTheorems (root / theoremsPath)
  let dir := root / "docs/perf-10x/paranoid/comparator/2e68357"
  let mut names : Array Name := #[]
  for d in ← dir.readDir do
    let j ← readJson (d.path / "comparator.json")
    for n in (← IO.ofExcept ((← IO.ofExcept (j.getObjVal? "theorem_names")).getArr?)) do
      let s ← IO.ofExcept n.getStr?
      -- `LeanRDF.Cert.Challenge.checkQuery_sound` is the copy of `LeanRDF.Cert.checkQuery_sound`
      names := names.push ((s.replace ".Challenge." ".").toName)
  expect (names.size == 17) s!"expected the 17 comparator theorems, read {names.size}"
  for n in names do
    expect (ts.any (·.name == n)) s!"{n} of the comparator run is not listed"
  expect (ts.any (·.name == `LeanRDF.Cert.checkQuery_sound) && ts.any (·.name == `LeanRDF.Canon.canonical_iso))
    "checkQuery_sound or canonical_iso is not listed"

end LeanRDF.Trust.Tests
