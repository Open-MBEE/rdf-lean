import LeanRDFTrust
import TrustTests

/-! `lake test` for `leanrdf-trust`: the scenario tests run at build time (`TrustTests/`); this
driver runs the generator on the whole project, as the `trust` CI job does. -/

open Lean LeanRDF.Trust

-- @tg: verifies:: [[openspec:trust-manifest#Manifest generation#A manifest is written]] {level: integration}
/-- `leanrdf-trust manifest --out m.json` exits 0, and `m.json` validates against the schema and
has one entry per listed theorem and per trusted executable. -/
unsafe def manifestIsWritten : IO (Array String) := do
  let out := ".lake/test-trust-manifest.json"
  let code ← run ["manifest", "--out", out]
  if code != 0 then return #[s!"leanrdf-trust manifest exited {code}"]
  let root ← findRoot "."
  let m ← readJson out
  let schema ← readJson (root / schemaPath)
  let mut errs := validate schema schema m
  let ts ← readTheorems (root / theoremsPath)
  let theorems := ((m.getObjValD "theorems").getArr?.toOption.getD #[])
  let exes := ((m.getObjValD "executables").getArr?.toOption.getD #[])
  if theorems.size != ts.size then errs := errs.push s!"{theorems.size} theorems for {ts.size} listed"
  if exes.size != trustedExecutables.length then errs := errs.push s!"{exes.size} executables"
  -- the schema rejects what it should: a missing field and an unknown one
  if (validate schema schema (m.setObjVal! "extra" 1)).isEmpty then errs := errs.push "an extra field passes"
  if (validate schema schema (Json.mkObj [("manifestVersion", 1)])).isEmpty then
    errs := errs.push "a manifest without fields passes"
  return errs

unsafe def main : IO UInt32 := do
  let errs ← manifestIsWritten
  for e in errs do IO.eprintln s!"FAIL {e}"
  IO.println s!"trust tests: {if errs.isEmpty then "ok" else s!"{errs.size} failure(s)"}"
  return if errs.isEmpty then 0 else 1
