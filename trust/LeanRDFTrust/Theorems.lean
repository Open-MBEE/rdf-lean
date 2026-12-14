import LeanRDFTrust.Project

/-!
# The list of main theorems

`trust/theorems.json` is the project's claim: each entry names a theorem, its package, the claim
in one line and the requirement it implements. The list is written on purpose and reviewed;
this module reads it and checks that it cannot go stale.
-/

namespace LeanRDF.Trust

open Lean

/-- One entry of `trust/theorems.json`. -/
structure MainTheorem where
  name : Name
  package : String
  claim : String
  requirement : String
  deriving Inhabited, Repr

def MainTheorem.ofJson (j : Json) : Except String MainTheorem := do
  let name ← j.getObjValAs? String "name"
  return { name := name.toName, package := ← j.getObjValAs? String "package",
           claim := ← j.getObjValAs? String "claim", requirement := ← j.getObjValAs? String "requirement" }

/-- Parse the contents of `theorems.json`. -/
def parseTheorems (j : Json) : Except String (Array MainTheorem) := do
  let arr ← (← j.getObjVal? "theorems").getArr?
  arr.mapM MainTheorem.ofJson

def readTheorems (path : System.FilePath) : IO (Array MainTheorem) := do
  match parseTheorems (← readJson path) with
  | .ok ts => return ts
  | .error e => throw (IO.userError s!"{path}: {e}")

-- @tg: implements:: [[openspec:trust-manifest#Main theorem list]]
/-- The problems of the list in `env`: a name that is not a theorem, a theorem of another
package than the one listed, a requirement not of the form `openspec:<capability>#<Requirement>`,
a name listed twice. Empty when the list is sound. -/
def checkTheorems (env : Environment) (ts : Array MainTheorem) : Array String := Id.run do
  let mut errs := #[]
  let mut seen : NameSet := {}
  for t in ts do
    if seen.contains t.name then errs := errs.push s!"{t.name}: listed twice"
    seen := seen.insert t.name
    match env.find? t.name with
    | some (.thmInfo _) =>
      match (moduleOf? env t.name).bind packageOf? with
      | some p =>
        if p.name != t.package then
          errs := errs.push s!"{t.name}: in package {p.name}, listed under {t.package}"
      | none => errs := errs.push s!"{t.name}: not in a module of a proven package"
    | some _ => errs := errs.push s!"{t.name}: not a theorem"
    | none => errs := errs.push s!"{t.name}: no such declaration"
    unless t.requirement.startsWith "openspec:" && (t.requirement.splitOn "#").length == 2 do
      errs := errs.push s!"{t.name}: requirement `{t.requirement}` is not openspec:<capability>#<Requirement>"
  return errs

end LeanRDF.Trust
