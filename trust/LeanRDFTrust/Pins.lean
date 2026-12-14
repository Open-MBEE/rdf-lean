import LeanRDFTrust.Project

/-!
# The hand-written pins

The `#print axioms` checks under `#guard_msgs` in the test files stay: they fail fast in the
package that changed. The `trust` job reads them and checks that each agrees with what
`collectAxioms` reports, so the pins and the manifest cannot drift apart.
-/

namespace LeanRDF.Trust

open Lean

/-- One pin: the test file, the declaration and the axioms its expected message names. -/
structure Pin where
  file : String
  name : Name
  axioms : Array Name
  deriving Inhabited, Repr, BEq

/-- Collapse every run of whitespace to one space. -/
def squash (s : String) : String :=
  " ".intercalate ((s.split Char.isWhitespace).toList.map (·.toString) |>.filter (· ≠ ""))

/-- The pins of one source file: every `/-- info: … -/` docstring directly followed by
`#guard_msgs`, with each `'X' depends on axioms: [..]` or `'X' does not depend on any axioms`
of its message. -/
def parsePins (file src : String) : Array Pin := Id.run do
  let mut out := #[]
  for chunk in ((src.replace "/--\ninfo:" "/-- info:").splitOn "/-- info:").drop 1 do
    let parts := chunk.splitOn "-/"
    let some msg := parts[0]? | continue
    let rest := "-/".intercalate (parts.drop 1)
    unless rest.trimAscii.toString.startsWith "#guard_msgs" do continue
    let msg := squash msg
    for piece in (msg.splitOn "'").toArray.zipIdx do
      let (txt, i) := piece
      -- odd pieces are quoted names; the next piece says what they depend on
      if i % 2 == 1 then
        let after := ((msg.splitOn "'")[i+1]?).getD ""
        if after.startsWith " depends on axioms: [" then
          let inner := ((after.drop " depends on axioms: [".length).toString.splitOn "]")[0]!
          let axs := (inner.splitOn ",").map (·.trimAscii.toString) |>.filter (· ≠ "")
          out := out.push { file, name := txt.toName, axioms := (axs.map String.toName).toArray }
        else if after.startsWith " does not depend on any axioms" then
          out := out.push { file, name := txt.toName, axioms := #[] }
  return out

/-- Every pin in the test libraries of the proven packages, file by file. -/
def readPins (root : System.FilePath) : IO (Array Pin) := do
  let mut out := #[]
  for p in packages do
    let base := if p.dir == "." then root else root / p.dir
    let dir := base / p.tests.toString
    if ← dir.isDir then
      let files := (← dir.walkDir).filter (·.extension == some "lean")
      for f in files.qsort (·.toString < ·.toString) do
        let rel := "/".intercalate ((f.components.drop root.components.length))
        out := out ++ parsePins rel (← IO.FS.readFile f)
  return out

-- @tg: implements:: [[openspec:trust-manifest#Pins agree with the manifest]]
/-- The disagreements between the pins and the environment: a pinned declaration that does not
exist, or whose axioms differ from its pin. `axiomsOf` is `collectAxioms`, the same function the
manifest uses for its theorems. A pin in a file named `Axioms.lean` must also name a listed main
theorem (`listed`). -/
def checkPins (pins : Array Pin) (exists? : Name → Bool) (axiomsOf : Name → IO (Array Name))
    (listed : Name → Bool) : IO (Array String) := do
  let mut errs := #[]
  for p in pins do
    unless exists? p.name do
      errs := errs.push s!"{p.file}: pinned {p.name} does not exist"; continue
    let actual := sortNames (← axiomsOf p.name)
    let pinned := sortNames p.axioms
    if actual != pinned then
      errs := errs.push s!"{p.file}: {p.name} is pinned with [{", ".intercalate (pinned.toList.map toString)}] but depends on [{", ".intercalate (actual.toList.map toString)}]"
    if p.file.endsWith "/Axioms.lean" && !listed p.name then
      errs := errs.push s!"{p.file}: {p.name} is pinned in an Axioms.lean but not listed in trust/theorems.json"
  return errs

end LeanRDF.Trust
