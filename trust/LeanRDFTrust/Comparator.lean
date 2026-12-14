import LeanRDFTrust.Theorems

/-!
# The comparator configuration

`lake comparator --paranoid` re-checks each main theorem against a hand-written `Challenge` copy
of its statement, under several kernels (`docs/perf-10x/paranoid/setup/`). The configuration is
written from `trust/theorems.json`, so the comparator run and the manifest claim the same
theorems. The challenge modules stay hand-written: they copy a base statement.
-/

namespace LeanRDF.Trust

open Lean

/-- The challenge copy of a theorem: `Challenge` inserted before its last component,
`LeanRDF.Cert.checkQuery_sound` ↦ `LeanRDF.Cert.Challenge.checkQuery_sound`. -/
def challengeName (n : Name) : Name :=
  match n with
  | .str p s => .str (.str p "Challenge") s
  | _ => n

/-- The directory of a package in the comparator layout: `root` for the core. -/
def comparatorDir (pkg : String) : String :=
  match packages.find? (·.name == pkg) with
  | some p => if p.dir == "." then "root" else p.dir
  | none => pkg

/-- The axioms the comparator permits, in the order of the existing configurations. -/
def comparatorAxioms : List String := ["propext", "Quot.sound", "Classical.choice"]

/-- A `comparator.json`, in the layout of `docs/perf-10x/paranoid/comparator/`. -/
def comparatorJson (names : List Name) : String :=
  let q (s : String) := "\"" ++ s ++ "\""
  let list (xs : List String) := ",\n".intercalate (xs.map fun x => "    " ++ q x)
  "{\n  \"challenge_module\": \"Challenge\",\n  \"solution_module\": \"Solution\",\n" ++
  "  \"theorem_names\": [\n" ++ list (names.map (toString ∘ challengeName)) ++ "\n  ],\n" ++
  "  \"permitted_axioms\": [\n" ++ list comparatorAxioms ++ "\n  ]\n}"

-- @tg: implements:: [[openspec:trust-manifest#Comparator configuration]]
/-- The configuration of every package with a listed theorem: its directory and its file. -/
def comparatorConfigs (ts : Array MainTheorem) : List (String × String) :=
  packages.filterMap fun p =>
    let names := (ts.filter (·.package == p.name)).toList.map (·.name)
    if names.isEmpty then none else some (comparatorDir p.name, comparatorJson names)

/-- Write `DIR/<package>/comparator.json` for every package with a listed theorem. -/
def writeComparator (ts : Array MainTheorem) (out : System.FilePath) : IO (List String) := do
  let mut written := []
  for (dir, body) in comparatorConfigs ts do
    IO.FS.createDirAll (out / dir)
    IO.FS.writeFile (out / dir / "comparator.json") body
    written := written ++ [(out / dir / "comparator.json").toString]
  return written

end LeanRDF.Trust
