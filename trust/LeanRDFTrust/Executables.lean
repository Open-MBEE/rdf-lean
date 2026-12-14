import LeanRDFTrust.Digest
import LeanRDFTrust.Project

/-!
# The trusted executables and what they are built from

The five executables whose verdicts stand for theorems. For each, the generator follows the
`import` lines of its root module within the project and records every source file with its
SHA-256. The untrusted finders (`leanrdf-demo`, `leanrdf-oxilite`, `leanrdf-classify`,
`leanrdf-decide`) and the benchmark and cross-check helpers are not listed.
-/

namespace LeanRDF.Trust

open Lean

/-- A trusted executable: its Lake name, its package directory, its root module and the main
theorems its verdicts stand for. -/
structure Executable where
  name : String
  dir : String
  root : Name
  standsFor : List Name
  deriving Inhabited

def trustedExecutables : List Executable := [
  ⟨"leanrdf-check", "check", `CheckMain,
    [`LeanRDF.Check.checkRegime_sound, `LeanRDF.Cert.checkClash_sound_rdfs,
     `LeanRDF.Cert.checkClash_sound_owl, `LeanRDF.Model.checkCountermodel_sound_rdfs]⟩,
  ⟨"leanrdf-sparql", "sparql", `SparqlMain,
    [`LeanRDF.Sparql.runQuery_answer, `LeanRDF.SparqlEntail.regimeRows_answer,
     `LeanRDF.SparqlEntail.bgp_entailed, `LeanRDF.SparqlEntail.bgp_complete]⟩,
  ⟨"leanrdf-shacl", "shacl", `ShaclMain,
    [`LeanRDF.Shacl.validate_conforms, `LeanRDF.Shacl.validate_sound]⟩,
  ⟨"leanrdf-sg", "statements", `SgMain,
    [`LeanRDF.Statements.decode_toRDF, `LeanRDF.Statements.toRDF_decode,
     `LeanRDF.Statements.StatementGraph.criterion]⟩,
  ⟨"leanrdf-gate", "gate", `GateMain,
    [`LeanRDF.Gate.admit_conforms, `LeanRDF.Gate.admit_derived,
     `LeanRDF.Gate.admit_consistent, `LeanRDF.Gate.reject_sound]⟩]

/-- The modules named by the header of a Lean file: `import`, `public import`, `import all`,
`meta import` and their combinations, up to the first line of code. -/
def headerImports (src : String) : Array Name := Id.run do
  let mut out := #[]
  let mut depth := 0
  for line in src.splitOn "\n" do
    let t := line.trimAscii.toString
    if depth > 0 then
      if (t.splitOn "-/").length > 1 then depth := 0
      continue
    if t.isEmpty || t.startsWith "--" || t == "module" || t == "prelude" then continue
    if t.startsWith "/-" then
      if (t.splitOn "-/").length == 1 then depth := 1
      continue
    let ws := (t.splitOn " ").filter (· ≠ "")
    let ws := ws.dropWhile fun w => w == "public" || w == "meta" || w == "private"
    match ws with
    | "import" :: rest =>
      for w in rest.filter (· ≠ "all") do out := out.push w.toName
    | _ => return out
  return out

/-- The file of a module of the project, library, test library or executable root, relative to
the repository root, if it exists. `exeDir` is where the executable roots live. -/
def projectFile? (root : System.FilePath) (exeDir : String) (m : Name) : IO (Option String) := do
  if let some f := moduleFile? m then
    return if ← (root / f).pathExists then some f else none
  let f := joinRel exeDir (modulePath m)
  return if ← (root / f).pathExists then some f else none

/-- The source files an executable is built from: its root and every project module it imports,
directly or not, sorted by path. Modules outside the project (`Init`, `Std`, `Lean`) are left out:
they come with the toolchain the manifest names. -/
partial def importClosure (root : System.FilePath) (e : Executable) : IO (Array String) := do
  let mut seen : Std.HashSet String := {}
  let some first ← projectFile? root e.dir e.root
    | throw (IO.userError s!"{e.name}: no source for {e.root}")
  let mut todo := #[first]
  while h : todo.size > 0 do
    let f := todo.back
    todo := todo.pop
    if seen.contains f then continue
    seen := seen.insert f
    for m in headerImports (← IO.FS.readFile (root / f)) do
      if let some g ← projectFile? root e.dir m then
        unless seen.contains g do todo := todo.push g
  return seen.toArray.qsort (· < ·)

-- @tg: implements:: [[openspec:trust-manifest#Trusted executables and source digests]]
/-- The manifest entry of a trusted executable: package, root, the theorems it stands for, every
source file with its SHA-256, and one digest over the sorted list. -/
def executableEntry (root : System.FilePath) (e : Executable) : IO Json := do
  let files ← importClosure root e
  let digests ← files.mapM fun (f : String) => do return (f, ← fileSha256 (root / f))
  let some rootFile ← projectFile? root e.dir e.root | throw (IO.userError s!"no {e.root}")
  return Json.mkObj [
    ("name", e.name), ("package", ((packages.find? (·.dir == e.dir)).map (·.name)).getD e.dir), ("root", toString e.root),
    ("rootFile", rootFile), ("theorems", nameArr e.standsFor.toArray),
    ("files", Json.arr (digests.map fun (p, d) => Json.mkObj [("path", p), ("sha256", d)])),
    ("digest", listDigest digests)]

/-- The version of a package, from `version := v!"…"` in its lakefile. -/
def lakefileVersion (src : String) : Option String := do
  let after ← (src.splitOn "version := v!\"")[1]?
  (after.splitOn "\"")[0]?

/-- The package entries: name, directory, version and the SHA-256 of its `lake-manifest.json`,
for every proven package and `trust/` itself. -/
def packageEntries (root : System.FilePath) : IO (Array Json) := do
  let all := packages.map (fun p => (p.name, p.dir)) ++ [("leanrdf-trust", "trust")]
  all.toArray.mapM fun (name, dir) => do
    let base := if dir == "." then root else root / dir
    let version := (lakefileVersion (← IO.FS.readFile (base / "lakefile.lean"))).getD ""
    let manifest := base / "lake-manifest.json"
    let digest ← if ← manifest.pathExists then fileSha256 manifest else pure ""
    return Json.mkObj [("name", name), ("dir", dir), ("version", version),
      ("lakeManifestSha256", digest)]

/-- The toolchain of the repository root, from `lean-toolchain`. -/
def toolchain (root : System.FilePath) : IO String := do
  return (← IO.FS.readFile (root / "lean-toolchain")).trimAscii.toString

/-- The commit: `GITHUB_SHA` in CI, otherwise `git rev-parse HEAD`, otherwise empty. -/
def commit (root : System.FilePath) : IO String := do
  if let some sha ← IO.getEnv "GITHUB_SHA" then return sha
  try
    let out ← IO.Process.output { cmd := "git", args := #["rev-parse", "HEAD"], cwd := root }
    return if out.exitCode == 0 then out.stdout.trimAscii.toString else ""
  catch _ => return ""

end LeanRDF.Trust
