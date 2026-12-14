import Lean

/-!
# The project as the generator sees it

The proven packages, their library and test-library roots, the file of each module, and the
environment that holds them all. Everything else of `LeanRDFTrust` works on an `Environment`
and the repository root, so the tests can hand it a fixture environment instead.
-/

namespace LeanRDF.Trust

open Lean

/-- A proven package: its Lake name, its directory relative to the repository root, the roots
of its library and of its test library. -/
structure Pkg where
  name : String
  dir : String
  lib : Name
  tests : Name
  deriving Inhabited, Repr

/-- The proven packages, in dependency order. `leanrdf-elpi` is not among them: it is an
untrusted finder (decision "Elpi finds, Lean checks"). A package added to `trust/lakefile.lean`
is one more line here. -/
def packages : List Pkg := [
  ⟨"leanrdf", ".", `LeanRDF, `Tests⟩,
  ⟨"leanrdf-owl", "owl", `LeanRDFOwl, `OwlTests⟩,
  ⟨"leanrdf-sparql", "sparql", `LeanRDFSparql, `SparqlTests⟩,
  ⟨"leanrdf-shacl", "shacl", `LeanRDFShacl, `ShaclTests⟩,
  ⟨"leanrdf-statements", "statements", `LeanRDFStatements, `StatementsTests⟩,
  ⟨"leanrdf-check", "check", `LeanRDFCheck, `CheckTests⟩,
  ⟨"leanrdf-gate", "gate", `LeanRDFGate, `GateTests⟩,
  ⟨"leanrdf-decide", "decide", `LeanRDFDecide, `DecideTests⟩]

/-- The three axioms library code may use (decision "Axiom-clean library"). -/
def permittedAxioms : List Name := [`propext, `Classical.choice, `Quot.sound]

/-- The package whose library or test library holds module `m`. -/
def packageOf? (m : Name) : Option Pkg :=
  packages.find? fun p => m.getRoot == p.lib || m.getRoot == p.tests

/-- `m` belongs to a library (not a test library) of a proven package. -/
def isLibraryModule (m : Name) : Bool := packages.any (·.lib == m.getRoot)

/-- `m` belongs to a test library of a proven package. -/
def isTestModule (m : Name) : Bool := packages.any (·.tests == m.getRoot)

def isProjectModule (m : Name) : Bool := isLibraryModule m || isTestModule m

/-- The path of a module's source relative to its package directory. -/
def modulePath (m : Name) : String :=
  "/".intercalate (m.components.map (·.toString (escape := false))) ++ ".lean"

/-- Join a package directory and a relative path, dropping a leading `./`. -/
def joinRel (dir rel : String) : String := if dir == "." then rel else dir ++ "/" ++ rel

/-- The source file of a project module, relative to the repository root. -/
def moduleFile? (m : Name) : Option String :=
  (packageOf? m).map fun p => joinRel p.dir (modulePath m)

/-- The repository root: the nearest directory, from `start` upwards, that holds
`trust/theorems.json`. -/
partial def findRoot (start : System.FilePath) : IO System.FilePath := do
  let start ← IO.FS.realPath start
  let rec go (d : System.FilePath) : IO System.FilePath := do
    if ← (d / "trust" / "theorems.json").pathExists then return d
    match d.parent with
    | some p => if p == d then throw (IO.userError "no trust/theorems.json above the working directory") else go p
    | none => throw (IO.userError "no trust/theorems.json above the working directory")
  go start

/-- A monad that can read the environment and do IO, for `collectAxioms` and
`findDeclarationRanges?`. -/
abbrev EnvIO := StateT Environment IO

def EnvIO.run' {α : Type} (env : Environment) (x : EnvIO α) : IO α := StateT.run' x env

instance : MonadEnv EnvIO where
  getEnv := get
  modifyEnv f := modify f

/-- Sort names by their printed form, the order of the manifest. -/
def sortNames (xs : Array Name) : Array Name := xs.qsort (·.toString < ·.toString)

/-- The axioms of `c`, from `Lean.collectAxioms`, the function `#print axioms` runs, sorted. -/
def axiomsOf (env : Environment) (c : Name) : IO (Array Name) :=
  EnvIO.run' env do return sortNames (← collectAxioms c)

/-- Every declaration of a module accepted by `keep`, with its module. -/
def declsOf (env : Environment) (keep : Name → Bool) : Array (Name × Name) := Id.run do
  let mut out := #[]
  for m in env.header.moduleNames, md in env.header.moduleData do
    if keep m then
      for c in md.constNames do out := out.push (c, m)
  return out

/-- The module that declares `c`, if it is imported. -/
def moduleOf? (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!

/-- The first line of a declaration and its last, from its declaration ranges. -/
def lineRange? (env : Environment) (c : Name) : IO (Option (Nat × Nat)) :=
  EnvIO.run' env do
    let some r ← findDeclarationRanges? c | return none
    return some (r.range.pos.line, r.range.endPos.line)

/-- The module whose import loads every proven package with its test library. -/
def allModule : Name := `TrustAll

/-- Load `TrustAll` with its environment extensions, so `collectAxioms` reads each module's
precomputed axiom table and declaration ranges are available. Its `.olean` must be built
(`lake build` in `trust/`, after each package's test library is built in its own directory). -/
unsafe def loadEnv : IO Environment := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  importModules #[{ module := allModule }] {} (loadExts := true)

/-- The Lean files of every library and test library, as module names: what `TrustAll` must
import. -/
partial def sourceModules (root : System.FilePath) : IO (Array Name) := do
  let mut out := #[]
  for p in packages do
    for lib in [p.lib, p.tests] do
      let base := if p.dir == "." then root else root / p.dir
      out := out.push lib
      let dir := base / lib.toString
      if ← dir.isDir then
        for f in ← dir.walkDir do
          if f.extension == some "lean" then
            let parts := (f.withExtension "").components.drop base.components.length
            out := out.push (parts.foldl (fun n s => Name.mkStr n s) .anonymous)
  return out

/-- The modules of the libraries that `TrustAll` does not load. -/
def missingModules (env : Environment) (mods : Array Name) : Array Name :=
  mods.filter fun m => !env.header.moduleNames.contains m

/-- Read a JSON file. -/
def readJson (path : System.FilePath) : IO Json := do
  match Json.parse (← IO.FS.readFile path) with
  | .ok j => return j
  | .error e => throw (IO.userError s!"{path}: {e}")

def strArr (xs : Array String) : Json := Json.arr (xs.map Json.str)

def nameArr (xs : Array Name) : Json := strArr (xs.map toString)

end LeanRDF.Trust
