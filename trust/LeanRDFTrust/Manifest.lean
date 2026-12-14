import LeanRDFTrust.Native
import LeanRDFTrust.Executables
import LeanRDFTrust.Simplifications
import LeanRDFTrust.Pins
import LeanRDFTrust.Schema

/-!
# The manifest and its lock

`trust-manifest.json` says, for one commit, which theorems are claimed, what each rests on,
what depends on the compiler, and which sources the trusted tools are built from. It is
generated from the environment, never written by hand. `trust/manifest.lock.json` holds its
theorem and `native_decide` part, sorted, so a change of trust shows as a diff in review.
-/

namespace LeanRDF.Trust

open Lean

def manifestVersion : Nat := 1

/-- The generated manifest, its lock part, and every problem found on the way. -/
structure Report where
  manifest : Json
  lock : Json
  errors : Array String
  deriving Inhabited

/-- The lock: the theorem entries with their axioms and the `native_decide` entries, sorted by
name, without positions, claims, digests or the commit, which change with every commit. -/
def lockOf (theorems : Array Json) (native : Array NativeEntry) : Json :=
  let keep (j : Json) := Json.mkObj <| ["name", "package", "axioms", "clean"].filterMap fun k =>
    (j.getObjVal? k).toOption.map (k, ·)
  let byName (a b : Json) : Bool := (a.getObjValAs? String "name").toOption.getD "" <
    (b.getObjValAs? String "name").toOption.getD ""
  Json.mkObj [("lockVersion", manifestVersion),
    ("theorems", Json.arr ((theorems.map keep).qsort byName)),
    ("nativeDecide", Json.arr (native.map NativeEntry.toLockJson))]

/-- Entries of a lock section by name. -/
def entriesByName (lock : Json) (sect : String) : List (String × Json) :=
  match lock.getObjVal? sect with
  | .ok (.arr xs) => xs.toList.filterMap fun x => (x.getObjValAs? String "name").toOption.map (·, x)
  | _ => []

def fieldText (j : Json) (k : String) : String :=
  match j.getObjVal? k with
  | .ok (.arr xs) => "[" ++ ", ".intercalate (xs.toList.map fun x => (x.getStr?.toOption).getD x.compress) ++ "]"
  | .ok v => v.compress
  | .error _ => "-"

-- @tg: implements:: [[openspec:trust-manifest#Manifest lock]]
/-- The differences between a committed lock and a regenerated one, one line each: a theorem
whose axioms changed (with the old and the new axioms), a theorem or `native_decide` declaration
added or removed, a `native_decide` entry whose axioms or reasons changed. Empty when they agree. -/
def lockDiff (old new : Json) : Array String := Id.run do
  let mut out := #[]
  for (sect, fields) in [("theorems", ["package", "axioms", "clean"]),
                            ("nativeDecide", ["module", "nativeAxioms", "reasons"])] do
    let o := entriesByName old sect
    let n := entriesByName new sect
    for (name, e) in n do
      match o.lookup name with
      | none => out := out.push s!"+ {sect} {name}: {", ".intercalate (fields.map fun f => s!"{f} {fieldText e f}")}"
      | some e₀ =>
        for f in fields do
          if (e₀.getObjVal? f).toOption != (e.getObjVal? f).toOption then
            out := out.push s!"~ {sect} {name}: {f} {fieldText e₀ f} -> {fieldText e f}"
    for (name, _) in o do
      if (n.lookup name).isNone then out := out.push s!"- {sect} {name}"
  return out

/-- Paths of the files `trust/` reads, relative to the repository root. -/
def theoremsPath : String := "trust/theorems.json"
def lockPath : String := "trust/manifest.lock.json"
def schemaPath : String := "trust/manifest.schema.json"
def simplificationsPath : String := "tg.md/simplifications.md"

-- @tg: implements:: [[openspec:trust-manifest#Manifest generation]]
/-- Generate the manifest from `env`, whose modules are those of `TrustAll`, and the sources
under `root`. Collects every problem instead of stopping at the first: modules `TrustAll` does
not import, list entries that do not resolve, library declarations outside the three axioms,
executables standing for unlisted theorems, pins that disagree, and schema errors. -/
def generate (env : Environment) (root : System.FilePath) : IO Report := do
  let mut errs := #[]
  for m in missingModules env (← sourceModules root) do
    errs := errs.push s!"TrustAll does not import {m}: add `import {m}` to trust/TrustAll.lean"
  let ts ← readTheorems (root / theoremsPath)
  errs := errs ++ (checkTheorems env ts).map (s!"{theoremsPath}: " ++ ·)
  let listed (n : Name) := ts.any (·.name == n)
  let resolved := ts.filter fun t => (env.find? t.name).isSome
  let theorems ← resolved.mapM (theoremEntry env)
  let native ← nativeDecls env root
  let violations ← libraryViolations (declsOf env isLibraryModule) isLibraryModule (axiomsOf env)
  errs := errs ++ violations.map (s!"library axiom check: " ++ ·.render)
  for e in trustedExecutables do
    for n in e.standsFor do
      unless listed n do errs := errs.push s!"{e.name} stands for {n}, which {theoremsPath} does not list"
  let executables ← trustedExecutables.toArray.mapM (executableEntry root)
  let simplifications := parseSimplifications (← IO.FS.readFile (root / simplificationsPath))
  let pinErrs ← checkPins (← readPins root) (fun n => (env.find? n).isSome) (axiomsOf env) listed
  errs := errs ++ pinErrs.map ("pin: " ++ ·)
  let packagesJson ← packageEntries root
  let manifest := Json.mkObj [
    ("manifestVersion", manifestVersion),
    ("commit", ← commit root),
    ("toolchain", ← toolchain root),
    ("packages", Json.arr packagesJson),
    ("permittedAxioms", nameArr permittedAxioms.toArray),
    ("theorems", Json.arr theorems),
    ("nativeDecide", Json.arr (native.map NativeEntry.toJson)),
    ("executables", Json.arr executables),
    ("simplifications", Json.arr (simplifications.map Simplification.toJson))]
  let schema ← readJson (root / schemaPath)
  errs := errs ++ (validate schema schema manifest).map (s!"{schemaPath}: " ++ ·)
  return { manifest, lock := lockOf theorems native, errors := errs }

/-- JSON text with sorted keys and two-space indentation; an array of scalars stays on one
line. The same on every toolchain, so the lock diffs well in review. -/
partial def renderAt (indent : String) : Json → String
  | .obj kvs =>
    let fields := (kvs.toList.toArray.qsort (·.1 < ·.1)).toList
    if fields.isEmpty then "{}" else
    let inner := indent ++ "  "
    "{\n" ++ ",\n".intercalate (fields.map fun (k, v) =>
      inner ++ (Json.str k).compress ++ ": " ++ renderAt inner v) ++ "\n" ++ indent ++ "}"
  | .arr xs =>
    if xs.isEmpty then "[]"
    else if xs.all (fun x => match x with | .obj _ | .arr _ => false | _ => true) then
      "[" ++ ", ".intercalate (xs.toList.map Json.compress) ++ "]"
    else
      let inner := indent ++ "  "
      "[\n" ++ ",\n".intercalate (xs.toList.map fun x => inner ++ renderAt inner x) ++ "\n" ++ indent ++ "]"
  | j => j.compress

/-- The text of a lock or manifest file, with a final newline. -/
def render (j : Json) : String := renderAt "" j ++ "\n"

end LeanRDF.Trust
