import LeanRDFTrust.Manifest
import LeanRDFTrust.Comparator

/-!
# `leanrdf-trust`

```
lake exe leanrdf-trust manifest [--out FILE] [--update-lock] [--root DIR]
lake exe leanrdf-trust comparator --out DIR [--root DIR]
```

`manifest` writes the manifest (default `trust-manifest.json`), compares its theorem and
`native_decide` part with `trust/manifest.lock.json`, and exits 1 on any problem or difference,
printing each. `--update-lock` rewrites the lock instead of comparing. `comparator` writes the
`comparator.json` of each package from `trust/theorems.json`. Exit 2 on a usage error.
-/

namespace LeanRDF.Trust

open Lean

def usage : String :=
  "usage: leanrdf-trust manifest [--out FILE] [--update-lock] [--root DIR]\n" ++
  "       leanrdf-trust comparator --out DIR [--root DIR]"

structure Options where
  cmd : String := ""
  out : Option String := none
  updateLock : Bool := false
  root : Option String := none

def parseArgs : List String → Options → Except String Options
  | [], o => .ok o
  | "--out" :: v :: rest, o => parseArgs rest { o with out := some v }
  | "--root" :: v :: rest, o => parseArgs rest { o with root := some v }
  | "--update-lock" :: rest, o => parseArgs rest { o with updateLock := true }
  | a :: rest, o =>
    if o.cmd.isEmpty && !a.startsWith "-" then parseArgs rest { o with cmd := a }
    else .error s!"unexpected argument {a}"

-- @tg: implements:: [[openspec:trust-manifest#Manifest lock]]
/-- Compare the regenerated lock with the lock file at `path`, or rewrite the file
(`--update-lock`). Returns the differences, one problem each. -/
def checkLock (path : System.FilePath) (lock : Json) (update : Bool) : IO (Array String) := do
  if update then
    IO.FS.writeFile path (render lock)
    IO.println s!"wrote {path}"
    return #[]
  unless ← path.pathExists do return #[s!"{path} is missing: run with --update-lock"]
  let diff := lockDiff (← readJson path) lock
  return diff.map fun d => s!"{path} differs: {d}"

unsafe def run (args : List String) : IO UInt32 := do
  let o ← match parseArgs args {} with
    | .ok o => pure o
    | .error e => IO.eprintln s!"{e}\n{usage}"; return 2
  let root ← findRoot (o.root.getD ".")
  match o.cmd with
  | "manifest" =>
    let env ← loadEnv
    let r ← generate env root
    let out := o.out.getD "trust-manifest.json"
    IO.FS.writeFile out (render r.manifest)
    let errs := r.errors ++ (← checkLock (root / lockPath) r.lock o.updateLock)
    for e in errs do IO.eprintln e
    let n := (r.manifest.getObjValD "theorems").getArr?.toOption.getD #[] |>.size
    let k := (r.manifest.getObjValD "nativeDecide").getArr?.toOption.getD #[] |>.size
    IO.println s!"wrote {out}: {n} theorems, {k} native_decide declarations, {errs.size} problem(s)"
    return if errs.isEmpty then 0 else 1
  | "comparator" =>
    let some out := o.out | IO.eprintln usage; return 2
    let ts ← readTheorems (root / theoremsPath)
    for f in ← writeComparator ts out do IO.println s!"wrote {f}"
    return 0
  | _ => IO.eprintln usage; return 2

end LeanRDF.Trust
