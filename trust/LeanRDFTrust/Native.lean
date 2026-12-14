import LeanRDFTrust.Axioms

/-!
# Declarations that depend on `native_decide`

Found by their axioms, not by text: on Lean 4.36 and 4.37 each `native_decide` adds an axiom
`<decl>._native.native_decide.ax_<i>_<j>` (constraint "native_decide adds an axiom per use"), and
older toolchains used `Lean.ofReduceBool`. A declaration that uses a `native_decide` theorem
depends on its axiom too, so indirect uses are found; a docstring that mentions the tactic is not.
-/

namespace LeanRDF.Trust

open Lean

/-- An axiom that stands for a `native_decide` use: a name with the components `_native` and
`native_decide`, or `Lean.ofReduceBool`. -/
def isNativeAxiom (a : Name) : Bool :=
  a == `Lean.ofReduceBool ||
    (a.components.zip a.components.tail).any fun (x, y) => x == `_native && y == Name.mkSimple "native_decide"

/-- The declaration whose proof holds the use behind a `native_decide` axiom: the name before
`._native`. -/
def nativeOwner? (a : Name) : Option Name :=
  let cs := a.components
  match cs.findIdx? (· == `_native) with
  | some i => some (cs.take i |>.foldl (fun n c => n ++ c) .anonymous)
  | none => none

/-- The source lines with comments blanked, so that a docstring or a comment that mentions the
tactic is not taken for a use. -/
def codeLines (src : String) : Array String := Id.run do
  let mut out := #[]
  let mut depth := 0
  for line in src.splitOn "\n" do
    let cs := line.toList.toArray
    let mut buf := ""
    let mut i := 0
    while i < cs.size do
      let c := cs[i]!
      let next := cs[i+1]?
      if depth > 0 then
        if c == '/' && next == some '-' then depth := depth + 1; i := i + 2
        else if c == '-' && next == some '/' then depth := depth - 1; i := i + 2
        else i := i + 1
      else if c == '/' && next == some '-' then depth := 1; i := i + 2
      else if c == '-' && next == some '-' then i := cs.size
      else buf := buf.push c; i := i + 1
    out := out.push buf
  return out

/-- `native_decide` as a word of `s`. -/
def mentionsNative (s : String) : Bool :=
  let parts := s.splitOn "native_decide"
  parts.length > 1 &&
    (List.range (parts.length - 1)).any fun k =>
      let before := parts[k]!
      let after := parts[k+1]!
      let ok (c? : Option Char) := match c? with
        | some c => !(c.isAlphanum || c == '_' || c == '.')
        | none => true
      ok before.toList.getLast? && ok after.toList.head?

/-- The reason in a `-- native: <reason>` comment among the comment lines directly above line
`k` (0-based), as `scripts/native_decide.py` reads it. -/
def reasonAbove (raw : Array String) (k : Nat) : Option String := Id.run do
  let mut j := k
  while j > 0 do
    j := j - 1
    let t := raw[j]!.trimAscii.toString
    unless t.startsWith "--" do return none
    let body := (t.drop 2).trimAscii.toString
    if body.startsWith "native:" then
      return some (body.drop 7).trimAscii.toString
  return none

/-- The `-- native:` reasons of the `native_decide` uses in lines `a..b` (1-based) of `src`. -/
def reasonsIn (src : String) (a b : Nat) : Array String := Id.run do
  let raw := (src.splitOn "\n").toArray
  let code := codeLines src
  let mut out := #[]
  for k in [a - 1 : b] do
    if mentionsNative (code[k]?.getD "") then
      if let some r := reasonAbove raw k then
        unless out.contains r do out := out.push r
  return out

/-- One declaration that depends on `native_decide`. -/
structure NativeEntry where
  name : Name
  module : Name
  file : String
  line : Nat
  nativeAxioms : Array Name
  reasons : Array String
  deriving Inhabited, Repr

def NativeEntry.toJson (e : NativeEntry) : Json := Json.mkObj [
  ("name", toString e.name), ("module", toString e.module), ("file", e.file), ("line", e.line),
  ("nativeAxioms", nameArr e.nativeAxioms), ("reasons", strArr e.reasons)]

/-- The lock keeps what does not move with an edit: no line. -/
def NativeEntry.toLockJson (e : NativeEntry) : Json := Json.mkObj [
  ("name", toString e.name), ("module", toString e.module),
  ("nativeAxioms", nameArr e.nativeAxioms), ("reasons", strArr e.reasons)]

-- @tg: implements:: [[openspec:trust-manifest#native_decide dependencies]]
/-- Every declaration of a project module, library or test, that depends on a `native_decide`
axiom, sorted by name, with its module, its first line, the `native_decide` axioms and the
`-- native:` reasons written above the uses behind them. Internal declarations (auxiliary
lemmas, the axioms themselves) are left out: their public declaration is listed. -/
def nativeDecls (env : Environment) (root : System.FilePath) : IO (Array NativeEntry) := do
  let mut out := #[]
  let mut srcs : Std.HashMap String String := {}
  for (c, m) in declsOf env isProjectModule do
    if c.isInternalDetail || isNativeAxiom c then continue
    let nat := (← axiomsOf env c).filter isNativeAxiom
    if nat.isEmpty then continue
    let mut reasons := #[]
    for a in nat do
      let some owner := nativeOwner? a | continue
      let some file := (moduleOf? env owner).bind moduleFile? | continue
      let some (l0, l1) ← lineRange? env owner | continue
      let src ← match srcs[file]? with
        | some s => pure s
        | none => do
          let s ← IO.FS.readFile (root / file)
          srcs := srcs.insert file s
          pure s
      for r in reasonsIn src l0 l1 do
        unless reasons.contains r do reasons := reasons.push r
    let line := ((← lineRange? env c).map (·.1)).getD 0
    out := out.push { name := c, module := m, file := (moduleFile? m).getD "", line,
                      nativeAxioms := nat, reasons := reasons.qsort (· < ·) }
  return out.qsort (·.name.toString < ·.name.toString)

end LeanRDF.Trust
