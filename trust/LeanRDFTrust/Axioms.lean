import LeanRDFTrust.Theorems

/-!
# Axioms of the main theorems, and the library axiom check

The axioms come from `Lean.collectAxioms`, the function `#print axioms` runs, so the manifest says
exactly what a `#print axioms` pin says.
-/

namespace LeanRDF.Trust

open Lean

/-- A theorem is clean when its axioms are among `propext`, `Classical.choice` and `Quot.sound`. -/
def isClean (axs : Array Name) : Bool := axs.all permittedAxioms.contains

-- @tg: implements:: [[openspec:trust-manifest#Theorem axioms]]
/-- The manifest entry of a listed theorem: the list's fields, where it is declared, its axioms
sorted, and the `clean` mark. -/
def theoremEntry (env : Environment) (t : MainTheorem) : IO Json := do
  let axs ← axiomsOf env t.name
  let mod := moduleOf? env t.name
  let line := (← lineRange? env t.name).map (·.1)
  return Json.mkObj [
    ("name", toString t.name), ("package", t.package), ("claim", t.claim),
    ("requirement", t.requirement),
    ("module", (mod.map toString).getD ""), ("file", ((mod.bind moduleFile?)).getD ""),
    ("line", (line.getD 0 : Nat)),
    ("axioms", nameArr axs), ("clean", isClean axs)]

/-- A declaration of a library module that uses an axiom outside the three. -/
structure Violation where
  decl : Name
  module : Name
  axioms : Array Name
  deriving Inhabited, Repr, BEq

-- @tg: implements:: [[openspec:trust-manifest#Library axiom check]]
/-- The library axiom check: every declaration of `decls` whose module is a library module
(`isLibrary`) and whose axioms (`axiomsOf`) leave the three permitted ones, with those axioms.
`sorryAx`, a `native_decide` axiom and a user `axiom` all count (an `axiom` declaration is
reported as itself, used or not); test modules are exempt.
Parametric in the module test and the axiom function, so a fixture environment can be checked
the same way. -/
def libraryViolations (decls : Array (Name × Name)) (isLibrary : Name → Bool)
    (axiomsOf : Name → IO (Array Name)) : IO (Array Violation) := do
  let mut out := #[]
  for (c, m) in decls do
    if isLibrary m then
      let bad := (← axiomsOf c).filter (!permittedAxioms.contains ·)
      if !bad.isEmpty then
        out := out.push { decl := c, module := m, axioms := bad }
  return out

def Violation.render (v : Violation) : String :=
  s!"{v.decl} ({v.module}) depends on {", ".intercalate (v.axioms.toList.map toString)}"

end LeanRDF.Trust
