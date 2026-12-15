import Lean.Data.Json
import LeanRDF

/-!
# Rendering explanations

`leanrdf-check --explain` and `leanrdf-decide --explain` print an explanation as a tree of text
or as the JSON field `explanation`. The explanation is `LeanRDF.Cert.explanationOf` of the
minimized certificate, and it is rendered only after the verified checker accepted the
certificate and its minimization (`explain_faithful`): every line is a node of the accepted
certificate. Rendering is untrusted glue: it prints the steps and adds no claim of its own.

For a refutation, the explanation is what the accepted countermodel makes false: the ground
query triples that do not hold in it, computed by the model checker's own `sHolds`. A query
triple with blank nodes has no single witness, so it is not listed.
-/

namespace LeanRDF.Check.Explain

open Lean (Json)
open Cert

/-- The sentence that says what an explanation is. -/
def faithfulNote : String :=
  "every step is a node of the certificate the verified checker accepted, minimized (explain_faithful): each conclusion is derived by the rule named from the premises listed, so it is entailed by the theorem of the verdict"

/-- A triple in N-Triples syntax, on one line. -/
def tripleText (t : Triple) : String :=
  t.s.toNTriples ++ " " ++ t.p.toNTriples ++ " " ++ t.o.toNTriples

def tripleJson (t : Triple) : Json :=
  Json.arr #[Json.str t.s.toNTriples, Json.str t.p.toNTriples, Json.str t.o.toNTriples]

def _root_.LeanRDF.Cert.StepKind.name : StepKind → String
  | .fact => "fact" | .rule => "rule" | .domainRule => "domain-rule"

/-- What justifies a step, as text. -/
def justification (s : Step) : String :=
  let from_ := if s.premises.isEmpty then "" else
    " from " ++ " ".intercalate (s.premises.map fun p => s!"[{p}]")
  match s.kind with
  | .fact => "a fact of the data"
  | .rule => s!"by rule {s.rule}{from_}"
  | .domainRule => s!"by domain rule {s.rule} (assumed){from_}"

/-- The deepest indentation of a tree; deeper steps are indented as much. -/
def maxIndent : Nat := 40

/-- The derivation trees of the roots, depth first; a step shown before is named, not repeated. -/
def trees (steps : Array Step) (roots : List Nat) (shown : Std.HashSet Nat) (indent : Nat) :
    List String × Std.HashSet Nat := Id.run do
  let mut out : Array String := #[]
  let mut shown := shown
  -- a stack of (step id, depth), so that deep chains do not grow the call stack
  let mut stack : List (Nat × Nat) := roots.reverse.map (·, 0)
  let mut fuel := steps.size * (steps.size + 1) + roots.length + 1
  while fuel > 0 do
    fuel := fuel - 1
    match stack with
    | [] => fuel := 0
    | (i, d) :: rest =>
      stack := rest
      let pad := String.ofList (List.replicate (2 * (indent + min d maxIndent)) ' ')
      match steps[i]? with
      | none => out := out.push s!"{pad}[{i}] (not a step)"
      | some s =>
        if shown.contains i then
          out := out.push s!"{pad}[{i}] {tripleText s.conclusion} (shown above)"
        else
          shown := shown.insert i
          out := out.push s!"{pad}[{i}] {tripleText s.conclusion}  {justification s}"
          stack := s.premises.map (·, d + 1) ++ stack
  return (out.toList, shown)

/-- An explanation as text: a tree per goal, or per premise of the clash, then the domain rules
the steps assume. -/
def toText (e : Explanation) (before : Nat) : String := Id.run do
  let steps := e.steps.toArray
  let mut lines : Array String :=
    #[s!"Explanation: {steps.size} {if steps.size == 1 then "step" else "steps"} (the certificate had {before} nodes); {faithfulNote}."]
  let mut shown : Std.HashSet Nat := {}
  match e.clash with
  | some k =>
    lines := lines.push (s!"Clash {k.rule} on " ++ " ".intercalate (k.premises.map fun p => s!"[{p}]") ++ ":")
    let (ls, sh) := trees steps k.premises shown 1
    lines := lines ++ ls.toArray
    shown := sh
  | none =>
    for G in e.goals do
      match G.step with
      | some i =>
        lines := lines.push s!"Goal {tripleText G.triple}:"
        let (ls, sh) := trees steps [i] shown 1
        lines := lines ++ ls.toArray
        shown := sh
      | none => lines := lines.push s!"Goal {tripleText G.triple}: no step"
  if !e.assumptions.isEmpty then
    lines := lines.push ("Assumptions: the domain rules " ++ ", ".intercalate e.assumptions ++
      ", trusted input")
  return "\n".intercalate lines.toList

/-- An explanation as JSON. -/
def toJson (e : Explanation) (before : Nat) : Json :=
  Json.mkObj <|
    [("faithful", Json.str faithfulNote),
     ("nodes", Json.mkObj [("before", Lean.toJson before), ("after", Lean.toJson e.steps.length)]),
     ("goals", Json.arr (e.goals.toArray.map fun G => Json.mkObj <|
        [("triple", tripleJson G.triple)] ++
        (match G.step with | some i => [("step", Lean.toJson i)] | none => [])))] ++
    (match e.clash with
     | some k => [("clash", Json.mkObj [("rule", Json.str k.rule), ("premises", Lean.toJson k.premises)])]
     | none => []) ++
    [("steps", Json.arr (e.steps.toArray.map fun s => Json.mkObj [
        ("id", Lean.toJson s.id), ("conclusion", tripleJson s.conclusion),
        ("rule", Json.str s.rule), ("kind", Json.str s.kind.name),
        ("premises", Lean.toJson s.premises)])),
     ("assumptions", Json.arr (e.assumptions.toArray.map Json.str))]

/-- What `--explain` says of a certificate that is not accepted. -/
def noneText : String := "Explanation: none; a certificate the checker does not accept explains nothing."

/-- Minimize a certificate that `check` accepts, check the result again and explain it: the
number of nodes before and after, and the explanation as JSON and text; `none` when `check`
rejects either. `check` is the verified checker of the verdict, and `qc` the query it reads. -/
def explainAccepted (check : Certificate → Except String Unit) (domain : List String) (qc : Graph)
    (c : Certificate) : Option (Nat × Nat × Json × String) := do
  let .ok () := check c | none
  let cm := c.minimize qc
  let .ok () := check cm | none
  let e := explanationOf domain qc cm
  return (c.nodes.length, cm.nodes.length, toJson e c.nodes.length, toText e c.nodes.length)

/-! ## Refutations -/

/-- The ground query triples an accepted countermodel makes false. -/
def falseInModel (P : Model.Presentation) (q : Graph) : List Triple :=
  q.toList.filter fun t => (Model.Presentation.tripleBNodes t).isEmpty && !P.sHolds P.assignSort t

/-- What a refutation's explanation says when no ground query triple is false. -/
def refutationNote : String :=
  "the query has blank nodes: the countermodel makes it false under every assignment of them, and no single triple is a witness; per-assignment witnesses are left out"

/-- The explanation of a refutation as text. -/
def refutationText (sorts : Nat) (ts : List Triple) : String :=
  if ts.isEmpty then s!"Explanation: the countermodel has {sorts} sorts; {refutationNote}."
  else
    s!"Explanation: the countermodel has {sorts} sorts, a model of the data in which these query triples are false:\n" ++
      "\n".intercalate (ts.map fun t => "  " ++ tripleText t)

/-- The explanation of a refutation as JSON. -/
def refutationJson (sorts : Nat) (ts : List Triple) : Json :=
  Json.mkObj <| [("sorts", Lean.toJson sorts),
    ("falseInModel", Json.arr (ts.toArray.map tripleJson))] ++
    (if ts.isEmpty then [("note", Json.str refutationNote)] else [])

end LeanRDF.Check.Explain
