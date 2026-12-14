module
public import LeanRDFShacl.Report
public import Lean.Data.Json

@[expose] public section

/-!
# The command line

`leanrdf-shacl validate --data DATA --shapes SHAPES` reads both graphs (N-Triples or Turtle by
extension), reads the shapes as a schema (recursive shapes included), validates with
`validateSchema`, prints the report in Turtle, and exits with `0` when the data conforms, `1`
when it does not (a violation, or a focus node whose typing is undetermined, with
`lrsh:reason` saying which) and `3` on an input error. With `--json` it prints one JSON object
instead, in the verdict vocabulary of `leanrdf-check` (`SchemaReport.toVerdict`), with the same
exit codes.
-/

namespace LeanRDF.Shacl

/-- Read an N-Triples (`.nt`) or Turtle file as a graph. -/
def loadGraph (path : System.FilePath) : IO (Except String Graph) := do
  let src ← match ← (IO.FS.readFile path).toBaseIO with
    | .ok s => pure s
    | .error e => return .error s!"cannot read {path}: {e}"
  return match path.extension with
    | some "nt" => (NTriples.parse src).mapError toString
    | _ => (Turtle.parse src ("file://" ++ path.toString)).mapError toString

/-- Give the blank nodes of the shapes graph their own names, apart from the data graph's. -/
def renameShapes (g : Graph) : Graph :=
  Graph.ofList (g.toList.map (·.renameBNodes fun b => ⟨"shapes_" ++ b.label⟩))

open Lean (Json) in
/-- One result as JSON: the terms in N-Triples, the path in Turtle. -/
def Result.toJsonObj (r : Result) : Json :=
  Json.mkObj <| [("focus", Json.str r.focus.toNTriples)] ++
    (r.path.map fun p => [("path", Json.str p.toTurtle)]).getD [] ++
    (r.value.map fun v => [("value", Json.str v.toNTriples)]).getD [] ++
    [("sourceShape", Json.str r.source.toNTriples),
     ("component", Json.str (Term.iri r.component).toNTriples),
     ("severity", Json.str r.severity.toNTriples),
     ("messages", Json.arr (r.messages.map (Json.str ·.toNTriples)).toArray)]

open Lean (Json) in
-- @tg: implements:: [[openspec:shacl-core#SHACL JSON verdict]]
/-- The JSON verdict of a schema report: `proven` (exit 0) when the data conforms, by
`validateSchema_conforms`; otherwise `rejected` (exit 1), the exit code of the command line,
with the reason (`violation` or `undetermined`), each result (a violation, by
`validateSchema_sound`) and each undetermined focus node (by `validateSchema_undetermined`). -/
def SchemaReport.toVerdict (σ : Schema) (rep : SchemaReport) : Json :=
  let thms := ["validateSchema_conforms"] ++
    (if rep.results.isEmpty then [] else ["validateSchema_sound"]) ++
    (if rep.undetermined.isEmpty then [] else ["validateSchema_undetermined"])
  Json.mkObj <|
    [("verdict", Json.str (if rep.conforms then "proven" else "rejected")),
     ("exit", Lean.toJson (if rep.conforms then 0 else 1 : Nat)),
     ("conforms", Json.bool rep.conforms)] ++
    (if rep.conforms then [] else
      [("reason", Json.str (if rep.results.isEmpty && !rep.undetermined.isEmpty then "undetermined"
        else "violation"))]) ++
    [("results", Json.arr (rep.results.map Result.toJsonObj).toArray),
     ("undetermined", Json.arr (rep.undetermined.map fun (x, i) =>
       Json.mkObj [("focus", Json.str x.toNTriples),
                   ("shape", Json.str (σ.get i).id.toNTriples)]).toArray),
     ("theorems", Json.arr (thms.map Json.str).toArray)]

-- @tg: implements:: [[openspec:shacl-core#SHACL command line and oxilite comparison]]
-- @tg: implements:: [[openspec:shacl-core#SHACL JSON verdict]]
/-- Run the command: the exit code and the output. With `--json` (anywhere), the output is
`SchemaReport.toVerdict`, or `{"verdict": "input-error", "exit": 3, "reason": …}`. -/
def runCommand (args : List String) : IO (UInt32 × String) := do
  let json := args.contains "--json"
  let args := args.filter (· != "--json")
  let usage := "usage: leanrdf-shacl validate --data DATA --shapes SHAPES [--json]"
  let fail (e : String) : UInt32 × String :=
    (3, if json then (Lean.Json.mkObj [("verdict", Lean.Json.str "input-error"),
          ("exit", Lean.toJson (3 : Nat)), ("reason", Lean.Json.str e)]).compress
        else if e == usage then e else s!"error: {e}")
  match args with
  | ["validate", "--data", d, "--shapes", s] | ["validate", "--shapes", s, "--data", d] =>
    let G ← match ← loadGraph d with
      | .ok g => pure g
      | .error e => return fail e
    let SG ← if s == d then pure G else match ← loadGraph s with
      | .ok g => pure (renameShapes g)
      | .error e => return fail e
    match readSchema SG with
    | .error e => return fail s!"shapes: {e}"
    | .ok σ =>
      let rep := validateSchema G σ
      return (if rep.conforms then 0 else 1,
        if json then (rep.toVerdict σ).compress else rep.toTurtle σ)
  | _ => return fail usage

end LeanRDF.Shacl
