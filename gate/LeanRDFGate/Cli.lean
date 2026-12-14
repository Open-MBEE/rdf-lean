import LeanRDFGate.Admit

/-!
# The `leanrdf-gate` command line

`leanrdf-gate admit --store S.jsonl --add A.nt [--remove R.nt] --shapes SH.ttl
[--manifest M.json] --tx T --first-eid E [--policy default|require-model] [--clash C.json]…
[--clash-rules rdfs|owl|el] [--model M.json] [--out FILE] [--json]`

reads the memory (statement records, JSON lines), the delta (N-Triples, or Turtle when a name
ends in `.ttl`), the shapes (as a schema, recursive shapes included), the manifest of derived triples and their certificates, and the
optional clash certificates and model, then decides with `admit` and reports. On admission the
records go to standard output after the verdict, or to `--out FILE`.

Exit codes: 0 admitted, 1 rejected (a shape violation, an undetermined focus node, or no model
under `require-model`), 2 a certificate
or model rejected, 3 input error, 4 inconsistent. Untrusted glue around the proven decision.
-/

namespace LeanRDF.Gate.Cli

open Lean (Json)
open Check Statements

/-- Command-line arguments. -/
structure Args where
  store : Option System.FilePath := none
  add : Option System.FilePath := none
  remove : Option System.FilePath := none
  shapes : Option System.FilePath := none
  manifest : Option System.FilePath := none
  tx : Option Nat := none
  firstEid : Option Nat := none
  policy : Policy := .default
  clashes : List System.FilePath := []
  clashRegime : Regime := .owl
  model : Option System.FilePath := none
  out : Option System.FilePath := none
  json : Bool := false

/-- The usage text. -/
def usage : String :=
  "usage: leanrdf-gate admit --store S.jsonl --add A.nt [--remove R.nt] --shapes SH.ttl [--manifest M.json] --tx T --first-eid E [--policy default|require-model] [--clash C.json]... [--clash-rules rdfs|owl|el] [--model M.json] [--out FILE] [--json]\n" ++
  "Admits a write to a statement-graph memory only when the post-state conforms to the shapes,\n" ++
  "every derived triple has an accepted certificate, and no clash certificate is accepted.\n" ++
  "Exit codes: 0 admitted, 1 rejected, 2 certificate rejected, 3 input error, 4 inconsistent."

/-- Read the arguments after `admit`; `.error` carries the message. -/
def parseArgs : List String → Except String Args
  | "admit" :: rest => go {} rest
  | _ => .error "expected the command admit"
where
  nat (flag v : String) : Except String Nat :=
    match v.toNat? with
    | some n => .ok n
    | none => .error s!"{flag} expects a natural number, not {v}"
  go (a : Args) : List String → Except String Args
    | [] => .ok a
    | "--store" :: p :: rest => go { a with store := some p } rest
    | "--add" :: p :: rest => go { a with add := some p } rest
    | "--remove" :: p :: rest => go { a with remove := some p } rest
    | "--shapes" :: p :: rest => go { a with shapes := some p } rest
    | "--manifest" :: p :: rest => go { a with manifest := some p } rest
    | "--tx" :: v :: rest => do go { a with tx := some (← nat "--tx" v) } rest
    | "--first-eid" :: v :: rest => do go { a with firstEid := some (← nat "--first-eid" v) } rest
    | "--policy" :: v :: rest =>
      match Policy.ofName? v with
      | some p => go { a with policy := p } rest
      | none => .error s!"unknown policy {v}: expected default or require-model"
    | "--clash" :: p :: rest => go { a with clashes := a.clashes ++ [System.FilePath.mk p] } rest
    | "--clash-rules" :: v :: rest =>
      match Regime.ofName? v with
      | some r => go { a with clashRegime := r } rest
      | none => .error s!"unknown rule set {v}: expected rdfs, owl or el"
    | "--model" :: p :: rest => go { a with model := some p } rest
    | "--out" :: p :: rest => go { a with out := some p } rest
    | "--json" :: rest => go { a with json := true } rest
    | arg :: _ => .error s!"unexpected argument {arg}"

private def need {α : Type} (what : String) : Option α → ExceptT String IO α
  | some x => pure x
  | none => throw s!"missing --{what}"

private def readText (what : String) (path : System.FilePath) : ExceptT String IO String := do
  match ← (IO.FS.readFile path).toBaseIO with
  | .ok s => return s
  | .error e => throw s!"cannot read {what} {path}: {e}"

/-- Read a graph, or the empty graph when the flag is absent. -/
private def readGraphOpt (what : String) : Option System.FilePath → ExceptT String IO Graph
  | none => pure (Graph.ofList [])
  | some p => Check.Cli.readGraph what p

/-- A path given in a file, relative to that file's directory. -/
private def relativeTo (file : System.FilePath) (p : System.FilePath) : System.FilePath :=
  if p.isAbsolute then p else (file.parent.getD ".") / p

private def readCert (what : String) (path : System.FilePath) : ExceptT String IO Cert.Certificate := do
  match Cert.Certificate.parse (← readText what path) with
  | .ok c => return c
  | .error e => throw s!"{what} {path}: {clip e}"

/-- Read every input and build the gate's input. -/
def readInput (a : Args) : ExceptT String IO Input := do
  let storePath ← need "store" a.store
  let store ← match readRecords (← readText "store" storePath) with
    | .ok rs => pure rs
    | .error e => throw s!"store {storePath}: {e}"
  let add ← Check.Cli.readGraph "addition" (← need "add" a.add)
  let remove ← readGraphOpt "removal" a.remove
  let shapesGraph ← Check.Cli.readGraph "shapes" (← need "shapes" a.shapes)
  let schema ← match Shacl.readSchema shapesGraph with
    | .ok s => pure s
    | .error e => throw s!"shapes: {e}"
  let tx ← need "tx" a.tx
  let firstEid ← need "first-eid" a.firstEid
  let man ← match a.manifest with
    | none => pure ({ derived := [] } : Manifest)
    | some p =>
      match Manifest.parse (← readText "manifest" p) with
      | .ok m => pure { m with derived := m.derived.map fun e => { e with cert := relativeTo p e.cert } }
      | .error e => throw s!"manifest {p}: {e}"
  let delta ← Delta.build add remove man (readCert "certificate")
  match unmatchedRemovals store delta.remove with
  | [] => pure ()
  | t :: _ => throw s!"removal: no record live now holds {tripleText t}"
  let clashes ← a.clashes.mapM fun p => do return (a.clashRegime, ← readCert "clash certificate" p)
  let model ← match a.model with
    | none => pure none
    | some p =>
      match Model.Countermodel.parse (← readText "model" p) with
      | .ok m => pure (some m)
      | .error e => throw s!"model {p}: {clip e}"
  return { store, delta, schema, clashes, model, policy := a.policy, tx, firstEid }

/-! ## Reports -/

/-- What consistency the verdict can claim. -/
def consistencyOf (i : Input) (c : Checks) : String :=
  if !c.clashes.isEmpty then "inconsistent"
  else if i.policy == .requireModel && c.model.isNone then "proven"
  else "unknown"

private def resultJson (r : Shacl.Result) : Json :=
  Json.mkObj <| [("focus", Json.str r.focus.toNTriples)] ++
    (r.path.map fun p => [("path", Json.str p.toTurtle)]).getD [] ++
    (r.value.map fun v => [("value", Json.str v.toNTriples)]).getD [] ++
    [("component", Json.str (Term.iri r.component).toNTriples),
     ("severity", Json.str r.severity.toNTriples),
     ("messages", Json.arr (r.messages.map (Json.str ·.toNTriples)).toArray)]

private def resultText (r : Shacl.Result) : String :=
  let path := (r.path.map fun p => s!" path {p.toTurtle}").getD ""
  let value := (r.value.map fun v => s!" value {v.toNTriples}").getD ""
  s!"  SHACL: focus {r.focus.toNTriples}{path}{value} component {(Term.iri r.component).toNTriples}"

private def undeterminedText (x s : Term) : String :=
  s!"  SHACL: focus {x.toNTriples} shape {s.toNTriples} undetermined (no consistent typing decides it)"

-- @tg: implements:: [[openspec:write-gate#Rejection reports]]
/-- The reasons of a rejection as JSON. -/
def reasonsJson (rej : Rejection) : Json :=
  Json.mkObj [
    ("shacl", Json.arr (rej.shacl.map resultJson).toArray),
    ("undetermined", Json.arr (rej.undetermined.map fun (x, s) =>
      Json.mkObj [("focus", Json.str x.toNTriples), ("shape", Json.str s.toNTriples)]).toArray),
    ("certificates", Json.arr (rej.certificates.map fun (t, e) =>
      Json.mkObj [("triple", Json.str (tripleText t)), ("error", Json.str (clip e))]).toArray),
    ("clashes", Json.arr (rej.clashes.map fun (r, k) =>
      Json.mkObj [("regime", Json.str r.name), ("rule", Json.str (clip k)),
                  ("theorem", Json.str r.clashTheoremName)]).toArray),
    ("model", match rej.model with | some m => Json.str (clip m.text) | none => Json.null),
    ("records", Json.arr (rej.records.map Json.str).toArray)]

-- @tg: implements:: [[openspec:write-gate#Rejection reports]]
/-- The reasons of a rejection as text. -/
def reasonsText (rej : Rejection) : List String :=
  rej.shacl.map resultText ++
  rej.undetermined.map (fun (x, s) => undeterminedText x s) ++
  rej.certificates.map (fun (t, e) => s!"  Certificate of {tripleText t} rejected: {clip e}") ++
  rej.clashes.map (fun (r, k) => s!"  Clash under {r.name}: {clip k} (by {r.clashTheoremName}, the post-state has no model)") ++
  (rej.model.map fun m => [s!"  Model: {clip m.text}"]).getD [] ++
  rej.records.map (s!"  Records: " ++ ·)

/-- The theorems an admission stands for. -/
def admitTheorems (i : Input) : List String :=
  ["admit_conforms", "admit_derived"] ++ (if i.policy == .requireModel then ["admit_consistent"] else [])

/-- The verdict name of a rejection's exit code. -/
def verdictName : UInt32 → String
  | 0 => "proven" | 3 => "input-error" | 4 => "inconsistent" | _ => "rejected"

-- @tg: implements:: [[openspec:write-gate#Gate command line]]
/-- Run the command: the exit code, the output, and the records to write to `--out`. -/
def run (args : List String) : IO (UInt32 × String) := do
  if args.isEmpty || args.contains "--help" then return (if args.isEmpty then 3 else 0, usage)
  let json := args.contains "--json"
  let inputError (e : String) : UInt32 × String :=
    (3, if json then (Json.mkObj [("verdict", Json.str "input-error"), ("exit", (3 : Nat)),
                                   ("reason", Json.str e)]).compress
        else s!"Verdict: INPUT ERROR: {e}")
  match parseArgs args with
  | .error e => return (3, if json then (inputError e).2 else s!"{e}\n{usage}")
  | .ok a =>
  match ← (readInput a).run with
  | .error e => return inputError e
  | .ok i =>
  let c := checks i
  let consistency := consistencyOf i c
  let summary :=
    s!"LeanRDF gate: {i.delta.added.length} added ({i.delta.derived.length} derived), {i.delta.remove.length} removed; post-state {i.post.size} triples, {(i.schema.shapes.filter (!·.targets.isEmpty)).size} shapes, policy {i.policy.name}"
  match admit i with
  | .ok rs =>
    let lines := rs.map Record.toJsonLine
    let written ← match a.out with
      | none => pure none
      | some p => do
        match ← (IO.FS.writeFile p (String.join (lines.map (· ++ "\n")))).toBaseIO with
        | .ok () => pure (some p)
        | .error e => return inputError s!"cannot write {p}: {e}"
    if a.json then
      let recs := if written.isSome then [] else
        [("records", Json.arr (lines.map fun l => (Json.parse l).toOption.getD Json.null).toArray)]
      return (0, (Json.mkObj ([("verdict", Json.str "proven"), ("exit", (0 : Nat)),
        ("consistency", Json.str consistency)] ++ recs ++
        (written.map fun p => [("out", Json.str p.toString)]).getD [] ++
        [("theorems", Json.arr ((admitTheorems i).map Json.str).toArray)])).compress)
    let derivedLines := i.delta.derived.map fun d =>
      s!"Derived: {d.triple.s.toNTriples} {d.triple.p.toNTriples} {d.triple.o.toNTriples} under {d.regime.name}: certificate accepted, by {d.regime.theoremName}"
    let consLine := match consistency with
      | "proven" => "Consistency: proven, a model of the post-state was accepted (by checkModel_sound)"
      | _ => "Consistency: unknown, no clash certificate was accepted and no model was required"
    let recLines := match written with
      | some p => [s!"Wrote {rs.length} records to {p}"]
      | none => lines
    return (0, "\n".intercalate ([summary, "Shapes: the post-state conforms"] ++ derivedLines ++
      [consLine, s!"Verdict: ADMITTED. {rs.length} records in transaction {i.tx}, by {", ".intercalate (admitTheorems i)}."] ++
      recLines))
  | .error rej =>
    let code := rej.exitCode
    let name := verdictName code
    if a.json then
      return (code, (Json.mkObj [("verdict", Json.str name), ("exit", code.toNat),
        ("consistency", Json.str consistency), ("reasons", reasonsJson rej),
        ("theorems", Json.arr ((if rej.shacl.isEmpty then [] else ["reject_sound"]).map Json.str).toArray)]).compress)
    let head := match code with
      | 4 => "Verdict: INCONSISTENT. A clash certificate was accepted on the post-state; the write is rejected."
      | 2 => "Verdict: REJECTED. A certificate was not accepted."
      | 3 => "Verdict: INPUT ERROR. The records cannot be written."
      | _ =>
        if rej.shacl.isEmpty && !rej.undetermined.isEmpty then
          "Verdict: REJECTED. A focus node of the post-state is undetermined under the recursive shapes; it is neither proven to conform nor to violate."
        else if rej.shacl.isEmpty then "Verdict: REJECTED. The require-model policy needs a model of the post-state."
        else "Verdict: REJECTED. The post-state does not conform to the shapes; each result above is a real violation (by reject_sound)."
    return (code, "\n".intercalate ([summary] ++ reasonsText rej ++ [head]))

end LeanRDF.Gate.Cli
