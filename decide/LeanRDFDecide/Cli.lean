import LeanRDFDecide.Fragment
import LeanRDFDecide.DomainRules
import LeanRDFCheck.Cli

/-!
# The `leanrdf-decide` command line

`leanrdf-decide --data D --query Q [--rules simple|rdf|rdfs] [--json] [--evidence OUT.json]
[--max-triples N] [--max-assignments N]` runs `decideWithin` and reports in the verdict
vocabulary of `leanrdf-check`: 0 proven, 1 unknown, 3 input error, 4 inconsistent, 5 refuted.
The report names the theorem the evidence stands for and says whether the input is in the
fragment, on which the procedure is complete. An UNKNOWN is a `resource limit` or `outside the
fragment`. Evidence is written as a version-2 certificate or countermodel with an envelope, for
`leanrdf-check`.
-/

namespace LeanRDF.Decide.Cli

open Lean (Json)
open Cert Model Check

/-- Command-line arguments. -/
structure Args where
  data : Option System.FilePath := none
  query : Option System.FilePath := none
  regime : CRegime := .rdfs
  json : Bool := false
  evidence : Option System.FilePath := none
  /-- The defaults of the design: `2 ^ 22` triples, as the Elpi saturation, and `10 ^ 6`
  assignments, as `checkCountermodel`. -/
  limits : Limits := { maxTriples := some (2 ^ 22), maxAssignments := some 1000000 }
  /-- `--axioms`: a file of domain rules; the decision is then `g ∪ R ⊨ q`. -/
  axioms : Option System.FilePath := none
  /-- `--explain`: explain the verdict from its evidence, once the verified checker accepts it. -/
  explain : Bool := false

/-- The usage text. -/
def usage : String :=
  "usage: leanrdf-decide --data DATA --query QUERY [--rules simple|rdf|rdfs] [--axioms RULES.n3] [--json] [--evidence OUT.json] [--max-triples N] [--max-assignments N] [--explain]\n" ++
  "Defaults: --max-triples 4194304, --max-assignments 1000000.\n" ++
  "Decides whether the data entails the query, with evidence the verified checkers accept.\n" ++
  "DATA and QUERY are N-Triples, or Turtle when the name ends in .ttl. --evidence writes the\n" ++
  "certificate or countermodel, for leanrdf-check.\n" ++
  "--axioms decides g ∪ R ⊨ q for the domain rules R of RULES.n3, which are trusted input;\n" ++
  "a countermodel must satisfy every rule, or the verdict is unknown.\n" ++
  "--explain prints the derivation of each query triple from the certificate, minimized and\n" ++
  "checked by the verified checker, or what the countermodel makes false.\n" ++
  "Exit codes: 0 proven, 1 unknown, 3 input error, 4 inconsistent, 5 refuted."

/-- The regime of `leanrdf-check` for a countermodel regime. -/
def toRegime : CRegime → Regime
  | .simple => .simple | .rdf => .rdf | .rdfs => .rdfs

/-- Read the arguments; `.error` carries the message. -/
def parseArgs : List String → Except String Args :=
  go {}
where
  nat (opt s : String) : Except String Nat :=
    match s.toNat? with
    | some n => .ok n
    | none => .error s!"{opt} expects a number, not {s}"
  go (a : Args) : List String → Except String Args
    | [] => .ok a
    | "--data" :: p :: rest => go { a with data := some p } rest
    | "--query" :: p :: rest => go { a with query := some p } rest
    | "--rules" :: r :: rest =>
      match [CRegime.simple, .rdf, .rdfs].find? (·.name == r) with
      | some rg => go { a with regime := rg } rest
      | none => .error s!"unknown regime {r}: expected simple, rdf or rdfs"
    | "--json" :: rest => go { a with json := true } rest
    | "--evidence" :: p :: rest => go { a with evidence := some p } rest
    | "--axioms" :: p :: rest => go { a with axioms := some p } rest
    | "--explain" :: rest => go { a with explain := true } rest
    | "--max-triples" :: n :: rest => do
      go { a with limits := { a.limits with maxTriples := some (← nat "--max-triples" n) } } rest
    | "--max-assignments" :: n :: rest => do
      go { a with limits := { a.limits with maxAssignments := some (← nat "--max-assignments" n) } } rest
    | arg :: _ => .error s!"unexpected argument {arg}"

/-- The program that writes envelopes. -/
def deciderName : String := "leanrdf-decide " ++ release

/-- What a decision reports: the report of `leanrdf-check`, whether the input is in the
fragment (with the first condition that fails), and the kind of an UNKNOWN. -/
structure DReport where
  report : Report
  fragment : Option Bool := none
  failedCondition : Option String := none
  reasonKind : Option String := none

-- @tg: implements:: [[openspec:entailment-decision#Decision command line]]
/-- The report as one JSON object: `leanrdf-check`'s fields, `fragment`, `condition` and
`reasonKind`. -/
def DReport.toJson (d : DReport) : Json :=
  let j := d.report.toJson
  let j := match d.fragment with | some b => j.setObjVal! "fragment" (Json.bool b) | none => j
  let j := match d.failedCondition with | some c => j.setObjVal! "condition" (Json.str c) | none => j
  match d.reasonKind with | some k => j.setObjVal! "reasonKind" (Json.str k) | none => j

/-- The report as text. -/
def DReport.toText (d : DReport) : String :=
  let frag := match d.fragment, d.failedCondition with
    | some true, _ => "Fragment: in the fragment, where the procedure is complete\n"
    | some false, some c => s!"Fragment: outside the fragment ({c})\n"
    | _, _ => ""
  let body := match d.report.verdict, d.report.regime with
    | .unknown, _ =>
      s!"Verdict: UNKNOWN ({d.reasonKind.getD "unknown"}): {d.report.reason.getD ""}"
    | _, _ => d.report.toText
  frag ++ body

/-- Write evidence: `.error` carries the message. -/
private def writeEvidence (path : System.FilePath) (text : String) : IO (Except String Unit) := do
  match ← (IO.FS.writeFile path (text ++ "\n")).toBaseIO with
  | .ok () => return .ok ()
  | .error e => return .error s!"cannot write {path}: {e}"

/-- Decide and build the report. -/
def decide (a : Args) : IO DReport := do
  let rg := toRegime a.regime
  let inputError (e : String) : DReport :=
    { report := { verdict := .inputError, regime := some rg, reason := some e } }
  let r ← (do
    let some dp := a.data | throw s!"missing --data\n{usage}"
    let some qp := a.query | throw s!"missing --query\n{usage}"
    let g ← Check.Cli.readGraph "data" dp
    let q ← Check.Cli.readGraph "query" qp
    let gd ← match g.digest with | .ok d => pure d | .error e => throw s!"data: {e}"
    let qd ← match q.digest with | .ok d => pure d | .error e => throw s!"query: {e}"
    let R ← Check.Cli.readAxiomsFor (rulesOf a.regime) a.axioms
    return (g, q, gd, qd, R) : ExceptT String IO (Graph × Graph × String × String × List Rule)).run
  match r with
  | .error e => return inputError e
  | .ok (g, q, gd, qd, R) =>
    let under := a.axioms.isSome
    -- the fragment, and the completeness it gives, are those of the regimes alone
    let failed := if under then none else fragmentFailure a.regime g q
    let base : Report := { verdict := .proven, regime := some rg, dataTriples := some g.size,
                           queryTriples := some q.size, graphDigest := some gd,
                           queryDigest := some qd, axioms := Check.Cli.axiomsOf under R }
    let d : DReport := { report := base, fragment := if under then none else some failed.isNone,
                         failedCondition := failed }
    let env (q' : Graph) (thm : String) : Except String Envelope := do
      let e ← Envelope.buildDigest g q' rg.name (rg.digestUnder R) rg.name thm deciderName
      return { e with axioms := if under then some (AxiomsRef.ofRules R) else none }
    let outcome := if under then decideUnderWithin a.limits a.regime R g q
      else decideWithin a.limits a.regime g q
    let emit (rep : Report) (q' : Graph) (thm : String) (render : Envelope → String) :
        IO DReport := do
      let some out := a.evidence | return { d with report := rep }
      match env q' thm with
      | .error e => return inputError s!"cannot digest the input: {e}"
      | .ok e =>
        match ← writeEvidence out (render e) with
        | .ok () => return { d with report := { rep with emitted := some out.toString } }
        | .error e => return inputError e
    -- an explanation is rendered only from evidence the verified checker accepts
    let explainCert (isClash : Bool) (c : Certificate) (rep : Report) : Report :=
      if !a.explain then rep else
      let chk : Certificate → Except String Unit :=
        if isClash then checkRegimeClashUnder rg R g else checkRegimeUnder rg R g q
      let qc := if isClash then Graph.ofList [] else q
      match Check.Explain.explainAccepted chk (if under then R.map (·.name) else []) qc c with
      | some (b, a', j, t) => { rep with minimized := some (b, a'), explanation := some (j, t) }
      | none => { rep with explanation := some (Json.null, Check.Explain.noneText) }
    match outcome with
    | .proven c =>
      emit (explainCert false c { base with nodes := some c.nodes.length, goals := c.goals, mapping := c.mapping })
        q (if under then rg.theoremNameUnder else rg.theoremName) fun e => ({ c with version := 2, envelope := some e } : Certificate).render
    | .inconsistent c =>
      let rep : Report := { base with verdict := .inconsistent, queryTriples := none, queryDigest := none,
                                      nodes := some c.nodes.length, clash := c.clash.map (·.rule) }
      emit (explainCert true c rep)
        (Graph.ofList []) (if under then rg.clashTheoremNameUnder else rg.clashTheoremName)
        fun e => ({ c with version := 2, envelope := some e } : Certificate).render
    | .refuted P =>
      let ts := Check.Explain.falseInModel P q
      let ex := (Check.Explain.refutationJson P.n ts, Check.Explain.refutationText P.n ts)
      let rep : Report := { base with verdict := .refuted, sorts := some P.n }
      emit { rep with explanation := if a.explain then some ex else none } q
        (if under then a.regime.theoremNameUnder else a.regime.theoremName)
        fun e => ({ regime := a.regime, model := P, envelope := some e } : Countermodel).render
    | .unknown why limit =>
      return { d with report := { base with verdict := .unknown, reason := some why },
                      reasonKind := some (if limit then "resource limit"
                        else if under then "incomplete under domain rules"
                        else if failed.isSome then "outside the fragment"
                        else "incomplete") }

/-- Run the command: the exit code and the output. -/
def run (args : List String) : IO (UInt32 × String) := do
  if args.isEmpty || args.contains "--help" then return (if args.isEmpty then 3 else 0, usage)
  match parseArgs args with
  | .error e =>
    let r : Report := { verdict := .inputError, reason := some e }
    return (3, if args.contains "--json" then r.toJson.compress else s!"{e}\n{usage}")
  | .ok a =>
    let d ← decide a
    return (d.report.verdict.exitCode, if a.json then d.toJson.compress else d.toText)

end LeanRDF.Decide.Cli
