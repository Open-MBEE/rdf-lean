import Lean.Data.Json
import LeanRDFCheck.DomainRules

/-!
# Verdicts

One verdict vocabulary for every LeanRDF tool, with fixed exit codes. `leanrdf-check` produces
`proven`, `rejected` and `inputError`; `unknown`, `inconsistent` and `refuted` belong to tools
that search (`add-inconsistency-certificates`, `add-countermodels`), and are fixed here so that
no later change renames a verdict.
-/

namespace LeanRDF.Check

open Lean (Json)

/-- A verdict. -/
inductive Verdict where
  | proven | unknown | rejected | inputError | inconsistent | refuted
  deriving Repr, DecidableEq, Inhabited

namespace Verdict

/-- The exit code: `0` proven, `1` unknown (not derived), `2` certificate rejected, `3` input
error, `4` inconsistent, `5` refuted. -/
def exitCode : Verdict → UInt32
  | .proven => 0 | .unknown => 1 | .rejected => 2 | .inputError => 3
  | .inconsistent => 4 | .refuted => 5

/-- The name in JSON verdicts. -/
def name : Verdict → String
  | .proven => "proven" | .unknown => "unknown" | .rejected => "rejected"
  | .inputError => "input-error" | .inconsistent => "inconsistent" | .refuted => "refuted"

end Verdict

/-! ## Echoing untrusted values

A report repeats values read from the certificate (goal numbers, the reason of a rejection, which
may quote a term). They are bounded, so that a hostile certificate cannot make the output as
large as itself: every word longer than `maxWord` characters is cut, and at most `maxGoals`
goals are listed. The command line clips the reasons that come from a certificate or a
countermodel (`LeanRDF.Check.Cli`); paths and messages of its own are not clipped. -/

/-- The longest word of untrusted text a report repeats in full. -/
def maxWord : Nat := 200

/-- The most goals a report lists. -/
def maxGoals : Nat := 100

/-- A word cut to `maxWord` characters, with the number of characters left out. -/
def clipWord (w : String) : String :=
  if w.length ≤ maxWord then w
  else String.ofList (w.toList.take maxWord) ++ s!"…({w.length - maxWord} more characters)"

/-- Untrusted text with every overlong word cut (`clipWord`). -/
def clip (s : String) : String :=
  if s.length ≤ maxWord then s else " ".intercalate ((s.splitOn " ").map clipWord)

/-- A number as it is repeated: in full below `10 ^ maxWord`, otherwise its size only, since
writing a number in decimal takes time quadratic in its length. -/
def numberText (n : Nat) : String :=
  if n < 10 ^ maxWord then toString n else s!"…(a {n.log2 + 1}-bit number)"

/-- The goals of a certificate as text, bounded. -/
def goalsText (goals : List Nat) : String :=
  let shown := goals.take maxGoals |>.map numberText
  let more := if goals.length > maxGoals then s!", …({goals.length - maxGoals} more)" else ""
  "[" ++ ", ".intercalate shown ++ more ++ "]"

/-- The goals of a certificate as JSON: numbers, except that a number too long to repeat is a
string giving its size (`numberText`), and at most `maxGoals` of them. -/
def goalsJson (goals : List Nat) : Json :=
  Json.arr (goals.take maxGoals |>.map (fun g =>
    if g < 10 ^ maxWord then Lean.toJson g else Json.str (numberText g))).toArray

/-- What a check reports, as text or JSON. -/
structure Report where
  verdict : Verdict
  regime : Option Regime := none
  dataTriples : Option Nat := none
  queryTriples : Option Nat := none
  nodes : Option Nat := none
  goals : List Nat := []
  mapping : List (BlankNode × Term) := []
  reason : Option String := none
  /-- The digests of the data and the query that were read. -/
  graphDigest : Option String := none
  queryDigest : Option String := none
  /-- `true` when the envelope was verified, `false` for a version-1 certificate (no envelope),
  absent when the envelope did not match. -/
  bound : Option Bool := none
  /-- Where `--emit-envelope` wrote the version-2 certificate. -/
  emitted : Option String := none
  /-- Where `--emit-lean` wrote the kernel replay. -/
  emittedLean : Option String := none
  /-- With `--emit-lean`: whether the certificate is small (`Certificate.isSmallK`), so that a
  kernel replay was written. -/
  small : Option Bool := none
  /-- The clash rule of a clash certificate. -/
  clash : Option String := none
  /-- For a countermodel: the number of sorts and the theorem of its regime. -/
  sorts : Option Nat := none
  /-- Under `owl` and `el`: the list lengths of the data over the caps, which have no rule. -/
  skipped : Option String := none
  /-- The recognized datatypes of a check with `--datatypes`. -/
  datatypes : Option (List Xsd.DType) := none
  /-- For a memory check: the view, the number of records, the number of citations, whether
  the certificate is strict (so that its impact is exact), and a warning. -/
  view : Option String := none
  records : Option Nat := none
  citations : Option Nat := none
  strict : Option Bool := none
  warning : Option String := none
  /-- With `--axioms`: the names of the domain rules the verdict rests on, and their digest
  (`axiomsDigest`). -/
  axioms : Option (List String × String) := none
  /-- With `--minimize` or `--explain`: the number of nodes before and after minimization. -/
  minimized : Option (Nat × Nat) := none
  /-- Where `--minimize --out` wrote the minimized certificate. -/
  minimizedOut : Option String := none
  /-- With `--explain`: the explanation, as JSON and as text (`LeanRDFCheck.Explain`). -/
  explanation : Option (Json × String) := none
  deriving Inhabited

/-- What a verdict under domain rules says of them: they are assumed, not proven. -/
def axiomsTrust : String :=
  "trusted input: the verdict rests on these domain rules, which are assumed, not proven"

/-- The domain rules of a report as text, bounded. -/
def axiomsText (names : List String) : String :=
  let shown := names.take maxGoals |>.map clipWord
  let more := if names.length > maxGoals then s!", …({names.length - maxGoals} more)" else ""
  ", ".intercalate shown ++ more

/-- The theorem the verdict stands for, if any. -/
def Report.theoremName (r : Report) : Option String :=
  if r.axioms.isSome then
    match r.verdict, r.regime with
    | .proven, some rg => some rg.theoremNameUnder
    | .inconsistent, some rg => some rg.clashTheoremNameUnder
    | .refuted, some rg => rg.countermodelTheoremNameUnder
    | _, _ => none
  else
  match r.verdict, r.regime, r.datatypes with
  | .proven, some rg, none => some (if r.view.isSome then rg.memTheoremName else rg.theoremName)
  | .proven, some rg, some _ => some rg.theoremNameOver
  | .inconsistent, some rg, none => some rg.clashTheoremName
  | .inconsistent, some rg, some _ => some rg.clashTheoremNameOver
  | .refuted, some rg, none => rg.countermodel?.map (·.theoremName)
  | .refuted, some rg, some _ => rg.countermodel?.map (·.theoremNameOver)
  | _, _, _ => none

-- @tg: implements:: [[openspec:certificate-check#JSON verdict]]
/-- The report as one JSON object. -/
def Report.toJson (r : Report) : Json :=
  let opt (k : String) (v : Option Json) : List (String × Json) :=
    match v with | some j => [(k, j)] | none => []
  Json.mkObj <|
    [("verdict", Json.str r.verdict.name), ("exit", Lean.toJson r.verdict.exitCode.toNat)]
    ++ opt "regime" (r.regime.map (Json.str ·.name))
    ++ opt "theorem" (r.theoremName.map Json.str)
    ++ opt "axioms" (r.axioms.map fun (ns, d) => Json.mkObj [
        ("rules", Json.arr ((ns.take maxGoals).toArray.map (Json.str ∘ clipWord))),
        ("count", Lean.toJson ns.length), ("digest", Json.str d), ("trust", Json.str axiomsTrust)])
    ++ (if r.verdict == .refuted then
          [("datatypes", Json.str (match r.datatypes with
            | some ds => datatypesNoteOver ds | none => datatypesNote))] else [])
    ++ (if r.verdict != .refuted then opt "datatypes" (r.datatypes.map (Json.str ∘ datatypesNoteOver))
        else [])
    ++ opt "sorts" (r.sorts.map Lean.toJson)
    ++ opt "clash" (r.clash.map Json.str)
    ++ opt "warning" (r.warning.map Json.str)
    ++ opt "view" (r.view.map Json.str)
    ++ opt "records" (r.records.map Lean.toJson)
    ++ opt "dataTriples" (r.dataTriples.map Lean.toJson)
    ++ opt "queryTriples" (r.queryTriples.map Lean.toJson)
    ++ opt "nodes" (r.nodes.map Lean.toJson)
    ++ (if r.nodes.isSome then [("goals", goalsJson r.goals)] else [])
    ++ (if r.mapping.isEmpty then [] else
        [("mapping", Json.mkObj (r.mapping.map fun (b, t) =>
          ((Term.bnode b).toNTriples, Json.str t.toNTriples)))])
    ++ opt "citations" (r.citations.map Lean.toJson)
    ++ opt "strict" (r.strict.map Json.bool)
    ++ opt "graph" (r.graphDigest.map Json.str)
    ++ opt "query" (r.queryDigest.map Json.str)
    ++ opt "bound" (r.bound.map Json.bool)
    ++ opt "emitted" (r.emitted.map Json.str)
    ++ opt "small" (r.small.map Json.bool)
    ++ opt "emittedLean" (r.emittedLean.map Json.str)
    ++ opt "skipped" (r.skipped.map Json.str)
    ++ opt "minimized" (r.minimized.map fun (b, a) =>
        Json.mkObj [("before", Lean.toJson b), ("after", Lean.toJson a)])
    ++ opt "minimizedOut" (r.minimizedOut.map Json.str)
    ++ opt "explanation" (r.explanation.map (·.1))
    ++ opt "reason" (r.reason.map Json.str)

/-- The report as text, without the explanation. -/
def Report.toTextCore (r : Report) : String := Id.run do
  let mut out := ""
  if let some w := r.warning then out := out ++ s!"Warning: {w}\n"
  match r.dataTriples, r.queryTriples, r.clash, r.view with
  | some d, some q, _, some v =>
    out := out ++ s!"LeanRDF check: {r.records.getD 0} statement records, view {v}: {d} exported triples, {q} query triples\n"
  | some d, some q, _, none =>
    out := out ++ s!"LeanRDF check: {d} data triples, {q} query triples\n"
  | some d, none, some _, _ => out := out ++ s!"LeanRDF check: {d} data triples, a clash certificate\n"
  | _, _, _, _ => pure ()
  if let some n := r.sorts then out := out ++ s!"Countermodel: {n} sorts\n"
  if let some n := r.nodes then
    out := out ++ (if r.clash.isSome then s!"Certificate: {n} nodes\n"
      else s!"Certificate: {n} nodes, goals {goalsText r.goals}\n")
  if let some n := r.citations then
    let strict := match r.strict with
      | some true => "strict, so its impact is exact"
      | some false => "not strict, impact: unknown"
      | none => ""
    out := out ++ s!"Citations: {n}; {strict}\n"
  if let some d := r.graphDigest then
    out := out ++ (if r.view.isSome then s!"Export digest: {d}\n" else s!"Data digest: {d}\n")
  if let some d := r.queryDigest then out := out ++ s!"Query digest: {d}\n"
  match r.bound with
  | some true =>
    out := out ++ (if r.view.isSome then "Envelope: verified (export, query, rules and regime match)\n"
      else "Envelope: verified (data, query, rules and regime match)\n")
  | some false => out := out ++ "Envelope: none; a version-1 certificate is unbound to its data\n"
  | none => pure ()
  for (b, t) in r.mapping do
    out := out ++ s!"Query instance: {(Term.bnode b).toNTriples} ↦ {t.toNTriples}\n"
  if let some p := r.emitted then out := out ++ s!"Wrote the version-2 certificate to {p}\n"
  if let some p := r.emittedLean then out := out ++ s!"Wrote the kernel replay to {p}\n"
  if r.small == some false then
    out := out ++ "Kernel replay: none; the certificate is not small (Certificate.isSmallK)\n"
  if let some k := r.skipped then out := out ++ s!"List rules: {k}\n"
  if let some (b, a) := r.minimized then
    out := out ++ s!"Minimized: {b} → {a} nodes; the minimized certificate is accepted (minimize_accepted)\n"
  if let some p := r.minimizedOut then out := out ++ s!"Wrote the minimized certificate to {p}\n"
  if let some (ns, d) := r.axioms then
    out := out ++ s!"Axioms: {ns.length} domain {if ns.length == 1 then "rule" else "rules"} ({axiomsText ns}), digest {d}; {axiomsTrust}\n"
    match r.verdict, r.regime with
    | .proven, some rg =>
      return out ++ s!"Verdict: PROVEN. The verified checker accepted the certificate under {rg.name} extended by the domain rules: by {rg.theoremNameUnder}, the data with the domain rules {rg.entailsName} the query (g ∪ R ⊨ q)."
    | .inconsistent, some rg =>
      let model := if rg == .rdfs then "RDFS model" else "OWL model"
      return out ++ s!"Clash: {r.clash.getD ""}\nVerdict: INCONSISTENT. The verified checker accepted the clash certificate under {rg.name} extended by the domain rules: by {rg.clashTheoremNameUnder}, the data has no {model} that satisfies the domain rules."
    | .refuted, some rg =>
      return out ++ s!"Verdict: REFUTED. The verified model checker accepted the countermodel under {rg.name}, and it satisfies every domain rule, with {datatypesNote}: by {(rg.countermodelTheoremNameUnder).getD ""}, the data with the domain rules does not entail the query: ¬ (g ∪ R ⊨ q)."
    | _, _ => pure ()
  match r.verdict, r.regime with
  | .proven, some rg =>
    match r.datatypes, r.view with
    | some ds, _ =>
      out := out ++ s!"Verdict: PROVEN. The verified checker accepted the certificate under {rg.name} modulo the values of {datatypesText ds}, with {datatypesNoteOver ds}: by {rg.theoremNameOver}, the data {rg.entailsNameOver} [{datatypesText ds}] the query."
    | none, some v =>
      out := out ++ s!"Verdict: PROVEN. The verified checker accepted the certificate and its citations under {rg.name}: by {rg.memTheoremName}, the export of the view {v} {rg.entailsName} the query."
    | none, none =>
      out := out ++ s!"Verdict: PROVEN. The verified checker accepted the certificate under {rg.name}: by {rg.theoremName}, the data {rg.entailsName} the query."
  | .inconsistent, some rg =>
    if let some ds := r.datatypes then
      out := out ++ s!"Clash: {r.clash.getD ""}\n"
      let model := match rg with
        | .simple => "interpretation" | .rdf => "RDF model" | _ => "RDFS model"
      out := out ++ s!"Verdict: INCONSISTENT. The verified checker accepted the clash certificate under {rg.name}, with {datatypesNoteOver ds}: by {rg.clashTheoremNameOver}, the data has no {model} recognizing {datatypesText ds}, so every query follows from it."
      return out
    out := out ++ s!"Clash: {r.clash.getD ""}\n"
    let model := if rg == .rdfs then "RDFS model" else "OWL model"
    out := out ++ s!"Verdict: INCONSISTENT. The verified checker accepted the clash certificate under {rg.name}: by {rg.clashTheoremName}, the data has no {model}, so every query follows from it."
  | .refuted, some rg =>
    match r.datatypes with
    | none =>
      let thm := (rg.countermodel?.map (·.theoremName)).getD ""
      out := out ++ s!"Verdict: REFUTED. The verified model checker accepted the countermodel under {rg.name}, with {datatypesNote}: by {thm}, the data does not entail the query: ¬ {rg.entailsName}."
    | some ds =>
      let thm := (rg.countermodel?.map (·.theoremNameOver)).getD ""
      out := out ++ s!"Verdict: REFUTED. The verified model checker accepted the countermodel under {rg.name}, with {datatypesNoteOver ds}: by {thm}, the data does not entail the query: ¬ {rg.entailsNameOver} [{datatypesText ds}]. The refutation is relative to D₀ = \{xsd:string, rdf:langString, rdf:dirLangString} and {datatypesText ds}; it also holds for every subset of {datatypesText ds} and for D₀ alone."
  | .rejected, _ =>
    let what := if r.sorts.isSome then "COUNTERMODEL" else "CERTIFICATE"
    out := out ++ s!"Verdict: {what} REJECTED: {r.reason.getD ""}"
  | _, _ =>
    out := out ++ (r.reason.getD r.verdict.name)
  return out

/-- The report as text; an explanation follows the verdict. -/
def Report.toText (r : Report) : String :=
  match r.explanation with
  | some (_, t) => r.toTextCore ++ "\n" ++ t
  | none => r.toTextCore

end LeanRDF.Check
