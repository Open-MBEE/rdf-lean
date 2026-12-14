import LeanRDFCheck.Cli
import LeanRDFPolicy.Shapes
import LeanRDFPolicy.Auto
import LeanRDFPolicy.DomainRules

/-!
# The `leanrdf-policy` command line

- `leanrdf-policy decide --policies P.ttl --data D.nt --agent A --action X --target T
  --purpose U [--permit C.json] [--absence M.json] [--deny C.json] [--clash C.json] [--json]`
  validates the policy base, checks the data, runs `decide` on the supplied evidence and prints
  the decision with the theorem it stands for. Exit codes: 0 permit, 1 not decided, 2 evidence
  rejected by a checker, 3 input error, 4 inconsistent, 5 deny.
- `leanrdf-policy patterns --agent A --action X --target T --purpose U [--out DIR]` writes the
  permission and prohibition patterns as N-Triples, for finders.
- `leanrdf-policy graph --policies P.ttl --data D.nt --agent … [--out FILE]` writes the decision
  graph as N-Triples, for finders.

An IRI is `<iri>`, an absolute IRI, or a prefixed name: `pol:`, `rdf:`, `rdfs:`, `xsd:`, `ex:`
(`http://example.org/`) and every `--prefix p=IRI`. The command never searches. Untrusted glue
around the proven decision.
-/

namespace LeanRDF.Policy.Cli

open Lean (Json)
open Cert Model Check

/-- Command-line arguments. -/
structure Args where
  command : String
  policies : Option System.FilePath := none
  data : Option System.FilePath := none
  agent : Option String := none
  action : Option String := none
  target : Option String := none
  purpose : Option String := none
  permit : Option System.FilePath := none
  absence : Option System.FilePath := none
  deny : Option System.FilePath := none
  clash : Option System.FilePath := none
  prefixes : List (String × String) := []
  out : Option System.FilePath := none
  json : Bool := false
  /-- `--axioms`: domain rules the decision is made under. -/
  axioms : Option System.FilePath := none

/-- The usage text. -/
def usage : String :=
  "usage: leanrdf-policy decide --policies P.ttl --data D.nt --agent A --action X --target T --purpose U [--axioms RULES.n3] [--permit C.json] [--absence M.json] [--deny C.json] [--clash C.json] [--prefix p=IRI]... [--json]\n" ++
  "       leanrdf-policy patterns --agent A --action X --target T --purpose U [--prefix p=IRI]... [--out DIR]\n" ++
  "       leanrdf-policy graph --policies P.ttl --data D.nt --agent A --action X --target T --purpose U [--prefix p=IRI]... [--out FILE]\n" ++
  "Decides a tool call against a policy base with the verified checkers: PERMIT needs a certificate\n" ++
  "for the permission pattern and a countermodel for the prohibition pattern; DENY a certificate\n" ++
  "for the prohibition pattern. patterns and graph write the patterns and the decision graph for finders.\n" ++
  "--axioms decides over the decision graph and the domain rules of RULES.n3, which are trusted input.\n" ++
  "Exit codes: 0 permit, 1 not decided, 2 evidence rejected, 3 input error, 4 inconsistent, 5 deny."

/-- Read the arguments; `.error` carries the message. -/
def parseArgs : List String → Except String Args
  | cmd :: rest =>
    if ["decide", "patterns", "graph"].contains cmd then go { command := cmd } rest
    else .error s!"unknown command {cmd}: expected decide, patterns or graph"
  | [] => .error "expected a command: decide, patterns or graph"
where
  go (a : Args) : List String → Except String Args
    | [] => .ok a
    | "--policies" :: p :: rest => go { a with policies := some p } rest
    | "--data" :: p :: rest => go { a with data := some p } rest
    | "--agent" :: v :: rest => go { a with agent := some v } rest
    | "--action" :: v :: rest => go { a with action := some v } rest
    | "--target" :: v :: rest => go { a with target := some v } rest
    | "--purpose" :: v :: rest => go { a with purpose := some v } rest
    | "--permit" :: p :: rest => go { a with permit := some p } rest
    | "--absence" :: p :: rest => go { a with absence := some p } rest
    | "--deny" :: p :: rest => go { a with deny := some p } rest
    | "--clash" :: p :: rest => go { a with clash := some p } rest
    | "--prefix" :: v :: rest =>
      match v.splitOn "=" with
      | [p, i] => go { a with prefixes := a.prefixes ++ [(p, i)] } rest
      | _ => .error s!"--prefix expects p=IRI, not {v}"
    | "--out" :: p :: rest => go { a with out := some p } rest
    | "--json" :: rest => go { a with json := true } rest
    | "--axioms" :: p :: rest => go { a with axioms := some p } rest
    | arg :: _ => .error s!"unexpected argument {arg}"

/-- The prefixes every command knows. -/
def defaultPrefixes : List (String × String) :=
  [("pol", ns), ("rdf", Vocab.rdfNS), ("rdfs", "http://www.w3.org/2000/01/rdf-schema#"),
   ("xsd", "http://www.w3.org/2001/XMLSchema#"), ("ex", "http://example.org/")]

/-- Read an IRI argument. -/
def parseIri (prefixes : List (String × String)) (s : String) : Except String IRI :=
  if s.startsWith "<" && s.endsWith ">" then .ok ⟨String.ofList (s.toList.drop 1).dropLast⟩
  else if (s.splitOn "://").length > 1 || s.startsWith "urn:" then .ok ⟨s⟩
  else
    match s.splitOn ":" with
    | p :: rest@(_ :: _) =>
      match (prefixes ++ defaultPrefixes).lookup p with
      | some base => .ok ⟨base ++ ":".intercalate rest⟩
      | none => .error s!"unknown prefix {p}: in {s}"
    | _ => .error s!"not an IRI: {s}"

private def need {α : Type} (what : String) : Option α → ExceptT String IO α
  | some x => pure x
  | none => throw s!"missing --{what}"

private def readText (what : String) (path : System.FilePath) : ExceptT String IO String := do
  match ← (IO.FS.readFile path).toBaseIO with
  | .ok s => return s
  | .error e => throw s!"cannot read {what} {path}: {e}"

/-- Read the request. -/
def readRequest (a : Args) : ExceptT String IO Request := do
  let iri (what : String) (v : Option String) : ExceptT String IO IRI := do
    match parseIri a.prefixes (← need what v) with
    | .ok i => pure i
    | .error e => throw s!"--{what}: {e}"
  return { agent := ← iri "agent" a.agent, action := ← iri "action" a.action,
           target := ← iri "target" a.target, purpose := ← iri "purpose" a.purpose }

def tripleText (t : Triple) : String := s!"{t.s.toNTriples} {t.p.toNTriples} {t.o.toNTriples}"

private def resultJson (r : Shacl.Result) : Json :=
  Json.mkObj <| [("focus", Json.str r.focus.toNTriples)] ++
    (r.path.map fun p => [("path", Json.str p.toTurtle)]).getD [] ++
    (r.value.map fun v => [("value", Json.str v.toNTriples)]).getD [] ++
    [("component", Json.str (Term.iri r.component).toNTriples)]

private def resultText (r : Shacl.Result) : String :=
  let path := (r.path.map fun p => s!" path {p.toTurtle}").getD ""
  let value := (r.value.map fun v => s!" value {v.toNTriples}").getD ""
  s!"  SHACL: focus {r.focus.toNTriples}{path}{value} component {(Term.iri r.component).toNTriples}"

/-- An input error: its message and the SHACL results that caused it. -/
structure InputError where
  msg : String
  results : List Shacl.Result := []

/-- The policy base, the data and the request, checked. -/
structure Input where
  policies : Graph
  data : Graph
  request : Request

/-- Read and check the policy base, the data and the request. -/
def readInput (a : Args) : IO (Except InputError Input) := do
  let r ← (do
    let pp ← need "policies" a.policies
    let dp ← need "data" a.data
    let policies ← Check.Cli.readGraph "policies" pp
    let data ← Check.Cli.readGraph "data" dp
    let request ← readRequest a
    return (policies, data, request) : ExceptT String IO _).run
  match r with
  | .error e => return .error { msg := e }
  | .ok (policies, data, request) =>
  match checkPolicies policies with
  | .error (.shapes e) => return .error { msg := e }
  | .error (.report rep) =>
    return .error { msg := s!"the policy base does not conform to the policy shapes: {rep.results.length} results",
                    results := rep.results }
  | .error (.valueless vcs) =>
    match vcs with
    | vc :: _ =>
      return .error { msg := s!"value class {(Term.iri vc.cls).toNTriples}: the constant {(Term.lit vc.value).toNTriples} has no value in a recognized datatype" }
    | [] => return .error { msg := "a value class has a constant without a value" }
  | .ok () =>
  match polMentions data with
  | t :: _ => return .error { msg := s!"the data mentions the policy vocabulary, which only the policy base may: {clip (tripleText t)}" }
  | [] => return .ok { policies, data, request }

/-- A text without its final newlines. -/
def stripEnd (s : String) : String := String.ofList (s.toList.reverse.dropWhile (· == '\n')).reverse

/-- The decision graph as N-Triples. -/
def graphText (G : Graph) : Except String String := G.toNTriples

-- @tg: implements:: [[openspec:policy-decisions#Finder commands]]
/-- The patterns as N-Triples. -/
def patternText (K : Kind) (R : Request) : Except String String := (pattern K R).toNTriples

/-- Write a file; `.error` carries the message. -/
private def writeOut (p : System.FilePath) (s : String) : IO (Except String Unit) := do
  match ← (IO.FS.writeFile p s).toBaseIO with
  | .ok () => return .ok ()
  | .error e => return .error s!"cannot write {p}: {e}"

/-! ## Evidence -/

/-- A piece of evidence as read: accepted for the decision, or screened out with a reason. -/
structure Read (α : Type) where
  value : Option α := none
  screened : Option Reason := none

private def readCert (what : String) : Option System.FilePath → IO (Except String (Read Certificate))
  | none => return .ok {}
  | some p => do
    match ← (readText what p).run with
    | .error e => return .error e
    | .ok s =>
    match Certificate.parse s with
    | .error e => return .error s!"{what} {p}: {clip e}"
    | .ok c =>
      match Check.Cli.oversizedRef? c with
      | some why => return .ok { screened := some (.rejected what why) }
      | none => return .ok { value := some c }

private def readModel (what : String) : Option System.FilePath → IO (Except String (Read Countermodel))
  | none => return .ok {}
  | some p => do
    match ← (readText what p).run with
    | .error e => return .error e
    | .ok s =>
    match Countermodel.parse s with
    | .error e => return .error s!"{what} {p}: {clip e}"
    | .ok m => return .ok { value := some m }

/-- What a decision reports. -/
structure Outcome where
  decision : Decision
  reasons : List Reason
  evidence : List (String × String)
  triples : Nat
  facts : Nat
  /-- The domain rules of a decision under `--axioms`: their names and digest. -/
  axioms : Option (List String × String) := none

def Outcome.exitCode (o : Outcome) : UInt32 :=
  match o.decision with
  | .permit => 0
  | .deny => 5
  | .inconsistent => 4
  | .notDecided _ => if o.reasons.any (·.isRejected) then 2 else 1

def verdictName : UInt32 → String
  | 0 => "proven" | 1 => "unknown" | 2 => "rejected" | 3 => "input-error" | 4 => "inconsistent"
  | _ => "refuted"

def theoremOf : Decision → Option String
  | .permit => some "decide_permit_sound"
  | .deny => some "decide_deny_sound"
  | .inconsistent => some "decide_inconsistent_sound"
  | .notDecided _ => none

def decisionText : Decision → String
  | .permit => "Decision: PERMIT. By decide_permit_sound, the decision graph RDFS-entails the permission pattern and not the prohibition pattern; by permit_consistent, it has an RDFS model."
  | .deny => "Decision: DENY. By decide_deny_sound, the decision graph RDFS-entails the prohibition pattern: a prohibition applies, and it overrides every permission."
  | .inconsistent => "Decision: INCONSISTENT. By decide_inconsistent_sound, the decision graph has no RDFS model, so nothing about the request is meaningful."
  | .notDecided _ => "Decision: NOT DECIDED. The evidence proves neither a permit nor a deny; a guard refuses the call."

/-- The decision under domain rules as text: every theorem is relative to the rules. -/
def decisionTextUnder : Decision → String
  | .permit => "Decision: PERMIT. By decide_permit_sound_under, the decision graph with the domain rules RDFS-entails the permission pattern and not the prohibition pattern; by permit_consistent_under, it has an RDFS model that satisfies the rules."
  | .deny => "Decision: DENY. By decide_deny_sound_under, the decision graph with the domain rules RDFS-entails the prohibition pattern: a prohibition applies, and it overrides every permission."
  | .inconsistent => "Decision: INCONSISTENT. By decide_inconsistent_sound_under, no RDFS model of the decision graph satisfies the domain rules, so nothing about the request is meaningful."
  | .notDecided _ => "Decision: NOT DECIDED. The evidence proves neither a permit nor a deny under the domain rules; a guard refuses the call."

-- @tg: implements:: [[openspec:policy-decisions#Policy command line]]
/-- Decide over the checked input with the evidence the flags name. -/
def runDecide (a : Args) (i : Input) : IO (Except String Outcome) := do
  let r ← (do
    let permit ← ExceptT.mk (readCert permitWhat a.permit)
    let absence ← ExceptT.mk (readModel absenceWhat a.absence)
    let deny ← ExceptT.mk (readCert denyWhat a.deny)
    let clash ← ExceptT.mk (readCert clashWhat a.clash)
    let Ax ← Check.Cli.readAxiomsFor RDFS.rdfsRules a.axioms
    return (permit, absence, deny, clash, Ax) : ExceptT String IO _).run
  match r with
  | .error e => return .error e
  | .ok (permit, absence, deny, clash, Ax) =>
  let R := i.request
  let G := decisionGraph i.policies i.data R
  let ev : Evidence := { permit := permit.value, absence := absence.value, deny := deny.value,
                         clash := clash.value }
  let under := a.axioms.isSome
  let acceptC := if under then acceptCertUnder Ax G else acceptCert G
  let acceptA := if under then acceptAbsenceUnder Ax G else acceptAbsence G
  let acceptK := if under then acceptClashUnder Ax G else acceptClash G
  let d := if under then decideOnUnder Ax G R ev else decideOn G R ev
  let screened := [clash.screened, deny.screened, permit.screened, absence.screened].filterMap id
  let reasons := match d with | .notDecided rs => screened ++ rs | _ => screened
  let status (r : Option (Except String Unit)) (screen : Option Reason) (detail : String) :
      Option String :=
    match screen, r with
    | some s, _ => some s.text
    | none, some (.ok ()) => some s!"accepted ({detail})"
    | none, some (.error e) => some s!"rejected: {clip e}"
    | none, none => none
  let bound (e : Option Envelope) : String :=
    if e.isSome then "bound to the decision graph by its envelope" else "no envelope"
  let certDetail (c : Option Certificate) : String :=
    match c with
    | none => ""
    | some c =>
      let at_ (l : String) : String :=
        match c.mapping.lookup ⟨l⟩ with | some t => clip t.toNTriples | none => "?"
      let inst := if c.clash.isSome || c.mapping.isEmpty then "" else
        s!"; rule {at_ "r"} (assignee {at_ "ca"}, action {at_ "cx"}, target {at_ "ct"}, purpose {at_ "cu"})"
      s!"{c.nodes.length} nodes, {bound c.envelope}{inst}"
  let modelDetail (m : Option Countermodel) : String :=
    match m with
    | none => ""
    | some m => s!"{m.model.n} sorts, {bound m.envelope}"
  let pp := pattern .permission R
  let pn := pattern .prohibition R
  let evidence := [
    ("permit", status (ev.permit.map (acceptC pp)) permit.screened (certDetail ev.permit)),
    ("absence", status (ev.absence.map (acceptA pn none)) absence.screened (modelDetail ev.absence)),
    ("deny", status (ev.deny.map (acceptC pn)) deny.screened (certDetail ev.deny)),
    ("clash", status (ev.clash.map acceptK) clash.screened (certDetail ev.clash))].filterMap
      fun (k, v) => v.map (k, ·)
  return .ok { decision := d, reasons, evidence, triples := G.size,
               facts := (valueFacts (baseGraph i.policies i.data R)).length,
               axioms := Check.Cli.axiomsOf under Ax }

def evidenceName : String → String
  | "permit" => "Permission certificate"
  | "absence" => "Absence countermodel"
  | "deny" => "Prohibition certificate"
  | _ => "Clash certificate"

def requestText (R : Request) : String :=
  s!"agent {(Term.iri R.agent).toNTriples}, action {(Term.iri R.action).toNTriples}, target {(Term.iri R.target).toNTriples}, purpose {(Term.iri R.purpose).toNTriples}"

/-- Run the command: the exit code and the output. -/
def run (args : List String) : IO (UInt32 × String) := do
  if args.isEmpty || args.contains "--help" then return (if args.isEmpty then 3 else 0, usage)
  let json := args.contains "--json"
  let inputError (e : InputError) : UInt32 × String :=
    (3, if json then
          (Json.mkObj ([("verdict", Json.str "input-error"), ("exit", (3 : Nat)),
                        ("reason", Json.str e.msg)] ++
            (if e.results.isEmpty then [] else [("shacl", Json.arr (e.results.map resultJson).toArray)]))).compress
        else "\n".intercalate (e.results.map resultText ++ [s!"Verdict: INPUT ERROR: {e.msg}"]))
  match parseArgs args with
  | .error e => return (3, if json then (inputError { msg := e }).2 else s!"{e}\n{usage}")
  | .ok a =>
  match a.command with
  | "patterns" =>
    match ← (readRequest a).run with
    | .error e => return inputError { msg := e }
    | .ok R =>
    match patternText .permission R, patternText .prohibition R with
    | .ok pp, .ok pn =>
      match a.out with
      | none => return (0, s!"# permission pattern\n{pp}# prohibition pattern\n{pn}" |> stripEnd)
      | some dir =>
        match ← writeOut (dir / "permission.nt") pp, ← writeOut (dir / "prohibition.nt") pn with
        | .ok (), .ok () => return (0, s!"Wrote {dir / "permission.nt"} and {dir / "prohibition.nt"}")
        | .error e, _ | _, .error e => return inputError { msg := e }
    | .error e, _ | _, .error e => return inputError { msg := e }
  | "graph" =>
    match ← readInput a with
    | .error e => return inputError e
    | .ok i =>
    match graphText (decisionGraph i.policies i.data i.request) with
    | .error e => return inputError { msg := e }
    | .ok s =>
      match a.out with
      | none => return (0, stripEnd s)
      | some p =>
        match ← writeOut p s with
        | .ok () => return (0, s!"Wrote the decision graph to {p}")
        | .error e => return inputError { msg := e }
  | _ =>
    match ← readInput a with
    | .error e => return inputError e
    | .ok i =>
    match ← runDecide a i with
    | .error e => return inputError { msg := e }
    | .ok o =>
    let code := o.exitCode
    if a.json then
      let thm := if o.axioms.isSome then theoremOfUnder o.decision else theoremOf o.decision
      return (code, (Json.mkObj <| [("decision", Json.str o.decision.name),
        ("verdict", Json.str (verdictName code)), ("exit", code.toNat),
        ("theorem", match thm with | some t => Json.str t | none => Json.null)] ++
        (match o.axioms with
         | some (ns, d) => [("axioms", Json.mkObj [("rules", Json.arr (ns.toArray.map (Json.str ∘ clipWord))),
             ("count", ns.length), ("digest", Json.str d), ("trust", Json.str axiomsTrust)])]
         | none => []) ++ [
        ("reasons", Json.arr (o.reasons.map (Json.str ·.text)).toArray),
        ("evidence", Json.mkObj (o.evidence.map fun (k, v) => (k, Json.str v))),
        ("triples", o.triples), ("valueFacts", o.facts)]).compress)
    let head := [s!"LeanRDF policy: {requestText i.request}",
      s!"Decision graph: {o.triples} triples, {o.facts} value {if o.facts == 1 then "fact" else "facts"}; the policy base conforms to the policy shapes"]
    let evLines := o.evidence.map fun (k, v) => s!"{evidenceName k}: {v}"
    let reasonLines := o.reasons.map (s!"  Reason: " ++ ·.text)
    let axLines := match o.axioms with
      | some (ns, d) => [s!"Axioms: {ns.length} domain {if ns.length == 1 then "rule" else "rules"} ({axiomsText ns}), digest {d}; {axiomsTrust}"]
      | none => []
    let final := if o.axioms.isSome then decisionTextUnder o.decision else decisionText o.decision
    return (code, "\n".intercalate (head ++ axLines ++ evLines ++ reasonLines ++ [final]))

end LeanRDF.Policy.Cli
