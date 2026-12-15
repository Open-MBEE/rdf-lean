import LeanRDFCheck.Verdict
import LeanRDFCheck.Emit
import LeanRDFCheck.Memory
import LeanRDFCheck.Explain

/-!
# The `leanrdf-check` command line

`leanrdf-check --data DATA --query QUERY --cert CERT [--rules REGIME] [--json]
[--emit-envelope OUT] [--emit-lean OUT.lean]` reads the data and the query (N-Triples, or Turtle when the name ends in
`.ttl`) and a certificate, verifies the certificate's envelope when it has one, checks the
certificate with `checkRegime`, and reports. It never searches: a certificate is accepted or
rejected, so the verdicts are `proven` (exit 0), `rejected` (exit 2), `input-error` (exit 3) and,
for a clash certificate (no `--query`), `inconsistent` (exit 4).

The envelope is verified beside the proof, by recomputing the digests of what was read; it can
make a check fail, never pass.

`--emit-lean OUT.lean` writes, for an accepted query certificate that is small
(`Certificate.isSmallK`), a Lean file that replays it in the kernel (`LeanRDFCheck.Emit`).

With `--statements FILE.jsonl --view now|asof:T|history [--valid-at MS]` in place of `--data`,
the data is the export of a statement graph in a view, and the certificate is a memory
certificate whose citations are checked too (`checkMemRegime`); its envelope's `export` digest
is recomputed. `leanrdf-check impact --statements FILE.jsonl --from VIEW --to VIEW CERT…` says
of each memory certificate whether a change of view impacts it.
-/

namespace LeanRDF.Check.Cli

open Cert
open Lean (Json)

/-- Command-line arguments. -/
structure Args where
  data : Option System.FilePath := none
  query : Option System.FilePath := none
  cert : Option System.FilePath := none
  regime : Regime := .rdfs
  json : Bool := false
  emitEnvelope : Option System.FilePath := none
  countermodel : Option System.FilePath := none
  emitLean : Option System.FilePath := none
  /-- A `@tg:` edge for the theorem of the replay file. -/
  emitLeanTag : Option String := none
  /-- `--datatypes`: the recognized XSD datatypes, in `DType` order. -/
  datatypes : Option (List Xsd.DType) := none
  statements : Option System.FilePath := none
  view : Option String := none
  validAt : Option Int := none
  /-- `--axioms`: a file of domain rules (`LeanRDF.DomainRules.parse`). -/
  axioms : Option System.FilePath := none
  /-- `--minimize`: minimize an accepted certificate (`Certificate.minimize`). -/
  minimize : Bool := false
  /-- `--out`: where `--minimize` writes the minimized certificate. -/
  out : Option System.FilePath := none
  /-- `--explain`: explain the verdict from the accepted, minimized certificate. -/
  explain : Bool := false

/-- The usage text. -/
def usage : String :=
  "usage: leanrdf-check --data DATA [--query QUERY] (--cert CERT.json | --countermodel MODEL.json) [--rules simple|rdf|rdfs|owl|el] [--axioms RULES.n3] [--datatypes xsd:integer,...] [--json] [--emit-envelope OUT.json] [--emit-lean OUT.lean] [--minimize [--out OUT.json]] [--explain]\n" ++
  "       leanrdf-check --statements FILE.jsonl [--view now|asof:T|history] [--valid-at MS] --query QUERY --cert CERT.json [--rules R] [--json] [--emit-envelope OUT.json]\n" ++
  "       leanrdf-check impact --statements FILE.jsonl --from VIEW --to VIEW [--rules R] [--json] CERT.json…\n" ++
  "Checks a LeanRDF certificate with the verified checker. DATA and QUERY are N-Triples, or\n" ++
  "Turtle when the name ends in .ttl. A clash certificate is checked without --query.\n" ++
  "A countermodel refutes the query under simple, rdf or rdfs.\n" ++
  "--datatypes checks under simple, rdf or rdfs over recognized XSD datatypes (xsd:string,\n" ++
  "xsd:integer, xsd:decimal, xsd:boolean, xsd:dateTime), modulo their values; a countermodel\n" ++
  "with --datatypes refutes over them.\n" ++
  "--axioms checks under the regime extended by the domain rules of RULES.n3 (an N3 subset):\n" ++
  "the verdict is g ∪ R ⊨ q, and it rests on those rules, which are trusted input.\n" ++
  "--minimize keeps the nodes the query (or the clash) depends on, renumbered, and checks the\n" ++
  "result again; --out writes it. --explain prints the derivation of each query triple from the\n" ++
  "accepted, minimized certificate, or what an accepted countermodel makes false.\n" ++
  "With --statements the data is the export of the statement records in the view, and the\n" ++
  "certificate's citations are checked. A VIEW is now, asof:T or history, then @MS for a\n" ++
  "valid-time point. impact prints impacted, holds, unknown (not strict) or rejected per certificate.\n" ++
  "Exit codes: 0 proven, 2 certificate rejected, 3 input error, 4 inconsistent, 5 refuted."

-- @tg: implements:: [[openspec:certificate-check#Recognized datatypes option]]
/-- Read the arguments; `.error` carries the message. -/
def parseArgs : List String → Except String Args :=
  go {}
where
  go (a : Args) : List String → Except String Args
    | [] => .ok a
    | "--data" :: p :: rest => go { a with data := some p } rest
    | "--query" :: p :: rest => go { a with query := some p } rest
    | "--cert" :: p :: rest => go { a with cert := some p } rest
    | "--rules" :: r :: rest =>
      match Regime.ofName? r with
      | some rg => go { a with regime := rg } rest
      | none => .error s!"unknown regime {r}: expected simple, rdf, rdfs, owl or el"
    | "--json" :: rest => go { a with json := true } rest
    | "--datatypes" :: ds :: rest =>
      match parseDatatypes ds with
      | .ok ds => go { a with datatypes := some ds } rest
      | .error e => .error e
    | "--countermodel" :: p :: rest => go { a with countermodel := some p } rest
    | "--emit-envelope" :: p :: rest => go { a with emitEnvelope := some p } rest
    | "--emit-lean" :: p :: rest => go { a with emitLean := some p } rest
    | "--emit-lean-tag" :: t :: rest => go { a with emitLeanTag := some t } rest
    | "--statements" :: p :: rest => go { a with statements := some p } rest
    | "--view" :: v :: rest => go { a with view := some v } rest
    | "--axioms" :: p :: rest => go { a with axioms := some p } rest
    | "--minimize" :: rest => go { a with minimize := true } rest
    | "--out" :: p :: rest => go { a with out := some p } rest
    | "--explain" :: rest => go { a with explain := true } rest
    | "--valid-at" :: d :: rest =>
      match d.toInt? with
      | some d => go { a with validAt := some d } rest
      | none => .error s!"--valid-at expects epoch milliseconds, not {d}"
    | arg :: _ => .error s!"unexpected argument {arg}"

/-- The byte offset of the first byte that does not continue well-formed UTF-8 (RFC 3629 §3:
no overlong forms, no surrogates, nothing past U+10FFFF), if any. -/
def firstBadUTF8 (b : ByteArray) : Option Nat := Id.run do
  let mut i := 0
  while i < b.size do
    let c := b[i]!.toNat
    let (n, lo, hi) :=
      if c < 0x80 then (0, 0, 0)
      else if 0xC2 ≤ c && c ≤ 0xDF then (1, 0x80, 0xBF)
      else if c == 0xE0 then (2, 0xA0, 0xBF)
      else if c == 0xED then (2, 0x80, 0x9F)
      else if 0xE1 ≤ c && c ≤ 0xEF then (2, 0x80, 0xBF)
      else if c == 0xF0 then (3, 0x90, 0xBF)
      else if 0xF1 ≤ c && c ≤ 0xF3 then (3, 0x80, 0xBF)
      else if c == 0xF4 then (3, 0x80, 0x8F)
      else (4, 0, 0)
    if n == 4 then return some i
    for k in [1:n+1] do
      let d := b[i + k]?.map (·.toNat)
      let (l, h) := if k == 1 then (lo, hi) else (0x80, 0xBF)
      unless d.any (fun d => l ≤ d && d ≤ h) do return some (i + k)
    i := i + n + 1
  return none

/-- Line and column (in characters) of a byte offset of UTF-8 text. -/
private def lineCol (b : ByteArray) (off : Nat) : Nat × Nat := Id.run do
  let mut line := 1
  let mut col := 1
  for i in [0:off] do
    let c := b[i]!
    if c == 10 then line := line + 1; col := 1
    else if c &&& 0xC0 != 0x80 then col := col + 1
  return (line, col)

private def readText (what : String) (path : System.FilePath) : ExceptT String IO String := do
  match ← (IO.FS.readBinFile path).toBaseIO with
  | .error e => throw s!"cannot read {what} {path}: {e}"
  | .ok b =>
    match String.fromUTF8? b with
    | some s => return s
    | none =>
      let off := (firstBadUTF8 b).getD 0
      let (line, col) := lineCol b off
      let byte := (b[off]?.map fun x => s!"byte 0x{String.ofList (Nat.toDigits 16 x.toNat)}").getD "end of file"
      throw s!"{what} {path}:{line}:{col}: not UTF-8: {byte} at byte offset {off}"

/-- Read a graph: Turtle for `.ttl`, N-Triples otherwise. -/
def readGraph (what : String) (path : System.FilePath) : ExceptT String IO Graph := do
  let src ← readText what path
  if path.extension == some "ttl" then
    match Turtle.parse src with
    | .ok g => return g
    | .error e => throw s!"{what} {path}:{e}"
  else
    match NTriples.parse src with
    | .ok g => return g
    | .error e => throw s!"{what} {path}:{e}"

-- @tg: implements:: [[openspec:domain-rules#Domain rules option]]
/-- Read a file of domain rules (`LeanRDF.DomainRules.parse`); errors carry the line and
column. -/
def readAxioms (path : System.FilePath) : ExceptT String IO (List Rule) := do
  let src ← readText "axioms" path
  match DomainRules.parse src with
  | .ok R => return R
  | .error e => throw s!"axioms {path}:{e}"

/-- Read the domain rules of `--axioms`, if given, and check their names against the rules of
the regime. -/
def readAxiomsFor (regime : List Rule) : Option System.FilePath → ExceptT String IO (List Rule)
  | none => pure []
  | some p => do
    let R ← readAxioms p
    match DomainRules.checkNames regime R with
    | .ok () => return R
    | .error e => throw s!"axioms {p}: {e}"

/-- The report fields of the domain rules of a check. -/
def axiomsOf (supplied : Bool) (R : List Rule) : Option (List String × String) :=
  if supplied then some (R.map (·.name), axiomsDigest R) else none

private def need {α : Type} (what : String) : Option α → ExceptT String IO α
  | some x => pure x
  | none => throw s!"missing --{what}\n{usage}"

/-- A node id or premise too large to name a node of the certificate, as the reason of a
rejection. The checker rejects every such certificate (a node's id must be its position, and a
premise an earlier node), but its reason would write the number in decimal, which takes time
quadratic in its length; the reason given here names only its size. Goals are not looked at: a
query certificate's checker does not read them. -/
def oversizedRef? (c : Certificate) : Option String :=
  let bound := 10 ^ maxWord
  let big (n : Nat) : Bool := n ≥ bound
  match c.nodes.find? (fun n => big n.id || n.premises.any big) with
  | some n =>
    some s!"node {numberText n.id}: an id or a premise of {maxWord} digits or more names no node"
  | none =>
    match c.clash with
    | some k =>
      if k.premises.any big then some s!"clash: a premise of {maxWord} digits or more names no node"
      else none
    | none => none

-- @tg: implements:: [[openspec:kernel-check#Kernel replay of recorded certificates]]
/-- Write the kernel replay of an accepted query certificate when it is small; a certificate
over the bounds gets no file, and the report says so. -/
def emitLean (a : Args) (out : System.FilePath) (g q : Graph) (c : Certificate) (r : Report) :
    IO Report := do
  let gl := g.toList
  let ql := q.toList
  -- the kernel checker accepts what it is asked to replay, or nothing is written
  unless c.isSmallK a.regime.rules gl ql && checkRegimeK a.regime gl ql c do
    return { r with small := some false }
  let some data := a.data | return r
  let some query := a.query | return r
  let some cert := a.cert | return r
  let text := Emit.render ⟨a.regime, data, query, cert, out, a.emitLeanTag⟩ gl ql c
  match ← (IO.FS.writeFile out text).toBaseIO with
  | .ok () => return { r with small := some true, emittedLean := some out.toString }
  | .error e => return { verdict := .inputError, regime := some a.regime,
                         reason := some s!"cannot write {out}: {e}" }

/-- The checker that writes envelopes. -/
def checkerName : String := "leanrdf-check " ++ release

/-- A goal of a query certificate that names no node, as the reason of a rejection. The
checker of a query certificate does not read the goals, so it accepts such a certificate, but
the report repeats the goals as ids of nodes; found by `leanrdf-fuzz`'s structural mutants
(add-differential-testing). A clash certificate's goals are not looked at either. -/
def danglingGoal? (c : Certificate) : Option String :=
  if c.clash.isSome then none
  else (c.goals.find? (· ≥ c.nodes.length)).map fun g => s!"goal {numberText g} is not a node"

-- @tg: implements:: [[openspec:certificate-check#Certificate check command]]
-- @tg: implements:: [[openspec:certificate-check#Envelope verification]]
/-- Check a certificate and build the report: read, digest, verify the envelope, check, and
write the version-2 certificate when asked. -/
def check (a : Args) : IO Report := do
  let r ← (do
    let g ← readGraph "data" (← need "data" a.data)
    let certPath ← need "cert" a.cert
    let c ← match Certificate.parse (← readText "certificate" certPath) with
      | .ok c => pure c
      | .error e => throw s!"certificate {certPath}: {clip e}"
    -- a clash certificate has no query; a query certificate needs one
    let q ← match c.clash, a.query with
      | some _, some _ => throw "a clash certificate is checked without --query"
      | some _, none => pure (Graph.ofList [])
      | none, _ => readGraph "query" (← need "query" a.query)
    if a.datatypes.isSome && !a.regime.hasOver then
      throw s!"--datatypes is checked under simple, rdf or rdfs, not {a.regime.name}"
    if a.axioms.isSome && a.datatypes.isSome then
      throw "--axioms is not checked with --datatypes"
    if a.axioms.isSome && a.emitLean.isSome then
      throw "--emit-lean replays certificates of the regimes, not under --axioms"
    let R ← readAxiomsFor (a.regime.rulesFor g) a.axioms
    if c.clash.isSome && a.datatypes.isNone && a.regime.clashRules?.isNone then
      throw s!"clash certificates are checked under rdfs, owl or el, not {a.regime.name}"
    let gd ← match g.digest with
      | .ok d => pure d
      | .error e => throw s!"data: {e}"
    let qd ← match q.digest with
      | .ok d => pure d
      | .error e => throw s!"query: {e}"
    return (g, q, c, gd, qd, R) : ExceptT String IO (Graph × Graph × Certificate × String × String × List Rule)).run
  match r with
  | .error e => return { verdict := .inputError, regime := some a.regime, reason := some e }
  | .ok (g, q, c, gd, qd, R) =>
    let isClash := c.clash.isSome
    -- the rule list and the regime name the envelope binds
    let (digest, regimeName) := match a.datatypes with
      | none => (a.regime.digestUnder R, a.regime.name)
      | some ds => (rulesDigest (a.regime.rulesOver ds), a.regime.overName ds)
    let base : Report := { verdict := .proven, regime := some a.regime, dataTriples := some g.size,
                           datatypes := a.datatypes,
                           queryTriples := if isClash then none else some q.size,
                           nodes := some c.nodes.length, goals := c.goals,
                           graphDigest := some gd, queryDigest := if isClash then none else some qd,
                           bound := if c.envelope.isSome then none else some false,
                           clash := c.clash.map (·.rule),
                           axioms := axiomsOf a.axioms.isSome R,
                           skipped := let k := a.regime.skippedText g
                             if k.isEmpty then none else some k }
    let base ← match c.envelope with
      | none => pure base
      | some e =>
        match e.verifyUnder g q digest regimeName R with
        | .error why => return { base with verdict := .rejected, reason := some (clip why) }
        | .ok () => pure { base with bound := some true }
    let runCheck (c : Certificate) : Except String Unit := match oversizedRef? c, danglingGoal? c with
      | some why, _ => .error why
      | none, some why => .error why
      | none, none =>
        if a.axioms.isSome then
          if isClash then checkRegimeClashUnder a.regime R g c
          else checkRegimeUnder a.regime R g q c
        else
        match a.datatypes, isClash with
        | none, true => checkRegimeClash a.regime g c
        | none, false => checkRegime a.regime g q c
        | some ds, true => checkRegimeClashOver a.regime ds g c
        | some ds, false => checkRegimeOver a.regime ds g q c
    match runCheck c with
    | .error e => return { base with verdict := .rejected, reason := some (clip e) }
    | .ok () =>
      let accepted := if isClash then { base with verdict := .inconsistent }
        else { base with mapping := c.mapping }
      -- minimize and explain an accepted certificate only; the query is the one the checker
      -- reads: modulo values with --datatypes, none for a clash certificate
      let (c, accepted) ← if a.minimize || a.explain then do
          let qc := if isClash then Graph.ofList [] else match a.datatypes with
            | some ds => q.vnorm ds
            | none => q
          let cm := c.minimize qc
          -- minimize_accepted proves that this check passes; it is run again all the same
          match runCheck cm with
          | .error e =>
            let why := s!"the minimized certificate is rejected: {clip e}"
            return { base with verdict := .rejected, reason := some why }
          | .ok () =>
            let accepted := { accepted with minimized := some (c.nodes.length, cm.nodes.length) }
            let accepted := if a.explain then
                let e := explanationOf (if a.axioms.isSome then R.map (·.name) else []) qc cm
                let rendered := (Explain.toJson e c.nodes.length, Explain.toText e c.nodes.length)
                { accepted with explanation := some rendered }
              else accepted
            match a.out with
            | none => pure (cm, accepted)
            | some out =>
              match ← (IO.FS.writeFile out (cm.render ++ "\n")).toBaseIO with
              | .ok () => pure (cm, { accepted with minimizedOut := some out.toString })
              | .error e => return { verdict := .inputError, regime := some a.regime,
                                     reason := some s!"cannot write {out}: {e}" }
        else pure (c, accepted)
      let accepted ← match a.emitLean, isClash, a.datatypes with
        | some out, false, none => emitLean a out g q c accepted
        | _, _, _ => pure accepted
      if accepted.verdict == .inputError then return accepted
      let some out := a.emitEnvelope | return accepted
      let thm := (accepted.theoremName).getD ""
      let rulesRef : RulesRef := ⟨regimeName, digest⟩
      let env : Envelope :=
        { graph := gd, query := qd, rules := rulesRef, regime := regimeName,
          checker := checkerName, toolchain := LeanRDF.toolchain, thm := thm,
          axioms := if a.axioms.isSome then some (AxiomsRef.ofRules R) else none }
      let c2 := { c with version := 2, envelope := some env }
      match ← (IO.FS.writeFile out (c2.render ++ "\n")).toBaseIO with
      | .ok () => return { accepted with emitted := some out.toString }
      | .error e => return { verdict := .inputError, regime := some a.regime,
                             reason := some s!"cannot write {out}: {e}" }

-- @tg: implements:: [[openspec:certificate-check#Countermodel input]]
-- @tg: implements:: [[openspec:certificate-check#Recognized datatypes option]] {note: "countermodels through checkCountermodelOver"}
/-- Check a countermodel to the query: REFUTED (exit 5) when the verified model checker accepts;
with `--datatypes ds`, `checkCountermodelOver ds` checks it and the verdict names `ds`. -/
def checkCountermodelFile (a : Args) (path : System.FilePath) : IO Report := do
  let r ← (do
    let some cr := a.regime.countermodel?
      | throw s!"countermodels refute under simple, rdf or rdfs, not {a.regime.name}"
    let g ← readGraph "data" (← need "data" a.data)
    let q ← readGraph "query" (← need "query" a.query)
    let m ← match Model.Countermodel.parse (← readText "countermodel" path) with
      | .ok m => pure m
      | .error e => throw s!"countermodel {path}: {clip e}"
    unless m.regime == cr do
      throw s!"the countermodel is for {m.regime.name}, not {cr.name}"
    if a.axioms.isSome && a.datatypes.isSome then
      throw "--axioms is not checked with --datatypes"
    let R ← readAxiomsFor (a.regime.rulesFor g) a.axioms
    if a.minimize then throw "--minimize applies to certificates, not countermodels"
    if a.explain && a.datatypes.isSome then
      throw "--explain of a countermodel is not available with --datatypes"
    -- a countermodel that names its datatypes is checked over exactly those
    match a.datatypes with
    | none =>
      unless m.datatypes.isEmpty do
        throw s!"the countermodel is over {datatypesText (Xsd.DType.canon m.datatypes)}: check it with --datatypes"
    | some ds =>
      unless m.datatypes.isEmpty || Xsd.DType.canon m.datatypes == ds do
        throw s!"the countermodel is over {datatypesText (Xsd.DType.canon m.datatypes)}, not {datatypesText ds}"
    let gd ← match g.digest with | .ok d => pure d | .error e => throw s!"data: {e}"
    let qd ← match q.digest with | .ok d => pure d | .error e => throw s!"query: {e}"
    return (g, q, m, cr, gd, qd, R) : ExceptT String IO _).run
  match r with
  | .error e => return { verdict := .inputError, regime := some a.regime, reason := some e }
  | .ok (g, q, m, cr, gd, qd, R) =>
    let base : Report := { verdict := .refuted, regime := some a.regime, dataTriples := some g.size,
                           queryTriples := some q.size, graphDigest := some gd, queryDigest := some qd,
                           sorts := some m.model.n, datatypes := a.datatypes,
                           axioms := axiomsOf a.axioms.isSome R,
                           bound := if m.envelope.isSome then none else some false }
    let (digest, regimeName) := match a.datatypes with
      | none => (a.regime.digestUnder R, a.regime.name)
      | some ds => (rulesDigest (a.regime.rulesOver ds), a.regime.overName ds)
    let base ← match m.envelope with
      | none => pure base
      | some e =>
        match e.verifyUnder g q digest regimeName R with
        | .error why => return { base with verdict := .rejected, reason := some (clip why) }
        | .ok () => pure { base with bound := some true }
    let checked := match a.datatypes with
      | none =>
        if a.axioms.isSome then Model.checkCountermodelUnder cr R g q m.model
        else Model.checkCountermodel cr g q m.model
      | some ds => Model.checkCountermodelOver ds cr g q m.model
    match checked with
    | .ok () =>
      if a.explain then
        let ts := Explain.falseInModel m.model q
        let rendered := (Explain.refutationJson m.model.n ts, Explain.refutationText m.model.n ts)
        return { base with explanation := some rendered }
      else return base
    | .error e => return { base with verdict := .rejected, reason := some (clip e) }


/-! ## Memory checks -/

open LeanRDF.Statements in
/-- Read JSON-lines statement records as a well-formed statement graph. -/
def readStatements (path : System.FilePath) : ExceptT String IO StatementGraph := do
  let src ← readText "statements" path
  let rs ← match readRecords src with
    | .ok rs => pure rs
    | .error e => throw s!"statements {path}: {e}"
  let sg ← match StatementGraph.ofList? rs with
    | .ok sg => pure sg
    | .error e => throw s!"statements {path}: {e}"
  match sg.check with
  | [] => return sg
  | (e, v) :: _ => throw s!"statements {path}: eid {e} breaks {v.name}"

open LeanRDF.Statements in
/-- Read a view: `now`, `asof:T` or `history`, then `@MS` for a valid-time point. -/
def readView (what s : String) : ExceptT String IO View :=
  match View.parse? s with
  | some v => pure v
  | none => throw s!"{what}: expected now, asof:T or history, optionally @MS, not {s}"

/-- The warning of a `history` view. -/
def historyWarning : String :=
  "the view is history: every record is live in it, retracted ones included, so a certificate can rest on a fact and its correction together; use now or asof:T for decisions"

open LeanRDF.Statements in
-- @tg: implements:: [[openspec:certified-memory#Memory command line]]
-- @tg: implements:: [[openspec:certified-memory#Memory envelope fields]] {note: "the export digest is recomputed from the records"}
/-- Check a memory certificate against the export of a statement graph in a view. -/
def checkMemory (a : Args) (path : System.FilePath) : IO Report := do
  let r ← (do
    if a.data.isSome then throw "--statements is given in place of --data, not with it"
    if a.datatypes.isSome then throw "--datatypes is not checked against statement records"
    if a.axioms.isSome then throw "--axioms is not checked against statement records"
    if a.minimize || a.explain then
      throw "--minimize and --explain are not available with --statements"
    let sg ← readStatements path
    let v ← readView "--view" (a.view.getD "now")
    let v := match a.validAt with | some d => { v with valid := .at d } | none => v
    let certPath ← need "cert" a.cert
    let (mc, me) ← match MemCert.parse (← readText "certificate" certPath) with
      | .ok c => pure c
      | .error e => throw s!"certificate {certPath}: {clip e}"
    if mc.cert.clash.isSome then throw "clash certificates are not checked against statement records"
    let q ← readGraph "query" (← need "query" a.query)
    let ed ← match exportDigest sg v with
      | .ok d => pure d
      | .error e => throw s!"export: {e}"
    let qd ← match q.digest with
      | .ok d => pure d
      | .error e => throw s!"query: {e}"
    return (sg, v, mc, me, q, ed, qd) : ExceptT String IO _).run
  match r with
  | .error e => return { verdict := .inputError, regime := some a.regime, reason := some e }
  | .ok (sg, v, mc, me, q, ed, qd) =>
    let base : Report := { verdict := .proven, regime := some a.regime, view := some v.name,
                           records := some sg.records.length, dataTriples := some (sg.toRDF v).size,
                           queryTriples := some q.size, nodes := some mc.cert.nodes.length,
                           goals := mc.cert.goals, citations := some mc.citations.length,
                           strict := some (isStrict sg v mc),
                           warning := if v.tx == .history then some historyWarning else none,
                           graphDigest := some ed, queryDigest := some qd,
                           bound := if mc.cert.envelope.isSome then none else some false }
    let base ← match me.verify mc.cert.envelope ed with
      | .error why => return { base with verdict := .rejected, reason := some why }
      | .ok () =>
        match mc.cert.envelope with
        | none => pure base
        | some e =>
          match e.verifyDigest (sg.toRDF v) q a.regime.digest a.regime.name with
          | .error why => return { base with verdict := .rejected, reason := some (clip why) }
          | .ok () => pure { base with bound := some true }
    let checked : Except String Unit := match oversizedRef? mc.cert with
      | some why => .error why
      | none => checkMemRegime a.regime sg v q mc
    match checked with
    | .error e => return { base with verdict := .rejected, reason := some (clip e) }
    | .ok () =>
      let accepted := { base with mapping := mc.cert.mapping }
      let some out := a.emitEnvelope | return accepted
      let rules : RulesRef := ⟨a.regime.name, a.regime.digest⟩
      let env : Envelope :=
        { graph := ed, query := qd, rules := rules, regime := a.regime.name,
          checker := checkerName, toolchain := LeanRDF.toolchain, thm := a.regime.memTheoremName }
      let mc2 := { mc with cert := { mc.cert with version := 2, envelope := some env } }
      match ← (IO.FS.writeFile out (mc2.render { view := some v, exportDigest := some ed } ++ "\n")).toBaseIO with
      | .ok () => return { accepted with emitted := some out.toString }
      | .error e => return { verdict := .inputError, regime := some a.regime,
                             reason := some s!"cannot write {out}: {e}" }

/-! ## Retraction impact -/

/-- What `impact` says of one certificate. -/
inductive ImpactStatus where
  | impacted | holds | unknown | rejected
  deriving Repr, DecidableEq

def ImpactStatus.name : ImpactStatus → String
  | .impacted => "impacted" | .holds => "holds" | .unknown => "unknown" | .rejected => "rejected"

/-- One line of an impact report. -/
structure ImpactLine where
  cert : String
  status : ImpactStatus
  /-- The cited eids that lose their support, for `impacted`. -/
  eids : List Nat := []
  reason : Option String := none

open LeanRDF.Statements in
-- @tg: implements:: [[openspec:certified-memory#Memory command line]]
-- @tg: implements:: [[openspec:certified-memory#Retraction impact]] {note: "the impact subcommand"}
/-- The impact of a change of view on one memory certificate: `rejected` when it is not
accepted in `v₁` (every node checked, no query), `unknown` when it is not strict there,
`impacted` when a cited record is live in `v₁` and not in `v₂`, and otherwise `holds`, which
`unimpacted_checks_regime` proves. -/
def impactOf (r : Regime) (sg : StatementGraph) (v₁ v₂ : View) (path : String) (mc : MemCert)
    (me : MemEnvelope) : ImpactLine :=
  let ed := exportDigest sg v₁
  match me.exportDigest, ed with
  | some d, .ok e =>
    if d != e then { cert := path, status := .rejected,
                     reason := some s!"envelope: export digest mismatch in {v₁.name}" }
    else go
  | _, _ => go
where
  go : ImpactLine :=
    match checkMemRegime r sg v₁ (Graph.ofList []) mc with
    | .error e => { cert := path, status := .rejected, reason := some (clip e) }
    | .ok () =>
      if !isStrict sg v₁ mc then
        { cert := path, status := .unknown, reason := some "not strict: a fact is neither cited nor a reifying or clock triple" }
      else
        let eids := mc.citations.filter (lost sg v₁ v₂) |>.map (·.eid)
        if eids.isEmpty then { cert := path, status := .holds }
        else { cert := path, status := .impacted, eids := eids.eraseDups,
               reason := some s!"eid {", ".intercalate (eids.eraseDups.map toString)} live in {v₁.name}, not in {v₂.name}" }

/-- `impact --statements FILE --from VIEW --to VIEW [--rules R] [--json] CERT…`. -/
def runImpact (args : List String) : IO (UInt32 × String) := do
  let json := args.contains "--json"
  let fail (e : String) : UInt32 × String :=
    (3, if json then (Json.mkObj [("verdict", "input-error"), ("exit", 3), ("reason", Json.str e)]).compress
        else s!"{e}\n{usage}")
  let rec parse (st : Option String) (fr to : Option String) (rg : Regime) (cs : List String) :
      List String → Except String (Option String × Option String × Option String × Regime × List String)
    | [] => .ok (st, fr, to, rg, cs)
    | "--statements" :: p :: rest => parse (some p) fr to rg cs rest
    | "--from" :: v :: rest => parse st (some v) to rg cs rest
    | "--to" :: v :: rest => parse st fr (some v) rg cs rest
    | "--rules" :: n :: rest =>
      match Regime.ofName? n with
      | some r => parse st fr to r cs rest
      | none => .error s!"unknown regime {n}: expected simple, rdf, rdfs, owl or el"
    | "--json" :: rest => parse st fr to rg cs rest
    | arg :: rest =>
      if arg.startsWith "--" then .error s!"unexpected argument {arg}" else parse st fr to rg (cs ++ [arg]) rest
  match parse none none none .rdfs [] args with
  | .error e => return fail e
  | .ok (st, fr, to, rg, cs) =>
    let r ← (do
      let some st := st | throw "missing --statements"
      let some fr := fr | throw "missing --from"
      let some to := to | throw "missing --to"
      if cs.isEmpty then throw "no certificate given"
      let sg ← readStatements st
      let v₁ ← readView "--from" fr
      let v₂ ← readView "--to" to
      let mcs ← cs.mapM fun p => do
        match LeanRDF.Statements.MemCert.parse (← readText "certificate" (System.FilePath.mk p)) with
        | .ok c => pure (p, c)
        | .error e => throw s!"certificate {p}: {clip e}"
      return (sg, v₁, v₂, mcs) : ExceptT String IO _).run
    match r with
    | .error e => return fail e
    | .ok (sg, v₁, v₂, mcs) =>
      let lines := mcs.map fun (p, mc, me) => impactOf rg sg v₁ v₂ p mc me
      let code : UInt32 := if lines.any (·.status == .rejected) then 2 else 0
      let warn := if v₁.tx == .history || v₂.tx == .history then some historyWarning else none
      if json then
        let line (l : ImpactLine) : Json := Json.mkObj <|
          [("cert", Json.str l.cert), ("status", Json.str l.status.name)] ++
          (if l.eids.isEmpty then [] else [("eids", Lean.toJson l.eids)]) ++
          (match l.reason with | some r => [("reason", Json.str r)] | none => [])
        let j := Json.mkObj <| [("from", Json.str v₁.name), ("to", Json.str v₂.name),
          ("regime", Json.str rg.name), ("exit", Lean.toJson code.toNat)] ++
          (match warn with | some w => [("warning", Json.str w)] | none => []) ++
          [("certificates", Json.arr (lines.map line).toArray)]
        return (code, j.compress)
      else
        let head := (match warn with | some w => s!"Warning: {w}\n" | none => "") ++
          s!"Impact from {v₁.name} to {v₂.name} over {sg.records.length} statement records, under {rg.name}:"
        let body := lines.map fun l =>
          let pad := String.ofList (List.replicate (9 - l.status.name.length) ' ')
          s!"{l.status.name}{pad}{l.cert}" ++ (match l.reason with | some r => s!" ({r})" | none => "")
        return (code, "\n".intercalate (head :: body))

/-- Run the command: the exit code and the output. -/
def run (args : List String) : IO (UInt32 × String) := do
  if args.isEmpty || args.contains "--help" then return (if args.isEmpty then 3 else 0, usage)
  if let "impact" :: rest := args then return ← runImpact rest
  match parseArgs args with
  | .error e =>
    let r : Report := { verdict := .inputError, reason := some e }
    return (3, if args.contains "--json" then r.toJson.compress else s!"{e}\n{usage}")
  | .ok a =>
    let r ← match a.countermodel, a.statements with
      | some p, _ => checkCountermodelFile a p
      | none, some s => checkMemory a s
      | none, none =>
        if a.view.isSome || a.validAt.isSome then
          pure { verdict := .inputError, reason := some "--view and --valid-at need --statements" }
        else if a.out.isSome && !a.minimize then
          pure { verdict := .inputError, reason := some "--out needs --minimize" }
        else check a
    let r := if a.explain && r.verdict == .rejected && r.explanation.isNone then
        { r with explanation := some (Json.null, Explain.noneText) } else r
    return (r.verdict.exitCode, if a.json then r.toJson.compress else r.toText)

end LeanRDF.Check.Cli
