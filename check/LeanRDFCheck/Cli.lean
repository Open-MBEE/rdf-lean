import LeanRDFCheck.Verdict
import LeanRDFCheck.Emit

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
-/

namespace LeanRDF.Check.Cli

open Cert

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

/-- The usage text. -/
def usage : String :=
  "usage: leanrdf-check --data DATA [--query QUERY] (--cert CERT.json | --countermodel MODEL.json) [--rules simple|rdf|rdfs|owl|el] [--datatypes xsd:integer,...] [--json] [--emit-envelope OUT.json] [--emit-lean OUT.lean]\n" ++
  "Checks a LeanRDF certificate with the verified checker. DATA and QUERY are N-Triples, or\n" ++
  "Turtle when the name ends in .ttl. A clash certificate is checked without --query.\n" ++
  "A countermodel refutes the query under simple, rdf or rdfs.\n" ++
  "--datatypes checks under simple, rdf or rdfs over recognized XSD datatypes (xsd:string,\n" ++
  "xsd:integer, xsd:decimal, xsd:boolean, xsd:dateTime), modulo their values; a countermodel\n" ++
  "with --datatypes refutes over them.\n" ++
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
    if c.clash.isSome && a.datatypes.isNone && a.regime.clashRules?.isNone then
      throw s!"clash certificates are checked under rdfs, owl or el, not {a.regime.name}"
    let gd ← match g.digest with
      | .ok d => pure d
      | .error e => throw s!"data: {e}"
    let qd ← match q.digest with
      | .ok d => pure d
      | .error e => throw s!"query: {e}"
    return (g, q, c, gd, qd) : ExceptT String IO (Graph × Graph × Certificate × String × String)).run
  match r with
  | .error e => return { verdict := .inputError, regime := some a.regime, reason := some e }
  | .ok (g, q, c, gd, qd) =>
    let isClash := c.clash.isSome
    -- the rule list and the regime name the envelope binds
    let (digest, regimeName) := match a.datatypes with
      | none => (a.regime.digest, a.regime.name)
      | some ds => (rulesDigest (a.regime.rulesOver ds), a.regime.overName ds)
    let base : Report := { verdict := .proven, regime := some a.regime, dataTriples := some g.size,
                           datatypes := a.datatypes,
                           queryTriples := if isClash then none else some q.size,
                           nodes := some c.nodes.length, goals := c.goals,
                           graphDigest := some gd, queryDigest := if isClash then none else some qd,
                           bound := if c.envelope.isSome then none else some false,
                           clash := c.clash.map (·.rule),
                           skipped := let k := a.regime.skippedText g
                             if k.isEmpty then none else some k }
    let base ← match c.envelope with
      | none => pure base
      | some e =>
        match e.verifyDigest g q digest regimeName with
        | .error why => return { base with verdict := .rejected, reason := some (clip why) }
        | .ok () => pure { base with bound := some true }
    let checked : Except String Unit := match oversizedRef? c, danglingGoal? c with
      | some why, _ => .error why
      | none, some why => .error why
      | none, none =>
        match a.datatypes, isClash with
        | none, true => checkRegimeClash a.regime g c
        | none, false => checkRegime a.regime g q c
        | some ds, true => checkRegimeClashOver a.regime ds g c
        | some ds, false => checkRegimeOver a.regime ds g q c
    match checked with
    | .error e => return { base with verdict := .rejected, reason := some (clip e) }
    | .ok () =>
      let accepted := if isClash then { base with verdict := .inconsistent }
        else { base with mapping := c.mapping }
      let accepted ← match a.emitLean, isClash, a.datatypes with
        | some out, false, none => emitLean a out g q c accepted
        | _, _, _ => pure accepted
      if accepted.verdict == .inputError then return accepted
      let some out := a.emitEnvelope | return accepted
      let thm := (accepted.theoremName).getD ""
      let rulesRef : RulesRef := ⟨regimeName, digest⟩
      let env : Envelope := ⟨gd, qd, rulesRef, regimeName, checkerName, LeanRDF.toolchain, thm⟩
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
    return (g, q, m, cr, gd, qd) : ExceptT String IO _).run
  match r with
  | .error e => return { verdict := .inputError, regime := some a.regime, reason := some e }
  | .ok (g, q, m, cr, gd, qd) =>
    let base : Report := { verdict := .refuted, regime := some a.regime, dataTriples := some g.size,
                           queryTriples := some q.size, graphDigest := some gd, queryDigest := some qd,
                           sorts := some m.model.n, datatypes := a.datatypes,
                           bound := if m.envelope.isSome then none else some false }
    let (digest, regimeName) := match a.datatypes with
      | none => (a.regime.digest, a.regime.name)
      | some ds => (rulesDigest (a.regime.rulesOver ds), a.regime.overName ds)
    let base ← match m.envelope with
      | none => pure base
      | some e =>
        match e.verifyDigest g q digest regimeName with
        | .error why => return { base with verdict := .rejected, reason := some (clip why) }
        | .ok () => pure { base with bound := some true }
    let checked := match a.datatypes with
      | none => Model.checkCountermodel cr g q m.model
      | some ds => Model.checkCountermodelOver ds cr g q m.model
    match checked with
    | .ok () => return base
    | .error e => return { base with verdict := .rejected, reason := some (clip e) }

/-- Run the command: the exit code and the output. -/
def run (args : List String) : IO (UInt32 × String) := do
  if args.isEmpty || args.contains "--help" then return (if args.isEmpty then 3 else 0, usage)
  match parseArgs args with
  | .error e =>
    let r : Report := { verdict := .inputError, reason := some e }
    return (3, if args.contains "--json" then r.toJson.compress else s!"{e}\n{usage}")
  | .ok a =>
    let r ← match a.countermodel with
      | some p => checkCountermodelFile a p
      | none => check a
    return (r.verdict.exitCode, if a.json then r.toJson.compress else r.toText)

end LeanRDF.Check.Cli
