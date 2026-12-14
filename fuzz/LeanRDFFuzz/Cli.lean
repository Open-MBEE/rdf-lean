import LeanRDFFuzz.Gen.Rdf
import LeanRDFFuzz.Gen.Sparql
import LeanRDFFuzz.Minimize
import LeanRDFFuzz.Corpus

/-!
# The `leanrdf-fuzz` command line

```
leanrdf-fuzz parsers [--oxilite PATH] [options]   generated and mutated documents and queries
leanrdf-fuzz certs [options]                      certificate mutation testing of leanrdf-check
leanrdf-fuzz replay                               the regression corpus, without oxilite
options: --seed S --cases N --format nt|nq|ttl|trig|rdf|rq --case K --exclude PRODUCTION
         --record FILE --replay-oxilite FILE --known FILE --corpus DIR --save --report FILE
         --root DIR --no-minimize --quiet
```

`parsers` without `--oxilite` (or `--replay-oxilite`) runs the self-consistency oracle only.
Each case is printed (`seed`, `case`, format, generator version) before it runs, so the last
line of a run that hangs names its case. The exit code is 0 when no unclassified failure was
found and 1 otherwise; 3 is a usage error.
-/

namespace LeanRDF.Fuzz.Cli

open Oxilite Oracle Gen

/-- The options of a run. -/
structure Opts where
  cmd : String := ""
  oxilite : Option String := none
  seed : UInt64 := 0x1EAF
  cases : Nat := 100
  formats : Option (List Fmt) := none
  case? : Option Nat := none
  exclude : List String := []
  record : Option System.FilePath := none
  replayOx : Option System.FilePath := none
  known : System.FilePath := "known-differences.tsv"
  corpus : System.FilePath := "corpus"
  save : Bool := false
  report : Option System.FilePath := none
  root : System.FilePath := ".."
  minimize : Bool := true
  quiet : Bool := false
  deriving Inhabited

/-- Read a number in decimal or, with `0x`, in hexadecimal. -/
def readNat? (s : String) : Option Nat :=
  if s.startsWith "0x" || s.startsWith "0X" then
    (s.drop 2).toString.toList.foldlM (fun acc c =>
      if c.isDigit then some (acc * 16 + (c.toNat - '0'.toNat))
      else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (acc * 16 + (c.toLower.toNat - 'a'.toNat + 10))
      else none) 0
  else s.toNat?

-- @tg: implements:: [[openspec:differential-testing#Fuzz command line]]
/-- Read the command line. -/
def parseOpts : List String → Opts → Except String Opts
  | [], o => .ok o
  | "--oxilite" :: v :: r, o => parseOpts r { o with oxilite := some v }
  | "--seed" :: v :: r, o => match readNat? v with
    | some n => parseOpts r { o with seed := n.toUInt64 }
    | none => .error s!"bad seed {v}"
  | "--cases" :: v :: r, o => match v.toNat? with
    | some n => parseOpts r { o with cases := n }
    | none => .error s!"bad count {v}"
  | "--case" :: v :: r, o => match v.toNat? with
    | some n => parseOpts r { o with case? := some n }
    | none => .error s!"bad case {v}"
  | "--format" :: v :: r, o => match Fmt.ofName? v with
    | some f => parseOpts r { o with formats := some ((o.formats.getD []) ++ [f]) }
    | none => .error s!"unknown format {v} (nt, nq, ttl, trig, rdf or rq)"
  | "--exclude" :: v :: r, o => parseOpts r { o with exclude := o.exclude ++ [v] }
  | "--record" :: v :: r, o => parseOpts r { o with record := some v }
  | "--replay-oxilite" :: v :: r, o => parseOpts r { o with replayOx := some v }
  | "--known" :: v :: r, o => parseOpts r { o with known := v }
  | "--corpus" :: v :: r, o => parseOpts r { o with corpus := v }
  | "--report" :: v :: r, o => parseOpts r { o with report := some v }
  | "--root" :: v :: r, o => parseOpts r { o with root := v }
  | "--save" :: r, o => parseOpts r { o with save := true }
  | "--no-minimize" :: r, o => parseOpts r { o with minimize := false }
  | "--quiet" :: r, o => parseOpts r { o with quiet := true }
  | a :: _, _ => .error s!"unknown option {a}"

/-- The usage text. -/
def usage : String :=
  "usage: leanrdf-fuzz (parsers [--oxilite PATH] | certs | replay) [--seed S] [--cases N]\n" ++
  "  [--format nt|nq|ttl|trig|rdf|rq] [--case K] [--exclude PRODUCTION] [--record FILE]\n" ++
  "  [--replay-oxilite FILE] [--known FILE] [--corpus DIR] [--save] [--report FILE] [--root DIR]\n" ++
  "  [--no-minimize] [--quiet]\n" ++
  "Exit codes: 0 no unclassified failure, 1 failures, 3 usage error."

/-- The generator state of case `k` of a format under a seed: the format's salt in the top
byte keeps the formats' cases apart. -/
def caseRng (seed : UInt64) (f : Fmt) (k : Nat) : Rng := Rng.forCase (seed ^^^ (f.salt <<< 56)) k.toUInt64

/-- One finding: a failed check or a disagreement, minimized. -/
structure Finding where
  format : String
  caseNo : Nat
  oracle : String
  what : String
  input : String
  lean : String
  ox : String := ""
  sha : String
  classified : Option Corpus.Known := none

/-- The state of a run: findings and counts per format and outcome. -/
structure Run where
  findings : Array Finding := #[]
  counts : Std.HashMap (String × String) Nat := {}
  skipped : Array String := #[]

/-- Count one outcome. -/
def Run.count (r : Run) (fmt what : String) : Run :=
  { r with counts := r.counts.insert (fmt, what) ((r.counts.getD (fmt, what) 0) + 1) }

/-- Give W3C seed files a base for their relative IRIs, as oxilite loads files without one. -/
def withBase (f : Fmt) (src : String) : String :=
  match f with
  | .ttl | .trig => "@base <http://w3c.test/> .\n" ++ src
  | .rdf =>
    if (src.splitOn "xml:base").length > 1 then src
    else src.replace "<rdf:RDF" "<rdf:RDF xml:base=\"http://w3c.test/\""
  | .rq => "BASE <http://w3c.test/>\n" ++ src
  | _ => src

/-- The input of a document case: generated (7 in 10), a mutated generated document (2 in 10)
or a mutated W3C file (1 in 10). The origin and the document. -/
def docInput (seeds : Array System.FilePath) (f : Fmt) (cfg : GenCfg) (r : Rng) : IO (String × String) := do
  let ((roll, idx), r) := Gen.runState (do return (← below 10, ← below 1000000)) cfg r
  if roll < 7 || (roll == 9 && seeds.isEmpty) then
    return ("generated", (Rdf.document f).run cfg r)
  if roll < 9 then
    return ("mutated", (do Mutate.text (← Rdf.document f)).run cfg r)
  let p := seeds[idx % seeds.size]!
  let src := withBase f (← IO.FS.readFile p)
  return (s!"mutated {p}", (Mutate.text src).run cfg r)

/-- The input of a query case: a dataset, and a generated query (7 in 10), a mutated one (2 in
10) or a mutated W3C query (1 in 10). -/
def queryInput (seeds : Array System.FilePath) (cfg : GenCfg) (r : Rng) : IO (String × Sparql.Data × String) := do
  let ((roll, idx, data), r) := Gen.runState (do return (← below 10, ← below 1000000, ← Sparql.dataset)) cfg r
  if roll < 7 || (roll == 9 && seeds.isEmpty) then
    return ("generated", data, (Sparql.query data).run cfg r)
  if roll < 9 then
    return ("mutated", data, (do Mutate.text (← Sparql.query data)).run cfg r)
  let p := seeds[idx % seeds.size]!
  return (s!"mutated {p}", data, (Mutate.text (withBase .rq (← IO.FS.readFile p))).run cfg r)

/-- At most 300 characters of an outcome, for messages and reports. -/
def short (s : String) : String := if s.length ≤ 300 then s else (s.take 300).toString ++ " …"

/-- The class of a known difference, if the case is classified. -/
def classify (known : List Corpus.Known) (f sha lean ox : String) : Option Corpus.Known :=
  known.find? (·.matches f sha lean ox)

/-- Record a finding, minimizing its input with `still` (which must hold on the input). -/
def addFinding (o : Opts) (r : Run) (known : List Corpus.Known) (f : String) (k : Nat)
    (oracle what input lean ox : String) (still : Option (String → IO Bool)) : IO Run := do
  let input ← match still, o.minimize with
    | some t, true => Minimize.minimize input t
    | _, _ => pure input
  let sha := Canon.sha256 input
  let fd : Finding := { format := f, caseNo := k, oracle, what, input, lean := short lean, ox := short ox,
                        sha, classified := classify known f sha lean ox }
  if o.save && fd.classified.isNone then
    let e : Corpus.Entry :=
      { sha256 := sha, format := f, seed := s!"0x{String.ofList (Nat.toDigits 16 o.seed.toNat)}",
        caseNumber := k, generator := genVersion, oracle, leanrdf := lean,
        oxilite := if ox.isEmpty then none else some ox, expected := lean, note := what }
    discard <| Corpus.write o.corpus e input
  unless o.quiet && fd.classified.isSome do
    let tag := match fd.classified with
      | some c => s!"CLASSIFIED {c.cls}"
      | none => "FAIL"
    IO.eprintln s!"{tag} {f} seed {o.seed} case {k} generator {genVersion} oracle {oracle}: {what}\n  sha256 {sha}\n  LeanRDF: {fd.lean}\n  oxilite: {fd.ox}\n  input:\n{input}"
  return { r with findings := r.findings.push fd }

/-- What kind of rejection an outcome is: its message without digits and quoted text, so that
minimization keeps the same error and does not wander to another one. -/
def msgKind (x : Outcome) : String :=
  match x with
  | .rejected m | .error m =>
    let m := (m.splitOn "\n").headD ""
    let parts := (m.splitOn "\"").toArray
    let kept := (List.range parts.size).filter (· % 2 == 0) |>.map (parts[·]!)
    String.ofList ((String.join kept).toList.filter (!·.isDigit))
  | .accepted _ => ""

/-- The outcome class and message of an outcome, for reports. -/
def show_ (x : Outcome) : String := s!"{x.cls}: {x.text}"


/-- Check one document with every oracle the run has: self-consistency, and oxilite when a
backend is given (`mb` minimizes a disagreement). -/
def checkDoc (o : Opts) (b : Option Backend) (mb : Option Backend) (known : List Corpus.Known)
    (f : Fmt) (k : Nat) (origin doc : String) (r : Run) (verbose : Bool) : IO Run := do
  let (lean, fails) ← selfConsistency f doc
  let mut r := r.count f.name lean.cls
  for x in fails do
    let still : String → IO Bool := fun d => do
      let (_, fs) ← selfConsistency f d
      return fs.any (·.oracle == x.oracle)
    r ← addFinding o r known f.name k x.oracle x.detail doc (show_ lean) "" (some still)
  let some b := b | do
    if verbose then IO.println s!"{origin}\n{doc}\nLeanRDF: {short (show_ lean)}"
    return r
  let ox ← loadDoc b f doc
  if verbose then IO.println s!"{origin}\n{doc}\nLeanRDF: {short (show_ lean)}\noxilite: {short (show_ ox)}"
  match compareDocs lean ox with
  | .agree => return r.count f.name "agree"
  | .skipped why => return { r.count f.name "not compared" with skipped := r.skipped.push s!"{f} case {k}: {why}" }
  | .disagree what =>
    let still : Option (String → IO Bool) := mb.map fun mb d => do
      let (l, _) ← selfConsistency f d
      let x ← loadDoc mb f d
      return match compareDocs l x with
        | .disagree w => w == what && l.cls == lean.cls && x.cls == ox.cls && msgKind x == msgKind ox &&
            msgKind l == msgKind lean
        | _ => false
    addFinding o (r.count f.name "disagree") known f.name k s!"oxilite-{what}"
      s!"{what} differs ({origin})" doc (show_ lean) (show_ ox) still

/-- Run one document case. -/
def docCase (o : Opts) (b : Option Backend) (mb : Option Backend) (known : List Corpus.Known)
    (seeds : Array System.FilePath) (f : Fmt) (k : Nat) (r : Run) (verbose : Bool) : IO Run := do
  let (origin, doc) ← docInput seeds f { exclude := o.exclude } (caseRng o.seed f k)
  checkDoc o b mb known f k origin doc r verbose

/-- Check one query over a dataset (N-Quads): LeanRDF's parse, and oxilite's when a backend is
given. -/
def checkQuery (o : Opts) (b : Option Backend) (mb : Option Backend) (known : List Corpus.Known)
    (k : Nat) (origin data q : String) (r : Run) (verbose : Bool) : IO Run := do
  let lean := leanQuery q
  let r := r.count "rq" lean.cls
  let some b := b | do
    if verbose then IO.println s!"{origin}\n{q}\nLeanRDF: {short (show_ lean)}"
    return r
  let (l, x, v) ← compareQuery b data q
  if verbose then IO.println s!"{origin}\ndata:\n{data}\nquery: {q}\nLeanRDF: {short (show_ l)}\noxilite: {short (show_ x)}"
  match v with
  | .agree => return r.count "rq" "agree"
  | .skipped why => return { r.count "rq" "not compared" with skipped := r.skipped.push s!"rq case {k}: {why}" }
  | .disagree what =>
    let still : Option (String → IO Bool) := mb.map fun mb q' => do
      let (_, _, v') ← compareQuery mb data q'
      return v' == .disagree what
    addFinding o (r.count "rq" "disagree") known "rq" k s!"oxilite-{what}"
      s!"{what} differ ({origin}); dataset:\n{data}" q (show_ l) (show_ x) still

/-- Run one query case. -/
def queryCase (o : Opts) (b : Option Backend) (mb : Option Backend) (known : List Corpus.Known)
    (seeds : Array System.FilePath) (k : Nat) (r : Run) (verbose : Bool) : IO Run := do
  let (origin, data, q) ← queryInput seeds { exclude := o.exclude } (caseRng o.seed .rq k)
  checkQuery o b mb known k origin data.nquads q r verbose

/-- The report of a run, as Markdown. -/
def report (o : Opts) (r : Run) (formats : List Fmt) (oxVersion : String) : String := Id.run do
  let mut md := s!"# leanrdf-fuzz report\n\nCommand `{o.cmd}`, seed `{o.seed}` (0x{String.ofList (Nat.toDigits 16 o.seed.toNat)}), generator version {genVersion}, {o.cases} cases per format, oxilite: {oxVersion}.\n"
  unless o.exclude.isEmpty do md := md ++ s!"Excluded productions: {", ".intercalate o.exclude}.\n"
  md := md ++ "\n## Counts\n\n| Format | Outcome | Cases |\n| --- | --- | --- |\n"
  let fs := formats.map (·.name) ++ (if o.cmd == "certs" then ["cert"] else [])
  let mut keys := r.counts.toList.toArray.qsort fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 < b.1.2)
  keys := keys.filter fun ((f, _), _) => fs.contains f
  for ((f, w), n) in keys do md := md ++ s!"| {f} | {w} | {n} |\n"
  let un := r.findings.filter (·.classified.isNone)
  let cl := r.findings.filter (·.classified.isSome)
  md := md ++ s!"\n## Unclassified failures ({un.size})\n"
  for x in un do
    md := md ++ s!"\n### {x.format} case {x.caseNo}: {x.oracle}\n\n{x.what}\n\n- sha256: `{x.sha}`\n- LeanRDF: {x.lean}\n- oxilite: {x.ox}\n\n```\n{x.input}\n```\n"
  md := md ++ s!"\n## Classified differences ({cl.size})\n\n| Format | Case | sha256 | Class | Note |\n| --- | --- | --- | --- | --- |\n"
  for x in cl do
    if let some c := x.classified then md := md ++ s!"| {x.format} | {x.caseNo} | `{x.sha}` | {c.cls} | {c.note} |\n"
  md := md ++ s!"\n## Not compared ({r.skipped.size})\n\n"
  for s in r.skipped.toList.take 200 do md := md ++ s!"- {s.replace "\n" " "}\n"
  return md

/-- `parsers`: every format, every case. -/
def parsers (o : Opts) : IO UInt32 := do
  let formats := o.formats.getD Fmt.all
  let known ← Corpus.readKnown o.known
  IO.FS.withTempDir fun tmp => do
    let recRef ← IO.mkRef ({} : Std.HashMap String Proc)
    let (b, mb, ver) ← match o.oxilite, o.replayOx with
      | some ox, _ =>
        let ver ← match ← (runProc ox #["--version"] "version") with
          | p => pure (if p.exit == 0 then p.out.trimAscii.toString else s!"{ox} (no version)")
        let mtmp := tmp / "min"
        IO.FS.createDirAll mtmp
        pure (some (Backend.live ox tmp (o.record.map fun _ => recRef)), some (Backend.live ox mtmp none), ver)
      | none, some file => pure (some (Backend.replay (← readTable file)), none, s!"replayed from {file}")
      | none, none => pure (none, none, "not run")
    let mut r : Run := {}
    for f in formats do
      let seeds ← Mutate.seedFiles o.root f
      let ks : List Nat := match o.case? with | some k => [k] | none => List.range o.cases
      let verbose := o.case?.isSome
      for k in ks do
        unless o.quiet do IO.println s!"seed {o.seed} {f} case {k} generator {genVersion}"
        (← IO.getStdout).flush
        r ← if f == .rq then queryCase o b mb known seeds k r verbose
          else docCase o b mb known seeds f k r verbose
    if o.record.isSome then
      if let some file := o.record then writeTable file (← recRef.get)
    finish o r formats ver

where
  finish (o : Opts) (r : Run) (formats : List Fmt) (ver : String) : IO UInt32 := do
    let un := r.findings.filter (·.classified.isNone)
    if let some p := o.report then IO.FS.writeFile p (report o r formats ver)
    let counts := formats.map fun f =>
      let n (w : String) := r.counts.getD (f.name, w) 0
      s!"{f}: {n "accepted"} accepted, {n "rejected"} rejected, {n "agree"} agree, {n "disagree"} disagree, {n "not compared"} not compared"
    IO.println s!"leanrdf-fuzz {o.cmd} seed {o.seed}: {"; ".intercalate counts}"
    IO.println s!"{un.size} unclassified failure(s), {r.findings.size - un.size} classified difference(s)"
    return if un.isEmpty then 0 else 1

/-- Run one certificate case: generated (k mod 4 = 0), a structural mutant (1) or a byte
mutant (2, 3). -/
def certCase (o : Opts) (tmp : System.FilePath) (recorded : Array Cert.Recorded) (k : Nat) (r : Run) : IO Run := do
  let cfg : GenCfg := { exclude := o.exclude }
  let rng := Rng.forCase (o.seed ^^^ ((7 : UInt64) <<< 56)) k.toUInt64
  let (cs, rng) := Gen.runState Cert.template cfg rng
  let (data, query) ← Cert.writeCase tmp cs
  let certFile := tmp / "cert.json"
  let finding (r : Run) (oracle what input lean : String) (expected : String) : IO Run := do
    let sha := Canon.sha256 input
    let fd : Finding := { format := "cert", caseNo := k, oracle, what, input, lean, sha }
    IO.eprintln s!"FAIL cert seed {o.seed} case {k} generator {genVersion} oracle {oracle}: {what}\n  sha256 {sha}\n  leanrdf-check: {lean}\n  input:\n{input}"
    if o.save then
      let e : Corpus.Entry :=
        { sha256 := sha, format := "cert", seed := s!"0x{String.ofList (Nat.toDigits 16 o.seed.toNat)}",
          caseNumber := k, generator := genVersion, oracle, leanrdf := lean, expected,
          regime := some "rdfs", data := (Cert.ntriples cs.data).toOption,
          query := (Cert.ntriples cs.query).toOption, note := what }
      discard <| Corpus.write o.corpus e input
    return { r with findings := r.findings.push fd }
  match k % 4 with
  | 0 =>
    let text := cs.cert.render
    IO.FS.writeFile certFile text
    let x ← Cert.check "rdfs" data query certFile
    let r := r.count "cert" s!"generated exit {x.exit}"
    if x.exit == 0 then return r
    finding r "generated" s!"{cs.template} certificate not accepted: {x.out}" text (toString x.exit) "0"
  | 1 =>
    let kind := (k / 4) % 6
    let name := Cert.mutantNames[kind]!
    let text ← IO.ofExcept ((Cert.mutant cs kind).run cfg rng)
    IO.FS.writeFile certFile text
    let x ← Cert.check "rdfs" data query certFile
    let r := r.count "cert" s!"{name} exit {x.exit}"
    let reasonOk := kind != 5 || Cert.field x.out "reason" == some "envelope: graph digest mismatch"
    if x.exit == 2 && reasonOk then return r
    finding r name s!"{name} mutant of a {cs.template} certificate: exit {x.exit}, expected 2: {x.out}" text (toString x.exit) "2"
  | _ =>
    if recorded.isEmpty then return r.count "cert" "no recorded certificate"
    let (idx, rng) := Gen.runState (below recorded.size) cfg rng
    let rc := recorded[idx]!
    let orig ← IO.FS.readBinFile rc.cert
    let bytes := (Mutate.bytes orig).run cfg rng
    let fails ← Cert.byteMutant tmp rc bytes
    let x ← Cert.check rc.regime rc.data rc.query (tmp / "mutant.json")
    let r := r.count "cert" s!"byte mutant exit {x.exit}"
    if fails.isEmpty then return r
    let text := (String.fromUTF8? bytes).getD s!"(not UTF-8: {bytes.size} bytes)"
    finding r "reader" s!"byte mutant of {rc.cert}: {"; ".intercalate fails}" text (toString x.exit) "3"

/-- `certs`: generated certificates and their mutants. -/
def certs (o : Opts) : IO UInt32 := do
  let recorded ← Cert.recorded o.root
  IO.FS.withTempDir fun tmp => do
    let mut r : Run := {}
    let ks : List Nat := match o.case? with | some k => [k] | none => List.range o.cases
    for k in ks do
      unless o.quiet do IO.println s!"seed {o.seed} cert case {k} generator {genVersion}"
      r ← certCase o tmp recorded k r
    let un := r.findings.size
    if let some p := o.report then IO.FS.writeFile p (report o r [] "not used")
    let counts := r.counts.toList.toArray.qsort (fun a b => a.1.2 < b.1.2) |>.toList.map fun ((_, w), n) => s!"{w}: {n}"
    IO.println s!"leanrdf-fuzz certs seed {o.seed}: {", ".intercalate counts}"
    IO.println s!"{un} unclassified failure(s)"
    return if un == 0 then 0 else 1

/-- The fixtures of the oxilite replay tests: documents in `DIR/docs/`, and queries in
`DIR/queries/` (`NAME.rq`, over the dataset `NAME.nq` when there is one), sorted by path. -/
def fixtures (dir : System.FilePath) : IO (Array (Fmt × System.FilePath) × Array (System.FilePath × Option System.FilePath)) := do
  let mut docs := #[]
  let mut qs := #[]
  if ← (dir / "docs").pathExists then
    for p in ← (dir / "docs").walkDir do
      if let some f := p.extension.bind Fmt.ofName? then docs := docs.push (f, p)
  if ← (dir / "queries").pathExists then
    for p in ← (dir / "queries").walkDir do
      if p.extension == some "rq" then
        let d := p.withExtension "nq"
        qs := qs.push (p, if ← d.pathExists then some d else none)
  return (docs.qsort (fun a b => a.2.toString < b.2.toString), qs.qsort (fun a b => a.1.toString < b.1.toString))

/-- `record`: run oxilite on every fixture and record its outcomes into `--record FILE`, for
the replay tests (`scripts/fuzz.sh --record`). -/
def record (o : Opts) (dir : System.FilePath) : IO UInt32 := do
  let some ox := o.oxilite | IO.eprintln "record needs --oxilite PATH"; return 3
  let some file := o.record | IO.eprintln "record needs --record FILE"; return 3
  let (docs, qs) ← fixtures dir
  IO.FS.withTempDir fun tmp => do
    let ref ← IO.mkRef ({} : Std.HashMap String Proc)
    let b := Backend.live ox tmp (some ref)
    for (f, p) in docs do
      let x ← loadDoc b f (← IO.FS.readFile p)
      IO.println s!"{p}: {show_ x}"
    for (p, d) in qs do
      let data ← match d with | some d => IO.FS.readFile d | none => pure ""
      let (_, x, v) ← compareQuery b data (← IO.FS.readFile p)
      IO.println s!"{p}: {show_ x} ({repr v})"
    writeTable file (← ref.get)
    return 0

/-- `replay`: the corpus. -/
def replayCmd (o : Opts) : IO UInt32 := do
  let (n, fails) ← Corpus.replay o.corpus
  for f in fails do IO.eprintln s!"FAIL {f}"
  IO.println s!"corpus replay: {n} case(s), {fails.length} failure(s)"
  return if fails.isEmpty then 0 else 1

/-- Run `act` with panics fatal: when `LEAN_ABORT_ON_PANIC` is not set, run this program again
with it set and the same arguments, and return its exit code. A panic in a parser is otherwise
printed and the run goes on with a default value, so it would not count as a failure. -/
def abortOnPanic (args : List String) (act : IO UInt32) : IO UInt32 := do
  if (← IO.getEnv "LEAN_ABORT_ON_PANIC").isSome then return ← act
  let child ← IO.Process.spawn { cmd := (← IO.appPath).toString, args := args.toArray,
                                 env := #[("LEAN_ABORT_ON_PANIC", some "1")] }
  let code ← child.wait
  if code != 0 && code != 1 && code != 3 then
    IO.eprintln s!"leanrdf-fuzz: the run ended with status {code} (a panic or a crash); the last case printed is the input"
    return 1
  return code

-- @tg: implements:: [[openspec:differential-testing#Fuzz command line]]
/-- Run the command line: the exit code. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | cmd :: rest =>
    match parseOpts rest { cmd } with
    | .error e => IO.eprintln s!"{e}\n{usage}"; return 3
    | .ok o =>
      match cmd with
      | "parsers" => parsers o
      | "certs" => certs o
      | "replay" => replayCmd o
      | "record" => record o "FuzzTests/data/fixtures"
      | _ => IO.eprintln usage; return 3
  | [] => IO.eprintln usage; return 3

end LeanRDF.Fuzz.Cli
