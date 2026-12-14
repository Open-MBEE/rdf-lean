import LeanRDFFuzz
import FuzzTests

/-! `lake test` for `leanrdf-fuzz`: the push budget of the `fuzz` CI job (corpus replay, 1,000
self-consistency cases per document format and 2,000 certificate cases, seed `0x1EAF`), and the
scenarios of `differential-testing`. The oxilite scenarios replay outcomes recorded with
`scripts/fuzz.sh OXILITE --record` (`FuzzTests/data/oxilite.json`), so no oxilite is needed. -/

open LeanRDF LeanRDF.Fuzz

def table : System.FilePath := "FuzzTests/data/oxilite.json"
def fixtures : System.FilePath := "FuzzTests/data/fixtures"

/-- Run `act` with standard output captured. -/
def capture {α : Type} (act : IO α) : IO (α × String) := do
  let buf ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let old ← IO.setStdout (IO.FS.Stream.ofBuffer buf)
  try
    let a ← act
    return (a, String.fromUTF8! (← buf.get).data)
  finally
    discard <| IO.setStdout old

def has (s t : String) : Bool := (s.splitOn t).length > 1

def check (name : String) (ok : Bool) (detail : String := "") : List String :=
  if ok then [] else [s!"{name}: {detail}"]

/-- The push budget's options: quiet, no oxilite, seed `0x1EAF`. -/
def pushOpts (cmd : String) (cases : Nat) : Cli.Opts :=
  { cmd, seed := 0x1EAF, cases, formats := some Fmt.docs, quiet := true }

-- @tg: implements:: [[openspec:differential-testing#Fuzzing CI budget]]
-- @tg: verifies:: [[openspec:differential-testing#Parser self-consistency#Turtle round-trips through N-Quads]] {level: integration}
-- @tg: verifies:: [[openspec:differential-testing#Certificate mutation#Generated certificates are accepted]] {level: integration}
-- @tg: verifies:: [[openspec:differential-testing#Minimized regression corpus#A fixed bug stays fixed]] {level: integration}
/-- The push budget: corpus replay, 1,000 self-consistency cases per document format (Turtle
among them) and 2,000 certificate cases (500 generated, 500 structural mutants, 1,000 byte
mutants). The corpus holds the fixed LeanRDF bugs, with their fixed outcomes. -/
def pushBudget : IO (List String) := do
  let (n, replayFails) ← Corpus.replay "corpus"
  let es ← Corpus.entries "corpus"
  let fixed := es.filter fun (e, _) => e.leanrdf != e.expected
  let p ← Cli.parsers (pushOpts "parsers" 1000)
  let c ← Cli.certs (pushOpts "certs" 2000)
  return replayFails ++ check "corpus" (n ≥ 3 && fixed.size ≥ 3) s!"{n} cases, {fixed.size} fixed bugs" ++
    check "parsers" (p == 0) s!"exit {p}" ++ check "certs" (c == 0) s!"exit {c}"

-- @tg: verifies:: [[openspec:differential-testing#Fuzzing CI budget#The push job is deterministic]] {level: integration}
/-- Two runs with the same seed generate the same cases and give the same report. -/
def deterministic : IO (List String) := do
  IO.FS.withTempDir fun tmp => do
    let o := { pushOpts "parsers" 200 with formats := some Fmt.all, report := some (tmp / "a.md") }
    discard <| capture (Cli.parsers o)
    discard <| capture (Cli.parsers { o with report := some (tmp / "b.md") })
    let a ← IO.FS.readFile (tmp / "a.md")
    let b ← IO.FS.readFile (tmp / "b.md")
    let k0 ← (Cli.docInput #[] .ttl {} (Cli.caseRng 0x1EAF .ttl 5))
    let k1 ← (Cli.docInput #[] .ttl {} (Cli.caseRng 0x1EAF .ttl 5))
    return check "deterministic" (a == b && has a "| ttl | accepted |" && k0 == k1) a

-- @tg: verifies:: [[openspec:differential-testing#Seeded generation#A case reruns by itself]] {level: integration}
/-- Case 4,000 of seed `0x1EAF` for Turtle is the same in a run and by itself with `--case`. -/
def rerun : IO (List String) := do
  let seeds ← Mutate.seedFiles ".." .ttl
  let mut inRun := ""
  for k in [3998, 3999, 4000] do
    let (_, d) ← Cli.docInput seeds .ttl {} (Cli.caseRng 0x1EAF .ttl k)
    if k == 4000 then inRun := d
  let ((code, _), out) ← capture do
    let c ← Cli.main ["parsers", "--seed", "0x1EAF", "--format", "ttl", "--case", "4000"]
    return (c, ())
  return check "rerun" ((code == 0 || code == 1) && has out inRun && has out "case 4000") out

/-- The fixture documents and queries, by name. -/
def fixture (name : String) : IO String := IO.FS.readFile (fixtures / name)

-- @tg: verifies:: [[openspec:differential-testing#Document differential against oxilite#Equal datasets up to blank-node labels]] {level: integration}
def equalDatasets : IO (List String) := do
  let b := Oxilite.Backend.replay (← Oxilite.readTable table)
  let doc ← fixture "docs/bnode-cycle.nt"
  let (lean, fails) ← Oracle.selfConsistency .nt doc
  let ox ← Oxilite.loadDoc b .nt doc
  return check "equal datasets" (fails.isEmpty && Oracle.compareDocs lean ox == .agree) s!"{repr lean} {repr ox}"

/-- Check one fixture document with the recorded oxilite outcomes and a table of classified
differences; the run and its report. -/
def runFixture (f : Fmt) (name : String) (known : List Corpus.Known) : IO (Cli.Run × String) := do
  let b := Oxilite.Backend.replay (← Oxilite.readTable table)
  let doc ← fixture s!"docs/{name}"
  let o : Cli.Opts := { cmd := "parsers", seed := 202650, quiet := true }
  let r ← Cli.checkDoc o (some b) none known f 0 s!"fixture {name}" doc {} false
  return (r, Cli.report o r [f] "replayed")

-- @tg: verifies:: [[openspec:differential-testing#Document differential against oxilite#A one-sided rejection fails the run]] {level: integration}
def oneSided : IO (List String) := do
  let (r, md) ← runFixture .rdf "one-sided.rdf" []
  let doc ← fixture "docs/one-sided.rdf"
  let un := r.findings.filter (·.classified.isNone)
  let ok := un.size == 1 && (un[0]?.any fun x => has x.lean "rejected" && has x.ox "accepted") &&
    has md "Unclassified failures (1)" && has md "seed `202650`" && has md doc && has md "LeanRDF: rejected"
  return check "one-sided rejection" ok md

-- @tg: verifies:: [[openspec:differential-testing#Document differential against oxilite#A classified difference passes]] {level: integration}
def classified : IO (List String) := do
  let known ← Corpus.readKnown "known-differences.tsv"
  let (r, md) ← runFixture .rdf "xml-literal.rdf" known
  let ok := r.findings.size == 1 && r.findings.all (·.classified.any (·.cls == "oxilite-difference")) &&
    has md "Unclassified failures (0)" && has md "Classified differences (1)" && has md "oxilite-difference"
  return check "classified difference" ok md

/-- A fixture query over its dataset, with the recorded oxilite outcomes. -/
def runQuery (name : String) : IO Oracle.Verdict := do
  let b := Oxilite.Backend.replay (← Oxilite.readTable table)
  let q ← fixture s!"queries/{name}.rq"
  let dataPath := fixtures / "queries" / s!"{name}.nq"
  let data ← if ← dataPath.pathExists then IO.FS.readFile dataPath else pure ""
  let (_, _, v) ← Oracle.compareQuery b data q
  return v

-- @tg: verifies:: [[openspec:differential-testing#SPARQL differential against oxilite#A property path query agrees]] {level: integration}
def pathAgrees : IO (List String) := do
  let v ← runQuery "path"
  return check "property path" (v == .agree) (repr v |>.pretty)

-- @tg: verifies:: [[openspec:differential-testing#SPARQL differential against oxilite#A FROM query agrees]] {level: integration}
def fromAgrees : IO (List String) := do
  let v ← runQuery "from"
  return check "FROM" (v == .agree) (repr v |>.pretty)

-- @tg: verifies:: [[openspec:differential-testing#SPARQL differential against oxilite#Non-parse errors are not compared]] {level: integration}
def serviceSkipped : IO (List String) := do
  let v ← runQuery "service"
  let ok := match v with | .skipped why => has why "oxilite-error" | _ => false
  return check "SERVICE" ok (repr v |>.pretty)

/-- A generated certificate case and one of its structural mutants, run through
`leanrdf-check`. -/
def mutantRun (kind : Nat) : IO Cert.Run := do
  IO.FS.withTempDir fun tmp => do
    let (cs, rng) := Gen.runState Cert.template {} (Rng.forCase 0x1EAF 1)
    let (data, query) ← Cert.writeCase tmp cs
    let text ← IO.ofExcept ((Cert.mutant cs kind).run {} rng)
    IO.FS.writeFile (tmp / "cert.json") text
    Cert.check "rdfs" data query (tmp / "cert.json")

-- @tg: verifies:: [[openspec:differential-testing#Certificate mutation#A forward premise is rejected]] {level: integration}
def forwardPremise : IO (List String) := do
  let r ← mutantRun 1
  return check "forward premise" (r.exit == 2) r.out

-- @tg: verifies:: [[openspec:differential-testing#Certificate mutation#A changed digest is rejected]] {level: integration}
def changedDigest : IO (List String) := do
  let r ← mutantRun 5
  return check "changed digest" (r.exit == 2 && Cert.field r.out "reason" == some "envelope: graph digest mismatch") r.out

-- @tg: verifies:: [[openspec:differential-testing#Certificate mutation#A goal that is not a node is rejected]] {level: integration}
def danglingGoal : IO (List String) := do
  let r ← mutantRun 3
  let reason := (Cert.field r.out "reason").getD ""
  return check "goal not a node" (r.exit == 2 && has reason "is not a node") r.out

-- @tg: verifies:: [[openspec:differential-testing#Reader strictness#Truncated JSON is an input error]] {level: integration}
def truncated : IO (List String) := do
  let rcs ← Cert.recorded ".."
  let some rc := rcs.find? (·.cert.fileName == some "pets-mammal-owner.json") | return ["no recorded certificate"]
  let src ← IO.FS.readFile rc.cert
  let cut := (src.splitOn "\"<http://exa").headD src ++ "\"<http://exa"
  IO.FS.withTempDir fun tmp => do
    IO.FS.writeFile (tmp / "cut.json") cut
    let r ← Cert.check rc.regime rc.data rc.query (tmp / "cut.json")
    let fails ← Cert.byteMutant tmp rc cut.toUTF8
    return check "truncated" (r.exit == 3 && fails.isEmpty) r.out

-- @tg: verifies:: [[openspec:differential-testing#Reader strictness#Non-JSON accepted by the reader fails the run]] {level: unit}
def nonJson : IO (List String) := do
  -- the strict oracle itself, on bytes `leanrdf-check` would have to reject
  let fails := Cert.judge 0 10 100 (false, "duplicate key") none
  IO.FS.withTempDir fun tmp => do
    let mut bad := []
    for (name, text, expect) in [("dup", "{\"a\": 1, \"a\": 1}", false), ("nan", "{\"a\": NaN}", false),
        ("inf", "[Infinity]", false), ("ok", "{\"a\": [1, 2.5e3, \"\\u00e9\"]}", true)] do
      IO.FS.writeFile (tmp / name) text
      let (ok, _) ← Cert.strictJson (tmp / name)
      if ok != expect then bad := bad ++ [name]
    return check "non-JSON" (bad.isEmpty && fails.any (has · "json.loads rejects")) s!"{bad} {fails}"

-- @tg: verifies:: [[openspec:differential-testing#Fuzz command line#RDF/XML is a format]] {level: integration}
def rdfXmlFormat : IO (List String) := do
  let (code, out) ← capture (Cli.main ["parsers", "--format", "rdf", "--cases", "50", "--quiet"])
  let docs ← (List.range 50).mapM fun k => do
    let (_, d) ← Cli.docInput #[] .rdf {} (Cli.caseRng 0x1EAF .rdf k)
    return d
  let line := (out.splitOn "\n").find? (has · "rdf: ") |>.getD ""
  let nums := (line.splitOn "rdf: ").getLast!.splitOn " accepted, " |>.map (·.takeWhile Char.isDigit |>.toString)
  let total := (nums.take 2).foldl (fun acc s => acc + s.toNat!) 0
  return check "RDF/XML format" (code == 0 && total == 50 && docs.any (has · "rdf:version=\"1.2")) out

-- @tg: verifies:: [[openspec:differential-testing#Fuzz command line#One case from a report]] {level: integration}
def oneCase : IO (List String) := do
  let (code, out) ← capture (Cli.main ["parsers", "--replay-oxilite", table.toString, "--seed", "202650",
    "--format", "trig", "--case", "17", "--no-minimize"])
  let cases := (out.splitOn "\n").filter (has · " case ")
  return check "one case" ((code == 0 || code == 1) && cases.length == 1 && has out "case 17" &&
    has out "LeanRDF: " && has out "oxilite: " && !has out "no recorded oxilite outcome") out

def main : IO UInt32 := Cli.abortOnPanic [] do
  let fails := (← pushBudget) ++ (← deterministic) ++ (← rerun) ++ (← equalDatasets) ++ (← oneSided) ++
    (← classified) ++ (← pathAgrees) ++ (← fromAgrees) ++ (← serviceSkipped) ++ (← forwardPremise) ++
    (← changedDigest) ++ (← danglingGoal) ++ (← truncated) ++ (← nonJson) ++ (← rdfXmlFormat) ++ (← oneCase)
  for f in fails do IO.eprintln s!"FAIL {f}"
  IO.println (if fails.isEmpty then "leanrdf-fuzz tests: ok" else s!"leanrdf-fuzz tests: {fails.length} failure(s)")
  return if fails.isEmpty then 0 else 1
