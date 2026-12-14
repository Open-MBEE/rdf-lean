import LeanRDFDecide
import DecideTests
import Lean.Data.Json

/-! `lake test` for `leanrdf-decide`: the scenarios that read files, run long or go through the
command line. The build-time scenarios are in `DecideTests/`. -/

open LeanRDF LeanRDF.Decide LeanRDF.Decide.Tests Lean

def ex' (s : String) : String := "http://example.org/" ++ s

def line (t : Triple) : String := s!"{t.s.toNTriples} {t.p.toNTriples} {t.o.toNTriples} ."

-- @tg: verifies:: [[openspec:entailment-decision#Lean saturation#The pet ontology saturates]] {level: integration}
/-- Every triple of the recorded Elpi closure of the pet ontology is in the Lean closure. -/
def petsClosure : IO (List String) := do
  let recorded := (← IO.FS.readFile "DecideTests/data/pets-rdfs-elpi-closure.txt").splitOn "\n"
    |>.filter fun l => !l.isEmpty && !l.startsWith "#"
  let ours := (saturate RDFS.rdfsRules pets).concl.toList.map line
  let missing := recorded.filter (!ours.contains ·)
  return if missing.isEmpty && recorded.length == 218 then []
    else [s!"pets closure: {missing.length} of {recorded.length} recorded triples missing: {missing.take 3}"]

-- @tg: verifies:: [[openspec:entailment-decision#Lean saturation#A cycle terminates]] {level: integration}
/-- A 50-class `rdfs:subClassOf` cycle: the closure has all 2500 pairs. -/
def cycle : IO (List String) := do
  let c (i : Nat) : LeanRDF.Term := .iri ⟨ex' s!"C{i}"⟩
  let sub : LeanRDF.Term := .iri Vocab.rdfs.subClassOf
  let g := Graph.ofList ((List.range 50).map fun i => ⟨c i, sub, c ((i + 1) % 50)⟩)
  let T := saturate RDFS.rdfsRules g
  let pairs := T.concl.toList.filter fun t =>
    t.p == sub && (List.range 50).any (c · == t.s) && (List.range 50).any (c · == t.o)
  return if pairs.length == 2500 then [] else [s!"cycle: {pairs.length} subClassOf pairs, not 2500"]

def jsonField (out : String) (k : String) : Option Json :=
  (Json.parse out).toOption.bind (·.getObjVal? k |>.toOption)

def petsNt : String := "../examples/countermodels/pets.nt"
def tomDogNt : String := "../examples/countermodels/query-tom-dog.nt"

-- @tg: verifies:: [[openspec:entailment-decision#Decision command line#JSON for a refutation]] {level: integration}
def refutationJson : IO (List String) := do
  let (code, out) ← Cli.run ["--data", petsNt, "--query", tomDogNt, "--json"]
  let ok := code == 5 && jsonField out "verdict" == some (.str "refuted") &&
    jsonField out "exit" == some (toJson 5) &&
    jsonField out "theorem" == some (.str "checkCountermodel_sound_rdfs") &&
    jsonField out "fragment" == some (.bool true)
  return if ok then [] else [s!"refutation JSON: exit {code}: {out}"]

-- @tg: verifies:: [[openspec:entailment-decision#Decision command line#Evidence is checked independently]] {level: e2e}
def evidenceChecked : IO (List String) := do
  let dir ← IO.FS.createTempDir
  let m := dir / "m.json"
  let (code, out) ← Cli.run ["--data", petsNt, "--query", tomDogNt, "--evidence", m.toString]
  let (ccode, cout) ← Check.Cli.run ["--data", petsNt, "--query", tomDogNt, "--countermodel", m.toString]
  IO.FS.removeDirAll dir
  return if code == 5 && ccode == 5 then []
    else [s!"evidence: decide exit {code} ({out}), check exit {ccode} ({cout})"]

-- @tg: verifies:: [[openspec:entailment-decision#Decision command line#A limit is not a verdict]] {level: integration}
def limit : IO (List String) := do
  let (code, out) ← Cli.run ["--data", petsNt, "--query", tomDogNt, "--json", "--max-assignments", "0"]
  let ok := code == 1 && jsonField out "reasonKind" == some (.str "resource limit") &&
    (jsonField out "fragment").isSome
  return if ok then [] else [s!"limit: exit {code}: {out}"]

/-- The W3C RDF 1.2 semantics suite, against the recorded counts. -/
def conformance : IO (List String) := do
  let (c, fails) ← Rdf12Semantics.runSuite
  IO.println s!"W3C RDF 1.2 semantics: {c.inFragment} tests in the fragment, {c.decided} decided, {c.unknown} unknown, {c.skipped} not run"
  return fails ++ (if c == Rdf12Semantics.recorded then [] else
    [s!"conformance counts {repr c}, recorded {repr Rdf12Semantics.recorded}"])

-- @tg: verifies:: [[openspec:entailment-decision#Decision completeness#Generated inputs in the fragment are decided]] {level: integration}
/-- 1000 generated pairs in the fragment of each regime: none is UNKNOWN. -/
def generated : IO (List String) := do
  let mut fails : List String := []
  for r in [Model.CRegime.simple, .rdf, .rdfs] do
    let (ps, draws) := Generate.pairs r 1000 (0x5eed + r.name.length.toUInt64)
    let mut counts : List (String × Nat) := []
    let mut bad : List String := []
    for (g, q) in ps do
      let k := match decideEntailment r g q with
        | .proven _ => "proven" | .refuted _ => "refuted" | .inconsistent _ => "inconsistent"
        | .unknown why _ => "unknown: " ++ why
      if k.startsWith "unknown" then
        bad := bad ++ [s!"{k}\n  data: {(g.toList.map line)}\n  query: {(q.toList.map line)}"]
      let k := if k.startsWith "unknown" then "unknown" else k
      counts := match counts.find? (·.1 == k) with
        | some _ => counts.map fun (a, n) => if a == k then (a, n + 1) else (a, n)
        | none => counts ++ [(k, 1)]
    IO.println s!"generated {r.name}: {ps.length} pairs in the fragment of {draws} drawn: {counts}"
    if ps.length < 1000 then fails := fails ++ [s!"generated {r.name}: only {ps.length} pairs"]
    fails := fails ++ (bad.take 3).map (s!"generated {r.name}: " ++ ·)
    if bad.length > 3 then fails := fails ++ [s!"generated {r.name}: {bad.length} unknown in all"]
  return fails

def dr (f : String) : String := s!"../examples/domain-rules/{f}"

-- @tg: verifies:: [[openspec:domain-rules#Deciding under domain rules#Decide under domain rules]] {level: e2e}
-- @tg: verifies:: [[openspec:domain-rules#Countermodels under domain rules#A guard the model check cannot see gives unknown]] {level: e2e}
/-- Under the NDA rules Alice's read is PROVEN and Dave's REFUTED, with the `_under` theorems; the
evidence passes `leanrdf-check --axioms`. A rule whose guard decides it gives UNKNOWN, not a
wrong REFUTED. -/
def axiomsDecide : IO (List String) := do
  let (c1, o1) ← Cli.run ["--data", dr "data.nt", "--query", dr "alice-reads.nt", "--axioms",
    dr "rules.n3", "--json"]
  let (c2, o2) ← Cli.run ["--data", dr "data.nt", "--query", dr "dave-reads.nt", "--axioms",
    dr "rules.n3", "--json"]
  let (c3, o3) ← Cli.run ["--data", "DecideTests/data/old-data.nt", "--query",
    "DecideTests/data/old-query.nt", "--axioms", "DecideTests/data/old-guard.n3", "--json"]
  let (c4, _) ← Cli.run ["--data", dr "data.nt", "--query", dr "alice-reads.nt"]
  IO.FS.createDirAll ".lake"
  let ev : System.FilePath := ".lake/axioms-alice.json"
  let (c5, _) ← Cli.run ["--data", dr "data.nt", "--query", dr "alice-reads.nt", "--axioms",
    dr "rules.n3", "--evidence", ev.toString]
  let (c6, _) ← LeanRDF.Check.Cli.run ["--data", dr "data.nt", "--query", dr "alice-reads.nt",
    "--cert", ev.toString, "--axioms", dr "rules.n3"]
  let ok := c1 == 0 && jsonField o1 "theorem" == some (.str "checkQuery_sound_under") &&
    c2 == 5 && jsonField o2 "theorem" == some (.str "checkCountermodelUnder_sound_rdfs") &&
    c3 == 1 && jsonField o3 "verdict" == some (.str "unknown") && c4 == 5 && c5 == 0 && c6 == 0
  return if ok then [] else [s!"decide under axioms: {o1}\n{o2}\n{o3}\n{c4} {c5} {c6}"]

def main : IO UInt32 := do
  let mut fails : List String := []
  for t in [petsClosure, cycle, refutationJson, evidenceChecked, limit, conformance, generated,
      axiomsDecide] do
    fails := fails ++ (← t)
  for f in fails do IO.eprintln f
  if fails.isEmpty then
    IO.println "leanrdf-decide tests: all passed"
    return 0
  return 1
