import LeanRDFCheck
import LeanRDFFuzz.Rng
import LeanRDFFuzz.Mutate

/-!
# Certificate mutation testing for `leanrdf-check`

`leanrdf-check` is run in process (`LeanRDF.Check.Cli.run`) on three kinds of input:

- **generated certificates** for template graphs (subclass, subproperty, domain and range
  chains, and a reifier typed along a chain), each built by the generator with its proof DAG;
  every one must be accepted (exit 0);
- **structural mutants** of generated certificates, built so that the checker must reject them
  whatever the certificate (exit 2): a fact not in the graph, a forward premise, an unknown rule,
  a goal that is not a node, a conclusion with a fresh IRI, a changed envelope digest. The
  expected verdict is known without running a checker, so the test checks `leanrdf-check` and
  not a copy of it;
- **byte mutants** of the recorded query certificates of `check/CheckTests/data/corpus.tsv`:
  the exit must be 0, 2 or 3, within 5 seconds, with at most 64 KiB of output; an accepted mutant
  must be RFC 8259 JSON by Python's `json.loads` (rejecting `NaN`, `Infinity` and duplicate
  keys), and `checkRegime` on `Certificate.parse` of the bytes must accept it in process.
-/

namespace LeanRDF.Fuzz.Cert

open LeanRDF LeanRDF.Cert LeanRDF.Check Gen Lean

/-- An IRI of the generated graphs. -/
def e (s : String) : Term := .iri ⟨"http://e/" ++ s⟩

/-- A fresh IRI: no graph, query or rule holds it. -/
def fresh (s : String) : Term := .iri ⟨"urn:leanrdf-fuzz:" ++ s⟩

def type_ : Term := .iri Vocab.rdf.type
def sc : Term := .iri Vocab.rdfs.subClassOf
def sp : Term := .iri Vocab.rdfs.subPropertyOf
def dom : Term := .iri Vocab.rdfs.domain
def rng : Term := .iri Vocab.rdfs.range
def reifies : Term := .iri Vocab.rdf.reifies

/-- A generated case: the data, the query, and the certificate the generator built. -/
structure Case where
  data : List Triple
  query : List Triple
  cert : Certificate
  template : String
  deriving Inhabited

/-- A proof DAG under construction. -/
structure Dag where
  nodes : Array Node := #[]
  facts : Array Triple := #[]

/-- Add a fact of the graph; its id. -/
def Dag.fact (d : Dag) (t : Triple) : Dag × Nat :=
  ({ nodes := d.nodes.push ⟨d.nodes.size, t, "fact", []⟩, facts := d.facts.push t }, d.nodes.size)

/-- Add a rule node; its id. -/
def Dag.rule (d : Dag) (name : String) (ps : List Nat) (t : Triple) : Dag × Nat :=
  ({ d with nodes := d.nodes.push ⟨d.nodes.size, t, name, ps⟩ }, d.nodes.size)

/-- Type `x` along the class chain `cls`, from a node that proves `x rdf:type cls[0]`. -/
def classChain (d : Dag) (x : Term) (cls : List Term) (start : Nat) : Dag × Nat := Id.run do
  let mut d := d
  let mut prev := start
  for (a, b) in cls.zip cls.tail do
    let (d1, f) := d.fact ⟨a, sc, b⟩
    let (d2, n) := d1.rule "rdfs9" [f, prev] ⟨x, type_, b⟩
    d := d2; prev := n
  return (d, prev)

-- @tg: implements:: [[openspec:differential-testing#Certificate mutation]]
/-- A template graph, its query and its certificate. -/
def template : Gen Case := do
  let tag ← pick ["", "A", "B", "Z"]
  let n ← range 1 5
  let cls := (List.range (n + 1)).map fun i => e s!"C{tag}{i}"
  let x := e s!"x{tag}"
  let y := e s!"y{tag}"
  let noise ← many (← range 0 3) (do return (⟨e (← pick ["s", "t"]), e "noise", e (← pick ["u", "v"])⟩ : Triple))
  let (name, d, goalT, goalId) ← (oneOf ("chain", 3, do
      let (d, f) := ({} : Dag).fact ⟨x, type_, cls[0]!⟩
      let (d, g) := classChain d x cls f
      return ("subclass", d, (⟨x, type_, cls.getLast!⟩ : Triple), g))
    [("chain", 2, do
        let ps := (List.range (n + 1)).map fun i => e s!"P{tag}{i}"
        let (d, f) := ({} : Dag).fact ⟨x, ps[0]!, y⟩
        let mut d := d
        let mut prev := f
        for (a, b) in ps.zip ps.tail do
          let (d1, s) := d.fact ⟨a, sp, b⟩
          let (d2, m) := d1.rule "rdfs7" [s, prev] ⟨x, b, y⟩
          d := d2; prev := m
        return ("subproperty", d, (⟨x, ps.getLast!, y⟩ : Triple), prev)),
     ("chain", 2, do
        let p := e s!"p{tag}"
        let (d, f) := ({} : Dag).fact ⟨p, dom, cls[0]!⟩
        let (d, t) := d.fact ⟨x, p, y⟩
        let (d, m) := d.rule "rdfs2" [f, t] ⟨x, type_, cls[0]!⟩
        let (d, g) := classChain d x cls m
        return ("domain", d, (⟨x, type_, cls.getLast!⟩ : Triple), g)),
     ("chain", 2, do
        let p := e s!"p{tag}"
        let (d, f) := ({} : Dag).fact ⟨p, rng, cls[0]!⟩
        let (d, t) := d.fact ⟨x, p, y⟩
        let (d, m) := d.rule "rdfs3" [f, t] ⟨y, type_, cls[0]!⟩
        let (d, g) := classChain d y cls m
        return ("range", d, (⟨y, type_, cls.getLast!⟩ : Triple), g)),
     ("triple-term", 2, do
        let r := e s!"r{tag}"
        let tt : Term := .triple x (e "says") (.lit (.lang' "oui" "fr"))
        let (d, f0) := ({} : Dag).fact ⟨r, reifies, tt⟩
        let (d, f) := d.fact ⟨r, type_, cls[0]!⟩
        let (d, g) := classChain d r cls f
        let _ := f0
        return ("reifier", d, (⟨r, type_, cls.getLast!⟩ : Triple), g))] : Gen (String × Dag × Triple × Nat))
  -- the query: the goal, sometimes with its subject as a blank node
  let useBnode ← chance 1 2
  let v : BlankNode := ⟨"v"⟩
  let qt : Triple := if useBnode then ⟨.bnode v, goalT.p, goalT.o⟩ else goalT
  let mapping := if useBnode then [(v, goalT.s)] else []
  let extraGoal := if name == "reifier" then [0] else []
  let query := if name == "reifier" then [qt, d.facts[0]!] else [qt]
  return { data := d.facts.toList ++ noise, query, template := name,
           cert := { nodes := d.nodes.toList, goals := goalId :: extraGoal, mapping } }

/-- The structural mutants, by name. -/
def mutantNames : List String :=
  ["fact-not-in-graph", "forward-premise", "unknown-rule", "goal-not-a-node", "fresh-conclusion",
   "envelope-digest"]

/-- The ids of a certificate's rule nodes and fact nodes. -/
def ruleIds (c : Certificate) : List Nat := (c.nodes.filter (·.rule != "fact")).map (·.id)
def factIds (c : Certificate) : List Nat := (c.nodes.filter (·.rule == "fact")).map (·.id)

/-- Change node `i`. -/
def setNode (c : Certificate) (i : Nat) (f : Node → Node) : Certificate :=
  { c with nodes := c.nodes.map fun n => if n.id == i then f n else n }

/-- Change one hexadecimal digit of a digest `sha256:…`, at a position `k`. -/
def bumpDigest (d : String) (k : Nat) : String :=
  let cs := d.toList.toArray
  let i := 7 + k % (cs.size - 7)
  let c := cs[i]!
  String.ofList (cs.set! i (if c == '0' then '1' else '0')).toList

/-- A structural mutant of a case, of kind `kind` (an index into `mutantNames`); the
certificate as JSON text. Mutant 5 is a version-2 certificate whose envelope's `graph` digest
has one hex digit changed. -/
def mutant (cs : Case) (kind : Nat) : Gen (Except String String) := do
  let c := cs.cert
  let pickId (ids : List Nat) : Gen Nat := pick ids
  match kind % 6 with
  | 0 =>
    let i ← pickId (factIds c)
    return .ok (setNode c i fun n => { n with conclusion := ⟨fresh "s", n.conclusion.p, n.conclusion.o⟩ }).render
  | 1 =>
    let i ← pickId (ruleIds c)
    return .ok (setNode c i fun n => { n with premises := i :: n.premises.drop 1 }).render
  | 2 =>
    let i ← pickId (ruleIds c)
    return .ok (setNode c i fun n => { n with rule := "leanrdf-fuzz-unknown" }).render
  | 3 => return .ok { c with goals := c.goals ++ [c.nodes.length] }.render
  | 4 =>
    let i ← pickId (ruleIds c)
    return .ok (setNode c i fun n => { n with conclusion := ⟨fresh "x", n.conclusion.p, n.conclusion.o⟩ }).render
  | _ =>
    let g := Graph.ofList cs.data
    let q := Graph.ofList cs.query
    let k ← below 64
    match Envelope.build g q "rdfs" Regime.rdfs.rules "rdfs" Regime.rdfs.theoremName Cli.checkerName with
    | .error err => return .error err
    | .ok env => return .ok { c with version := 2, envelope := some { env with graph := bumpDigest env.graph k } }.render

/-- The N-Triples text of triples. -/
def ntriples (ts : List Triple) : Except String String :=
  ts.foldlM (fun acc t => return acc ++ (← t.toNTriples)) ""

/-- What one `leanrdf-check` run gave. -/
structure Run where
  exit : UInt32
  out : String
  ms : Nat

/-- Run `leanrdf-check --rules R --data D --query Q --cert C --json` in process, timed. -/
def check (regime : String) (data query cert : System.FilePath) : IO Run := do
  let t0 ← IO.monoMsNow
  let (exit, out) ← Cli.run ["--rules", regime, "--data", data.toString, "--query", query.toString,
    "--cert", cert.toString, "--json"]
  let t1 ← IO.monoMsNow
  return ⟨exit, out, t1 - t0⟩

/-- Write a case's data and query into `dir`. -/
def writeCase (dir : System.FilePath) (cs : Case) : IO (System.FilePath × System.FilePath) := do
  let data := dir / "data.nt"
  let query := dir / "query.nt"
  IO.FS.writeFile data (← IO.ofExcept (ntriples cs.data))
  IO.FS.writeFile query (← IO.ofExcept (ntriples cs.query))
  return (data, query)

/-- A JSON field of a verdict. -/
def field (out k : String) : Option String :=
  (Json.parse out).toOption.bind fun j => (j.getObjValAs? String k).toOption

/-- The Python program of the strict JSON oracle: RFC 8259 by `json.loads` on UTF-8, with `NaN`,
`Infinity` and duplicate keys rejected. -/
def strictJsonProgram : String :=
  "import json,sys\n" ++
  "def const(x): raise ValueError('non-finite number ' + x)\n" ++
  "def pairs(ps):\n" ++
  "    ks = [k for k, _ in ps]\n" ++
  "    if len(ks) != len(set(ks)): raise ValueError('duplicate key')\n" ++
  "    return dict(ps)\n" ++
  "try:\n" ++
  "    json.loads(open(sys.argv[1], 'rb').read().decode('utf-8'), parse_constant=const, object_pairs_hook=pairs)\n" ++
  "except Exception as e:\n" ++
  "    print(e); sys.exit(1)\n"

-- @tg: implements:: [[openspec:differential-testing#Reader strictness]]
/-- Whether Python's strict `json.loads` accepts a file, and its message. -/
def strictJson (path : System.FilePath) : IO (Bool × String) := do
  match ← (IO.Process.output { cmd := "python3", args := #["-I", "-c", strictJsonProgram, path.toString] }).toBaseIO with
  | .error e => return (false, s!"cannot run python3: {e}")
  | .ok o => return (o.exitCode == 0, o.stdout.trimAscii.toString)

/-- A recorded query certificate: regime, data, query and certificate paths. -/
structure Recorded where
  regime : String
  data : System.FilePath
  query : System.FilePath
  cert : System.FilePath
  deriving Inhabited

/-- The query certificates `corpus.tsv` records as accepted. -/
def recorded (root : System.FilePath) : IO (Array Recorded) := do
  let dir := root / "check" / "CheckTests" / "data"
  let lines := (← IO.FS.readFile (dir / "corpus.tsv")).splitOn "\n"
  let mut out := #[]
  for l in lines do
    match l.splitOn "\t" with
    | [r, d, q, c, "0"] => if q != "-" then out := out.push ⟨r, dir / d, dir / q, dir / c⟩
    | _ => pure ()
  return out

/-- The largest output a run may write. -/
def maxOutput : Nat := 65536

/-- The failures of one byte mutant's run, given its exit code, time and output size, and, for
an accepted mutant, what the strict JSON oracle said and why the in-process check rejected it
(`none` when it accepted). -/
def judge (exit : UInt32) (ms outBytes : Nat) (strict : Bool × String) (inProcess : Option String) :
    List String :=
  (if exit == 0 || exit == 2 || exit == 3 then [] else [s!"exit {exit}"]) ++
  (if ms > 5000 then [s!"took {ms} ms"] else []) ++
  (if outBytes > maxOutput then [s!"wrote {outBytes} bytes"] else []) ++
  (if exit != 0 then [] else
    (if strict.1 then [] else [s!"accepted, but json.loads rejects it: {strict.2}"]) ++
    (match inProcess with | none => [] | some why => [s!"accepted, but {why}"]))

-- @tg: implements:: [[openspec:differential-testing#Reader strictness]]
/-- Check one byte mutant: the failures. -/
def byteMutant (tmp : System.FilePath) (rc : Recorded) (bytes : ByteArray) : IO (List String) := do
  let file := tmp / "mutant.json"
  IO.FS.writeBinFile file bytes
  let r ← check rc.regime rc.data rc.query file
  if r.exit != 0 then return judge r.exit r.ms r.out.utf8ByteSize (true, "") none
  let strict ← strictJson file
  let inProcess : Option String ← do
    match String.fromUTF8? bytes with
    | none => pure (some "not UTF-8")
    | some s =>
      match Certificate.parse s with
      | .error err => pure (some s!"Certificate.parse fails: {err}")
      | .ok c =>
        let g ← (Cli.readGraph "data" rc.data).run
        let q ← (Cli.readGraph "query" rc.query).run
        match g, q, Regime.ofName? rc.regime with
        | .ok g, .ok q, some regime =>
          match checkRegime regime g q c with
          | .error err => pure (some s!"checkRegime rejects it in process: {err}")
          | .ok () => pure none
        | _, _, _ => pure (some "the recorded data cannot be read")
  return judge r.exit r.ms r.out.utf8ByteSize strict inProcess

end LeanRDF.Fuzz.Cert
