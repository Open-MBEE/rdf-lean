import LeanRDFSparql.Results
import LeanRDFSparql.Dataset

/-!
# Running queries

`execute` runs a parsed query on a dataset. It loads the graphs of the query's `FROM` and
`FROM NAMED` clauses (`loadGraphs`, IO), builds the query dataset (`queryDataset`, pure, §13.2)
and runs the proven `Eval.runQuery` on it (`executeRows`); the query form then builds the answer
(SELECT columns, ASK, a CONSTRUCT graph, a DESCRIBE graph). The `leanrdf-sparql query` command
loads an RDF file and prints the answer with oxilite's flag names; its loader reads `FROM` graphs
from the loaded dataset's named graphs, then from `file:` IRIs.
-/

namespace LeanRDF.Sparql

/-- The variables SELECT * returns: those in scope in the pattern, in order. -/
def starVars (q : SQuery) : List Var := dedup (scopeOf q.where_)

/-- Rename the blank nodes of a graph apart by a prefix (for merges and CONSTRUCT). -/
def renameBNodes (pfx : String) (g : Graph) : Graph :=
  Graph.ofList (g.toList.map (·.renameBNodes fun b => ⟨pfx ++ b.label⟩))

/-- Instantiate a CONSTRUCT template for one solution; blank nodes are fresh per solution, and
triples with an unbound variable or that are not RDF triples are left out (§16.2). -/
def instantiateTemplate (tpl : List TriplePattern) (μ : Mapping) (i : Nat) : List Triple :=
  tpl.filterMap fun tp =>
    let inst : TermPat → Option Term := fun
      | .var v => μ.find? v
      | .term (.bnode b) => some (.bnode ⟨b.label ++ "_" ++ toString i⟩)
      | .term t => some t
    match inst tp.s, inst tp.p, inst tp.o with
    | some s, some p, some o =>
      let t : Triple := ⟨s, p, o⟩
      if decide t.WellFormed then some t else none
    | _, _, _ => none

-- @tg: implements:: [[openspec:sparql-algebra#Evaluator over the query dataset]] {note: "loadGraphs"}
/-- Load the graph of each distinct IRI of a query's dataset clauses, once, in order. The loader
is IO and untrusted, like every parser; what is built from its graphs is `queryDataset`. -/
def loadGraphs (load : IRI → IO (Except String Graph)) (cl : List (Bool × IRI)) :
    IO (Except String (List (IRI × Graph))) := do
  let mut gs : List (IRI × Graph) := []
  for i in dedup (cl.map (·.2)) do
    match ← load i with
    | .ok g => gs := gs ++ [(i, g)]
    | .error e => return .error e
  return .ok gs

-- @tg: implements:: [[openspec:sparql-algebra#Evaluator over the query dataset]] {note: "executeRows"}
/-- The rows of a query over its own dataset: `Eval.runQuery` on `queryDataset`, built from the
loaded graphs `gs` of its dataset clauses. -/
def executeRows (D : Dataset) (sq : SQuery) (gs : List (IRI × Graph)) (q : Query) : List Mapping :=
  Eval.runQuery (queryDataset D sq.dataset gs) q

-- @tg: implements:: [[openspec:sparql-algebra#Evaluator over the query dataset]] {note: "executeRows_answer"}
/-- The rows of a query are a correct answer over the dataset its clauses name (§13.2, §18.5). -/
theorem executeRows_answer {D : Dataset} {sq : SQuery} {gs : List (IRI × Graph)} {q : Query}
    (_h : sq.toAlgebra = .ok q) :
    Spec.Answer (queryDataset D sq.dataset gs) q (executeRows D sq gs q) :=
  runQuery_answer _ q

-- @tg: implements:: [[openspec:sparql-syntax#Translation to the algebra]] {note: "query forms"}
/-- Answer a parsed query on a dataset, given the loaded graphs `gs` of its dataset clauses: the
rows come from `executeRows`, then the query form builds the answer. Pure. -/
def executeWith (D : Dataset) (sq : SQuery) (gs : List (IRI × Graph) := []) :
    Except String Answer := do
  let q ← sq.toAlgebra
  let rows := executeRows D sq gs q
  match sq.form with
  | .select _ _ proj =>
    let vars := match proj with
      | some items => items.map (·.1)
      | none => starVars sq
    return .solutions vars rows
  | .ask => return .boolean !rows.isEmpty
  | .construct tpl =>
    return .graph (Graph.ofList (rows.zipIdx.flatMap fun (μ, i) => instantiateTemplate tpl μ i))
  | .describe targets =>
    let terms : List Term := match targets with
      | some ts => ts.flatMap fun
        | .term t => [t]
        | .var v => rows.filterMap (·.find? v)
      | none => rows.flatMap (·.toList.map (·.2))
    let g := (queryDataset D sq.dataset gs).defaultGraph
    return .graph (Graph.ofList (g.toList.filter fun t => terms.contains t.s))

-- @tg: implements:: [[openspec:sparql-algebra#Evaluator over the query dataset]] {note: "execute"}
/-- Run a parsed query on a dataset: load the graphs its `FROM` and `FROM NAMED` clauses name
with `load` (`loadGraphs`), then answer it over `queryDataset` (`executeWith`). -/
def execute (D : Dataset) (sq : SQuery)
    (load : IRI → IO (Except String Graph) := fun i => pure (.error s!"no loader for <{i.val}>")) :
    IO (Except String Answer) := do
  match ← loadGraphs load sq.dataset with
  | .error e => return .error e
  | .ok gs => return executeWith D sq gs

/-! ## The command line -/

/-- The dataset whose default graph holds the triples: `Dataset.ofGraph (Graph.ofList ts)`
without building and listing the graph first. -/
def ofTriples (ts : Array Triple) : Dataset := Dataset.ofList (ts.toList.map (Quad.ofTriple · none))

-- @tg: implements:: [[openspec:sparql-syntax#SPARQL command line]]
/-- Read an RDF file as a dataset, by extension: N-Triples (`.nt`), N-Quads (`.nq`), TriG
(`.trig`), RDF/XML (`.rdf`) or Turtle (any other). -/
def loadDataset (path : System.FilePath) : IO (Except String Dataset) := do
  let src ← match ← (IO.FS.readFile path).toBaseIO with
    | .ok s => pure s
    | .error e => return .error s!"cannot read {path}: {e}"
  let base := "file://" ++ path.toString
  return match path.extension with
    | some "nt" => (NTriples.parseTriples src).map ofTriples |>.mapError toString
    | some "nq" => (NQuads.parse src).mapError toString
    | some "trig" => (TriG.parse src base).mapError toString
    | some "rdf" => (RdfXml.parseTriples src base).map ofTriples |>.mapError toString
    | _ => (Turtle.parseTriples src base).map ofTriples |>.mapError toString

-- @tg: implements:: [[openspec:sparql-syntax#SPARQL command line]] {note: "FROM loader"}
/-- The command line's loader for an IRI of a dataset clause: the named graph of that name in the
store `D` if there is one, as oxilite does; otherwise, for a `file:` IRI, the default graph of
that file read by extension (`loadDataset`); otherwise an error naming the IRI. There is no
network access. -/
def storeLoader (D : Dataset) (i : IRI) : IO (Except String Graph) := do
  if D.graphNames.contains (.iri i) then return .ok (D.namedGraph (.iri i))
  let path? := if i.val.startsWith "file://" then some (i.val.drop 7).toString
    else if i.val.startsWith "file:" then some (i.val.drop 5).toString else none
  match path? with
  | some path =>
    return match ← loadDataset path with
      | .ok d => .ok d.defaultGraph
      | .error e => .error s!"FROM <{i.val}>: {e}"
  | none => return .error s!"FROM <{i.val}>: not a graph of the store and not a file: IRI"

-- @tg: implements:: [[openspec:sparql-syntax#SPARQL command line]]
/-- `leanrdf-sparql query --location FILE --query Q [--results-format F]`: the exit code and
the output. -/
def runCommand (args : List String) : IO (UInt32 × String) := do
  let rec opts (l : List String) (acc : List (String × String)) : Option (List (String × String)) :=
    match l with
    | [] => some acc
    | k :: v :: rest => if k.startsWith "--" then opts rest ((k.drop 2 |>.toString, v) :: acc) else none
    | _ => none
  match args with
  | "query" :: rest =>
    let some o := opts rest [] | return (3, "usage: leanrdf-sparql query --location FILE --query Q [--results-format json|xml|csv|tsv|ntriples]")
    let some loc := o.lookup "location" | return (3, "missing --location")
    let some qtext := o.lookup "query" | return (3, "missing --query")
    let fmt := (o.lookup "results-format").getD "json"
    let D ← match ← loadDataset loc with
      | .ok d => pure d
      | .error e => return (3, s!"error: {e}")
    let sq ← match parseQuery qtext ("file://" ++ loc) with
      | .ok q => pure q
      | .error e => return (3, s!"error: query {e}")
    match ← execute D sq (storeLoader D) with
    | .error e => return (3, s!"error: {e}")
    | .ok ans =>
      let out := match ans, fmt with
        | .graph _, _ => ans.toNTriples
        | _, "xml" => ans.toXml
        | _, "csv" => ans.toCsv
        | _, "tsv" => ans.toTsv
        | _, _ => ans.toJson
      return (0, out)
  | _ => return (3, "usage: leanrdf-sparql query --location FILE --query Q [--results-format json|xml|csv|tsv|ntriples]")

end LeanRDF.Sparql
