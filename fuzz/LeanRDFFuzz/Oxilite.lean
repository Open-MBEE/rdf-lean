import LeanRDFSparql
import LeanRDFFuzz.Format

/-!
# oxilite through its command line

The second engine of the differential oracles, reached only through its command line
([[decisions#LeanRDF is the proof layer for oxilite]]), with the flags of the constraint
*oxilite command line* at the commit of `fuzz/OXILITE_REV`:

- a document is loaded into a fresh store with
  `oxilite load --location DB --no-system-graphs --file case.EXT`; a load error is a rejection;
- every quad is read back with
  `oxilite query --location DB --no-system-graphs --results-format json --query Q`, where `Q`
  returns the default graph and every named graph with its name; the SPARQL 1.2 JSON results are
  read with `Answer.ofJson`, triple terms and base directions included;
- a query is parsed by running it on an empty store; an error whose message starts with one of
  `parseErrorPrefixes` is a rejection, any other error is `oxilite-error`.

Each call's process outcome can be recorded (`--record FILE`) and replayed (`--replay-oxilite
FILE`), keyed by the SHA-256 of what was asked, so that the oxilite scenarios run in `lake test`
without oxilite.
-/

namespace LeanRDF.Fuzz.Oxilite

open Lean LeanRDF.Sparql

/-- What one call of oxilite gave: the stage that ended it (`load` or `query`), its exit code
and its output. -/
structure Proc where
  stage : String
  exit : Nat
  out : String
  err : String
  deriving ToJson, FromJson, Inhabited, BEq, Repr

/-- Where oxilite's outcomes come from: the binary (with a table that records each call), or a
recorded table. -/
inductive Backend where
  | live (path : String) (tmp : System.FilePath) (record : Option (IO.Ref (Std.HashMap String Proc)))
  | replay (table : Std.HashMap String Proc)

/-- The key of a call: the SHA-256 of its kind and its inputs. -/
def key (kind : String) (parts : List String) : String :=
  Canon.sha256 (kind ++ "\n" ++ "\n\u0001\n".intercalate parts)

/-- Run a process; a failure to start it is exit 127. -/
def runProc (cmd : String) (args : Array String) (stage : String) : IO Proc := do
  match ← (IO.Process.output { cmd, args }).toBaseIO with
  | .error e => return ⟨stage, 127, "", toString e⟩
  | .ok o => return ⟨stage, o.exitCode.toNat, o.stdout, o.stderr⟩

/-- The query that returns every quad: the default graph, and each named graph with its name. -/
def quadQuery : String := "SELECT ?s ?p ?o ?g WHERE { { ?s ?p ?o } UNION { GRAPH ?g { ?s ?p ?o } } }"

/-- A fresh store path in `tmp`: any earlier store there is removed. -/
def freshStore (tmp : System.FilePath) : IO System.FilePath := do
  let db := tmp / "store.db"
  for f in [db, tmp / "store.db-wal", tmp / "store.db-shm", tmp / "store.db-journal"] do
    if ← f.pathExists then IO.FS.removeFile f
  return db

/-- Load a document into a fresh store and read every quad back. -/
def liveLoad (ox : String) (tmp : System.FilePath) (ext doc : String) : IO Proc := do
  let file := tmp / s!"case.{ext}"
  IO.FS.writeFile file doc
  let db ← freshStore tmp
  let l ← runProc ox #["load", "--location", db.toString, "--no-system-graphs", "--file", file.toString] "load"
  if l.exit != 0 then return { l with out := "" }
  runProc ox #["query", "--location", db.toString, "--no-system-graphs", "--results-format", "json",
    "--query", quadQuery] "query"

/-- Run a query on a fresh store holding `data` (N-Quads; empty for none). -/
def liveQuery (ox : String) (tmp : System.FilePath) (data query : String) : IO Proc := do
  let db ← freshStore tmp
  unless data.isEmpty do
    let file := tmp / "data.nq"
    IO.FS.writeFile file data
    let l ← runProc ox #["load", "--location", db.toString, "--no-system-graphs", "--file", file.toString] "load"
    if l.exit != 0 then return l
  runProc ox #["query", "--location", db.toString, "--no-system-graphs", "--results-format", "json",
    "--query", query] "query"

/-- Ask oxilite, or its recorded table; `none` when a replayed call was not recorded. -/
def call (b : Backend) (k : String) (live : String → System.FilePath → IO Proc) : IO (Option Proc) := do
  match b with
  | .live ox tmp rec =>
    let p ← live ox tmp
    if let some r := rec then r.modify (·.insert k p)
    return some p
  | .replay t => return t[k]?

/-- Read a recorded table. A missing file is an empty table. -/
def readTable (path : System.FilePath) : IO (Std.HashMap String Proc) := do
  unless ← path.pathExists do return {}
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let obj ← IO.ofExcept j.getObj?
  let mut t : Std.HashMap String Proc := {}
  for (k, v) in obj.toArray do
    t := t.insert k (← IO.ofExcept (fromJson? v))
  return t

/-- Write a recorded table, merged into the one at `path`, keys sorted. -/
def writeTable (path : System.FilePath) (t : Std.HashMap String Proc) : IO Unit := do
  let old ← readTable path
  let all := t.fold (fun acc k v => acc.insert k v) old
  let entries := all.toArray.qsort (fun a b => a.1 < b.1)
  let body := ",\n".intercalate (entries.toList.map fun (k, v) => s!" {(toJson k).compress}: {(toJson v).compress}")
  IO.FS.writeFile path ("{\n" ++ body ++ "\n}\n")

/-- What an engine did with an input: accepted it (with the canonical N-Quads of what it read,
or an answer's text), rejected it, or failed in another way. -/
inductive Outcome where
  | accepted (canon : String)
  | rejected (msg : String)
  | error (msg : String)
  deriving Repr, BEq, Inhabited

/-- The class of an outcome, as in reports and the corpus. -/
def Outcome.cls : Outcome → String
  | .accepted _ => "accepted" | .rejected _ => "rejected" | .error _ => "error"

/-- The message of an outcome, or its canonical form. -/
def Outcome.text : Outcome → String
  | .accepted c => c | .rejected m => m | .error m => m

/-- The quads of a SPARQL JSON answer to `quadQuery`. -/
def quadsOfJson (out : String) : Except String (List Quad) := do
  match ← Answer.ofJson out with
  | .solutions _ rows =>
    rows.mapM fun μ => do
      let some s := μ.find? "s" | throw "a row without ?s"
      let some p := μ.find? "p" | throw "a row without ?p"
      let some o := μ.find? "o" | throw "a row without ?o"
      return ⟨s, p, o, μ.find? "g"⟩
  | _ => throw "not a solution sequence"

/-- oxilite's outcome on a document. -/
def loadDoc (b : Backend) (f : Fmt) (doc : String) : IO Outcome := do
  let some p ← call b (key "load" [f.name, doc]) (fun ox tmp => liveLoad ox tmp f.name doc)
    | return .error "no recorded oxilite outcome"
  if p.stage == "load" && p.exit != 0 then return .rejected p.err.trimAscii.toString
  if p.exit != 0 then return .error s!"quads query: {p.err.trimAscii}"
  match quadsOfJson p.out with
  | .error e => return .error s!"reading oxilite's quads: {e}"
  | .ok qs =>
    match Canon.canonicalNQuads (Dataset.ofList qs) with
    | .ok c => return .accepted c
    | .error e => return .error s!"canonicalizing oxilite's quads: {e}"

/-- The prefixes of oxilite's messages for a query it cannot parse (`spargebra`'s parser
errors, after the `error: ` of the command line). -/
def parseErrorPrefixes : List String := ["error at ", "Parser error", "Syntax error"]

/-- Whether an error message of `oxilite query` reports a parse error. -/
def isParseError (err : String) : Bool :=
  let m := err.trimAscii.toString
  let m := if m.startsWith "error: " then (m.drop 7).toString else m
  parseErrorPrefixes.any (fun p => m.startsWith p)

/-- oxilite's outcome on parsing a query: run on an empty store. -/
def parseQuery (b : Backend) (q : String) : IO Outcome := do
  let some p ← call b (key "parse" [q]) (fun ox tmp => liveQuery ox tmp "" q)
    | return .error "no recorded oxilite outcome"
  if p.exit == 0 then return .accepted ""
  let msg := p.err.trimAscii.toString
  return if isParseError msg then .rejected msg else .error msg

/-- oxilite's answer to a query over a dataset given as N-Quads. -/
def answer (b : Backend) (data q : String) : IO (Except String Answer) := do
  let some p ← call b (key "answer" [data, q]) (fun ox tmp => liveQuery ox tmp data q)
    | return .error "no recorded oxilite outcome"
  if p.exit != 0 then return .error s!"{p.stage}: {p.err.trimAscii}"
  return Answer.ofJson p.out

end LeanRDF.Fuzz.Oxilite
