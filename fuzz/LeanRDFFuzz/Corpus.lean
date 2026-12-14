import LeanRDFFuzz.Oracle
import LeanRDFFuzz.Gen.Cert

/-!
# The regression corpus and the classified differences

Each minimized failure is kept in `fuzz/corpus/<format>/`: the input as `<sha256>.<ext>` and its
record as `<sha256>.json`, with the seed, the case, the generator version, the oracle, each
engine's outcome when it was found, and the outcome LeanRDF is expected to give now. A
certificate case (`corpus/cert/`) keeps the certificate as `<sha256>.cert` and its data and query
in the record, with the expected exit code of `leanrdf-check`.

`replay` runs LeanRDF on every case and fails when its outcome differs from the expected one. It
needs no oxilite: a case recorded as a LeanRDF bug is fixed by changing its expected outcome
to the fixed one in the same change as the fix, and replay then keeps it fixed.

`known-differences.tsv` lists classified disagreements with oxilite by the SHA-256 of their
minimized case: `sha256`, `format`, `class` (`leanrdf-bug`, `oxilite-difference` or
`spec-ambiguity`, the classes of `sparql/diff-report.md`) and a note.
-/

namespace LeanRDF.Fuzz.Corpus

open Lean Oxilite

/-- The record of a corpus case. -/
structure Entry where
  sha256 : String
  format : String
  seed : String
  caseNumber : Nat
  generator : String
  oracle : String
  /-- LeanRDF's outcome class when the case was found. -/
  leanrdf : String
  /-- oxilite's outcome class when the case was found, if it was compared. -/
  oxilite : Option String := none
  /-- The outcome class LeanRDF must give on replay (for certificates, the exit code). -/
  expected : String
  /-- The canonical N-Quads LeanRDF must read, when `expected` is `accepted`. -/
  canonical : Option String := none
  /-- For certificates: the regime, the data and the query, as N-Triples. -/
  regime : Option String := none
  data : Option String := none
  query : Option String := none
  note : String := ""
  deriving ToJson, FromJson, Inhabited, Repr

/-- The extension of a corpus input. -/
def ext (format : String) : String := if format == "cert" then "cert" else format

/-- Write a case into the corpus; its path. -/
def write (dir : System.FilePath) (e : Entry) (input : String) : IO System.FilePath := do
  let d := dir / e.format
  IO.FS.createDirAll d
  IO.FS.writeFile (d / s!"{e.sha256}.{ext e.format}") input
  IO.FS.writeFile (d / s!"{e.sha256}.json") ((toJson e).pretty ++ "\n")
  return d / s!"{e.sha256}.{ext e.format}"

/-- Every corpus case: its record and its input, sorted by path. -/
def entries (dir : System.FilePath) : IO (Array (Entry × String)) := do
  unless ← dir.pathExists do return #[]
  let files := (← dir.walkDir).filter (·.extension == some "json")
  let mut out := #[]
  for f in files.qsort (fun a b => a.toString < b.toString) do
    let e : Entry ← IO.ofExcept (fromJson? (← IO.ofExcept (Json.parse (← IO.FS.readFile f))))
    let input ← IO.FS.readFile (f.withExtension (ext e.format))
    out := out.push (e, input)
  return out

/-- Replay one case: the failures. -/
def replayOne (tmp : System.FilePath) (e : Entry) (input : String) : IO (List String) := do
  let tag := s!"corpus/{e.format}/{e.sha256}"
  if e.format == "cert" then
    let some data := e.data | return [s!"{tag}: no data"]
    let some query := e.query | return [s!"{tag}: no query"]
    IO.FS.writeFile (tmp / "data.nt") data
    IO.FS.writeFile (tmp / "query.nt") query
    IO.FS.writeFile (tmp / "cert.json") input
    let r ← Cert.check (e.regime.getD "rdfs") (tmp / "data.nt") (tmp / "query.nt") (tmp / "cert.json")
    return if toString r.exit == e.expected then [] else [s!"{tag}: exit {r.exit}, expected {e.expected}\n{r.out}"]
  let some f := Fmt.ofName? e.format | return [s!"{tag}: unknown format"]
  if f == .rq then
    let o := Oracle.leanQuery input
    return if o.cls == e.expected then [] else [s!"{tag}: {o.cls}, expected {e.expected}: {o.text}"]
  let (o, fails) ← Oracle.selfConsistency f input
  let mut out := fails.map fun x => s!"{tag}: {x.oracle}: {x.detail}"
  if o.cls != e.expected then out := out ++ [s!"{tag}: {o.cls}, expected {e.expected}: {o.text}"]
  if let (.accepted c, some c') := (o, e.canonical) then
    if c != c' then out := out ++ [s!"{tag}: reads another dataset:\n{c}"]
  return out

-- @tg: implements:: [[openspec:differential-testing#Minimized regression corpus]]
/-- Replay every corpus case: the number of cases and the failures. -/
def replay (dir : System.FilePath) : IO (Nat × List String) := do
  let es ← entries dir
  IO.FS.withTempDir fun tmp => do
    let mut fails := []
    for (e, input) in es do fails := fails ++ (← replayOne tmp e input)
    return (es.size, fails)

/-- A classified difference: a row of `known-differences.tsv`, `key`, format, class and note.
The key is the SHA-256 of a minimized case, or a class of differences: `lean:TEXT` or
`oxilite:TEXT` match a difference whose LeanRDF or oxilite outcome (a message, or the canonical
N-Quads) contains `TEXT`. The format `*` matches every format. -/
structure Known where
  key : String
  format : String
  cls : String
  note : String

/-- Whether the row classifies a difference of format `f`, with the minimized case's SHA-256
and the two outcome texts. -/
def Known.matches (k : Known) (f sha lean ox : String) : Bool :=
  (k.format == f || k.format == "*") &&
    (k.key == sha ||
     (k.key.startsWith "lean:" && (lean.splitOn (k.key.drop 5).toString).length > 1) ||
     (k.key.startsWith "oxilite:" && (ox.splitOn (k.key.drop 8).toString).length > 1))

/-- The classes a difference can have. -/
def classes : List String := ["leanrdf-bug", "oxilite-difference", "spec-ambiguity"]

/-- Read `known-differences.tsv`; a missing file is empty. -/
def readKnown (path : System.FilePath) : IO (List Known) := do
  unless ← path.pathExists do return []
  let mut out := []
  for l in (← IO.FS.readFile path).splitOn "\n" do
    if l.isEmpty || l.startsWith "#" then continue
    match l.splitOn "\t" with
    | [h, f, c, n] =>
      unless classes.contains c do throw (IO.userError s!"{path}: unknown class {c}")
      out := out ++ [⟨h, f, c, n⟩]
    | _ => throw (IO.userError s!"{path}: bad line: {l}")
  return out

end LeanRDF.Fuzz.Corpus
