import LeanRDFFuzz.Oxilite

/-!
# Parser oracles

- **Self-consistency**, with no second engine: a parsed document, serialized with
  `Dataset.toNQuads` and parsed again with `NQuads.parse`, gives a dataset with the same
  `toList`. Every parse ends within `caseLimitMs`, and every parse error carries a line and a
  column.
- **Documents against oxilite:** both engines agree on acceptance, and when both accept, the
  RDFC-1.0 canonical N-Quads of the two datasets are equal strings
  ([[decisions#Digests over RDFC-1.0 canonical N-Quads]]).
- **SPARQL against oxilite:** both engines agree on whether a query parses, and for an accepted
  `SELECT` without `SERVICE`, the answers on the generated dataset agree as multisets up to
  blank-node renaming, as sequences under `ORDER BY` (`LeanRDF.Sparql.Compare`).
-/

namespace LeanRDF.Fuzz.Oracle

open LeanRDF.Sparql Oxilite

/-- The longest a case may take, in milliseconds. -/
def caseLimitMs : Nat := 5000

/-- A failed check: the oracle and what went wrong. -/
structure Failure where
  oracle : String
  detail : String
  deriving Repr, BEq, Inhabited

/-- LeanRDF's parse of a document, timed: the quads or the error, and the milliseconds taken. -/
def timedParse (f : Fmt) (doc : String) : IO (Except NTriples.ParseError (Array Quad) × Nat) := do
  let t0 ← IO.monoMsNow
  let r := parseDoc f doc
  -- force the result before reading the clock again
  let n := match r with | .ok qs => qs.size | .error e => e.line
  let t1 ← IO.monoMsNow
  return (r, t1 - t0 + 0 * n)

-- @tg: implements:: [[openspec:differential-testing#Parser self-consistency]]
/-- The self-consistency oracle on one document: LeanRDF's outcome (accepted with the canonical
N-Quads of what it read, or rejected) and the failures. -/
def selfConsistency (f : Fmt) (doc : String) : IO (Outcome × List Failure) := do
  let (r, ms) ← timedParse f doc
  let slow := if ms > caseLimitMs then [⟨"time", s!"the parse took {ms} ms"⟩] else []
  match r with
  | .error e =>
    let pos := if e.line ≥ 1 && e.col ≥ 1 then [] else [⟨"position", s!"an error without a position: {e}"⟩]
    return (.rejected (toString e), slow ++ pos)
  | .ok qs =>
    let d := Dataset.ofList qs.toList
    match d.toNQuads with
    | .error e => return (.error e, slow ++ [⟨"self-consistency", s!"the parsed dataset cannot be written: {e}"⟩])
    | .ok nq =>
      let back := match NQuads.parse nq with
        | .error e => [⟨"self-consistency", s!"its N-Quads do not parse: {e}\n{nq}"⟩]
        | .ok d2 => if d2.toList == d.toList then []
          else [⟨"self-consistency", s!"its N-Quads parse to another dataset:\n{nq}"⟩]
      match Canon.canonicalNQuads d with
      | .ok c => return (.accepted c, slow ++ back)
      | .error e => return (.error s!"canonicalization: {e}", slow ++ back)

/-- How two engines' outcomes on one case compare. -/
inductive Verdict where
  | agree
  | disagree (what : String)
  /-- Not compared: one engine failed in a way that is not a verdict on the input. -/
  | skipped (why : String)
  deriving Repr, BEq, Inhabited

-- @tg: implements:: [[openspec:differential-testing#Document differential against oxilite]]
/-- Compare LeanRDF's and oxilite's outcomes on a document. -/
def compareDocs (lean ox : Outcome) : Verdict :=
  match lean, ox with
  | .error e, _ => .skipped s!"LeanRDF: {e}"
  | _, .error e => .skipped s!"oxilite-error: {e}"
  | .accepted a, .accepted b => if a == b then .agree else .disagree "dataset"
  | .rejected _, .rejected _ => .agree
  | _, _ => .disagree "acceptance"

/-- LeanRDF's outcome on parsing a query. -/
def leanQuery (q : String) : Outcome :=
  match LeanRDF.Sparql.parseQuery q with
  | .ok _ => .accepted ""
  | .error e => .rejected (toString e)

/-- Whether a parsed query is a `SELECT` without `SERVICE`, the queries whose answers are
compared. -/
partial def comparable (sq : SQuery) : Bool :=
  let rec noService : List GElem → Bool
    | [] => true
    | e :: es => (match e with
      | .service .. => false
      | .optional g | .minus g | .group g | .graph _ g => noService g
      | .union gs => gs.all noService
      | .sub q => comparable q
      | _ => true) && noService es
  (match sq.form with | .select .. => true | _ => false) && noService sq.where_

-- @tg: implements:: [[openspec:differential-testing#SPARQL differential against oxilite]]
/-- The SPARQL oracle on a query and a dataset (N-Quads): acceptance, then answers. -/
def compareQuery (b : Backend) (data q : String) : IO (Outcome × Outcome × Verdict) := do
  let ours := leanQuery q
  let theirs ← Oxilite.parseQuery b q
  match ours, theirs with
  | _, .error e => return (ours, theirs, .skipped s!"oxilite-error: {e}")
  | .accepted _, .rejected _ | .rejected _, .accepted _ => return (ours, theirs, .disagree "acceptance")
  | .rejected _, _ => return (ours, theirs, .agree)
  | _, _ =>
    let .ok sq := LeanRDF.Sparql.parseQuery q | return (ours, theirs, .agree)
    if !comparable sq then return (ours, theirs, .agree)
    let D ← match NQuads.parse data with
      | .ok d => pure d
      | .error e => return (ours, theirs, .skipped s!"dataset: {e}")
    let mine ← execute D sq (storeLoader D)
    let other ← Oxilite.answer b data q
    match mine, other with
    | .error e, _ => return (.error e, theirs, .skipped s!"LeanRDF: {e}")
    | _, .error e => return (ours, .error e, .skipped s!"oxilite-error: {e}")
    | .ok a, .ok o =>
      let ordered := !sq.orderBy.isEmpty
      let v := if Compare.answersMatchOrdered ordered a o then .agree else .disagree "answers"
      return (.accepted a.toJson, .accepted o.toJson, v)

end LeanRDF.Fuzz.Oracle
