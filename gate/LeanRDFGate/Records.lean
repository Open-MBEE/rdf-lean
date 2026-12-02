import LeanRDFStatements
import LeanRDFGate.Delta

/-!
# Records

What an admitted write becomes in tiramemsu's statement-record model:

- one record per added triple, in the order of the addition, with the transaction `T` and fresh
  eids from the first eid;
- each record of the store that is live now and holds a removed triple, with `txRetracted := T`;
- for each derived triple with record eid `e`, a provenance record
  `({"eid": e}, urn:leanrdf:certifiedBy, "sha256:…")` whose object is the digest of the
  certificate, after the added records.

The emitted records, with the store they update, must satisfy `StatementGraph.WellFormed`; the
gate checks this before emitting. A record of the store contributes a triple to the memory
when it is live now and its subject and object are terms; a record about another record (an
eid in subject or object) is a statement about a statement, not a triple of the memory.
-/

namespace LeanRDF.Gate

open Statements

/-- The predicate of provenance records. Outside the `stmt:` and `tm:` names that the
statement-graph well-formedness check reserves. -/
def certifiedBy : IRI := ⟨"urn:leanrdf:certifiedBy"⟩

/-- The digest a provenance record cites: SHA-256 of the certificate's canonical JSON
rendering (`Certificate.render`). -/
def certDigest (c : Cert.Certificate) : String := "sha256:" ++ Canon.sha256 c.render

/-- The triple a record holds, if its subject and object are terms. -/
def recordTriple? (r : Record) : Option Triple :=
  match r.s, r.o with
  | .term s, .term o => some ⟨s, .iri r.p, o⟩
  | _, _ => none

/-- A record live now: not retracted (`View` with `tx := now`). -/
def liveNow (r : Record) : Bool := r.live {}

/-- The triples of the memory: those of the records live now. -/
def storeTriples (store : List Record) : List Triple :=
  (store.filter liveNow).filterMap recordTriple?

/-- The removed triples that no record live now holds: an input error. -/
def unmatchedRemovals (store : List Record) (remove : List Triple) : List Triple :=
  let live := storeTriples store
  remove.filter (!live.contains ·)

/-- The records of the store a removal retracts, with `txRetracted := tx`. -/
def retractions (store : List Record) (remove : List Triple) (tx : Nat) : List Record :=
  (store.filter fun r => liveNow r && (recordTriple? r).any remove.contains).map
    ({ · with txRetracted := some tx })

/-- The record of an added triple. -/
def addRecord (tx eid : Nat) (t : Triple) : Except String Record :=
  match t.p with
  | .iri p => .ok { eid, s := .term t.s, p, o := .term t.o, txAdded := tx }
  | _ => .error s!"the predicate of {tripleText t} is not an IRI"

/-- The records of the added triples, eids from `firstEid` in the order of the addition. -/
def addRecords (tx firstEid : Nat) (added : List Triple) : Except String (List Record) :=
  added.zipIdx.mapM fun (t, i) => addRecord tx (firstEid + i) t

/-- The provenance records of the derived triples, eids after those of the added triples. -/
def provenanceRecords (tx firstEid : Nat) (d : Delta) : List Record :=
  let base := firstEid + d.added.length
  d.derived.zipIdx.filterMap fun (x, j) =>
    (d.added.idxOf? x.triple).map fun i =>
      { eid := base + j, s := .eid (firstEid + i), p := certifiedBy,
        o := .term (.lit (.typed (certDigest x.cert) Vocab.xsd.string)), txAdded := tx }

/-- The store updated by the emitted records: each retracted record replaces its original,
and the new records are added. -/
def applyRecords (store emitted : List Record) : List Record :=
  let replaced := store.map fun r => (emitted.find? (·.eid == r.eid)).getD r
  replaced ++ emitted.filter fun e => !store.any (·.eid == e.eid)

-- @tg: implements:: [[openspec:write-gate#Record emission]]
/-- The records of an admitted write: retractions, added records, provenance. The errors are
the reasons the records cannot be written: a predicate that is not an IRI, an eid already in
use, or a record that breaks `WellFormed` with the store. -/
def emitRecords (store : List Record) (d : Delta) (tx firstEid : Nat) :
    Except (List String) (List Record) := do
  let adds ← (addRecords tx firstEid d.added).mapError ([·])
  for r in adds ++ provenanceRecords tx firstEid d do
    if store.any (·.eid == r.eid) then throw [s!"eid {r.eid} is already in the store"]
  let emitted := retractions store d.remove tx ++ adds ++ provenanceRecords tx firstEid d
  let g ← (StatementGraph.ofList? (applyRecords store emitted)).mapError ([·])
  match g.check with
  | [] => return emitted
  | vs => throw (vs.map fun (e, v) => s!"record {e}: {v.name}")

end LeanRDF.Gate
