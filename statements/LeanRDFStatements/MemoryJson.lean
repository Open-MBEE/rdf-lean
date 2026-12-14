import LeanRDFStatements.Memory
import Lean.Data.Json

/-!
# Memory fields of the certificate envelope

A memory certificate is a version-2 certificate whose envelope carries three more fields, read
and written beside the fields of `LeanRDF.Cert.Envelope`:

```json
"envelope": {"graph": "sha256:…", "query": "sha256:…", …,
             "view": {"tx": "asOf", "t": 5, "validAt": 1730000000000},
             "export": "sha256:…",
             "citations": [[0, 3], [1, 1]]}
```

- `view`: the view the certificate was issued in (`tx` is `now`, `asOf` with `t`, or `history`;
  `validAt` is optional);
- `export`: `Graph.digest` of `sg.toRDF v`, the RDFC-1.0 canonical N-Quads of the export;
- `citations`: `[nodeId, eid]` pairs.

A check recomputes `export` from the records and the view and rejects a mismatch, and the
envelope's `graph` digest, when present, must equal `export`. When an envelope has `export` and
no `graph`, `export` stands for `graph`. Untrusted input code: what it reads is checked by
`checkMem` and by the digests.
-/

namespace LeanRDF.Statements

open Lean (Json)
open Cert

/-! ## Views as text and JSON -/

namespace View

/-- A view as the command line writes it: `now`, `asof:T` or `history`, then `@MS` for a
valid-time point. -/
def name (v : View) : String :=
  let tx := match v.tx with
    | .now => "now"
    | .asOf t => s!"asof:{t}"
    | .history => "history"
  match v.valid with
  | .unfiltered => tx
  | .at d => s!"{tx}@{d}"

/-- Read a view written by `name`. -/
def parse? (s : String) : Option View :=
  let (txs, valid?) := match s.splitOn "@" with
    | [a] => (a, some ValidSel.unfiltered)
    | [a, d] => (a, d.toInt?.map ValidSel.at)
    | _ => (s, none)
  let tx? : Option TxSel :=
    if txs == "now" then some .now
    else if txs == "history" then some .history
    else if txs.startsWith "asof:" then ((txs.drop 5).toString.toNat?).map TxSel.asOf
    else none
  match tx?, valid? with
  | some tx, some valid => some { tx, valid }
  | _, _ => none

/-- A view as the envelope's `view` object. -/
def toJson (v : View) : Json :=
  let tx : List (String × Json) := match v.tx with
    | .now => [("tx", "now")]
    | .asOf t => [("tx", "asOf"), ("t", Lean.toJson t)]
    | .history => [("tx", "history")]
  let valid : List (String × Json) := match v.valid with
    | .unfiltered => []
    | .at d => [("validAt", Lean.toJson d)]
  Json.mkObj (tx ++ valid)

/-- Read the envelope's `view` object. -/
def ofJson (j : Json) : Except String View := do
  let tx ← match ← (← j.getObjVal? "tx").getStr? with
    | "now" => pure TxSel.now
    | "history" => pure TxSel.history
    | "asOf" => pure (TxSel.asOf (← (← j.getObjVal? "t").getNat?))
    | other => throw s!"envelope: unknown view tx {other}"
  let valid ← match j.getObjVal? "validAt" with
    | .ok d => pure (ValidSel.at (← d.getInt?))
    | .error _ => pure ValidSel.unfiltered
  return { tx, valid }

end View

/-! ## The memory fields -/

-- @tg: implements:: [[openspec:certified-memory#Memory envelope fields]]
/-- The memory fields of an envelope. -/
structure MemEnvelope where
  view : Option View := none
  /-- The envelope's `export` digest (`export` is a Lean keyword). -/
  exportDigest : Option String := none
  deriving Repr, Inhabited

/-- The export digest of a statement graph in a view: the digest of `sg.toRDF v`. -/
def exportDigest (sg : StatementGraph) (v : View) : Except String String :=
  (sg.toRDF v).digest

-- @tg: implements:: [[openspec:certified-memory#Memory envelope fields]]
/-- Verify the memory fields against the export digest a checker computed: `export` must equal
it, and so must the envelope's `graph` digest. The first mismatch is the reason. -/
def MemEnvelope.verify (me : MemEnvelope) (env : Option Envelope) (digest : String) :
    Except String Unit := do
  if let some d := me.exportDigest then
    unless d == digest do throw "envelope: export digest mismatch"
  if let some e := env then
    unless e.graph == digest do throw "envelope: graph digest is not the export digest"

private def citationOf (j : Json) : Except String Citation := do
  match (← j.getArr?).toList with
  | [n, e] => return { node := ← n.getNat?, eid := ← e.getNat? }
  | _ => throw "envelope: a citation must be a pair [nodeId, eid]"

/-- Read a memory certificate: a certificate of version 1 or 2, and, from a version-2 envelope,
its `view`, `export` and `citations`. -/
def MemCert.ofJson (j : Json) : Except String (MemCert × MemEnvelope) := do
  match j.getObjVal? "envelope" with
  | .error _ =>
    let c ← Certificate.ofJson j
    return ({ cert := c }, {})
  | .ok e =>
    -- `export` stands for a missing `graph`
    let e' := match e.getObjVal? "graph", e.getObjVal? "export" with
      | .error _, .ok d => e.setObjVal! "graph" d
      | _, _ => e
    let c ← Certificate.ofJson (j.setObjVal! "envelope" e')
    let view ← match e.getObjVal? "view" with
      | .ok v => some <$> View.ofJson v
      | .error _ => pure none
    let exportDigest ← match e.getObjVal? "export" with
      | .ok d => some <$> d.getStr?
      | .error _ => pure none
    let citations ← match e.getObjVal? "citations" with
      | .ok cs => (← cs.getArr?).toList.mapM citationOf
      | .error _ => pure []
    return ({ cert := c, citations }, { view, exportDigest })

/-- Parse a memory certificate from JSON text. -/
def MemCert.parse (s : String) : Except String (MemCert × MemEnvelope) := do
  MemCert.ofJson (← Json.parse s)

/-- A memory certificate as JSON: the certificate, and when it has an envelope, the memory
fields in it. -/
def MemCert.toJson (mc : MemCert) (me : MemEnvelope) : Json :=
  let j := mc.cert.toJson
  match j.getObjVal? "envelope" with
  | .error _ => j
  | .ok e =>
    let e := match me.view with | some v => e.setObjVal! "view" v.toJson | none => e
    let e := match me.exportDigest with | some d => e.setObjVal! "export" (Json.str d) | none => e
    let e := e.setObjVal! "citations" (Json.arr (mc.citations.toArray.map fun ct =>
      Json.arr #[Lean.toJson ct.node, Lean.toJson ct.eid]))
    j.setObjVal! "envelope" e

/-- A memory certificate as indented JSON text. -/
def MemCert.render (mc : MemCert) (me : MemEnvelope) : String := (mc.toJson me).pretty

end LeanRDF.Statements
