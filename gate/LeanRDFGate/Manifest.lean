import Lean.Data.Json
import LeanRDFCheck

/-!
# The manifest of a delta

A JSON object that marks the derived triples of an addition, each with the certificate that
proves it and the rule set it is checked under:

```json
{"derived": [{"triple": "<http://example.org/ada> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/Staff> .",
              "rules": "rdfs", "cert": "cert-ada.json"}]}
```

`triple` is one RDF 1.2 N-Triples statement, `rules` one of `simple`, `rdf`, `rdfs`, `owl` and
`el`, and `cert` the path of a version-2 certificate envelope, relative to the manifest. Reading
is untrusted: a malformed manifest is an input error.
-/

namespace LeanRDF.Gate

open Lean (Json)
open Check

/-- A derived triple of the manifest, before its certificate is read. -/
structure ManifestEntry where
  triple : Triple
  regime : Regime
  cert : System.FilePath
  deriving Inhabited

/-- A manifest: the derived triples, in the order listed. -/
structure Manifest where
  derived : List ManifestEntry
  deriving Inhabited

/-- A triple as N-Triples text, for messages. -/
def tripleText (t : Triple) : String :=
  s!"{t.s.toNTriples} {t.p.toNTriples} {t.o.toNTriples} ."

/-- Read one N-Triples statement. -/
def parseTripleLine (s : String) : Except String Triple := do
  let g ← (NTriples.parse s).mapError toString
  match g.toList with
  | [t] => return t
  | [] => throw "expected one triple, found none"
  | _ => throw "expected one triple, found several"

-- @tg: implements:: [[openspec:write-gate#Delta format]] {note: "the manifest"}
/-- Read a manifest; entry `i` of an error is its position in `derived`, from 1. -/
def Manifest.ofJson (j : Json) : Except String Manifest := do
  let entries ← match j.getObjVal? "derived" with
    | .ok v => v.getArr?
    | .error _ => pure #[]
  let derived ← entries.toList.zipIdx.mapM fun (e, i) => do
    let at_ := s!"derived entry {i + 1}"
    let t ← match e.getObjValAs? String "triple" with
      | .ok s => (parseTripleLine s).mapError (s!"{at_}: triple: " ++ ·)
      | .error _ => throw s!"{at_}: missing \"triple\""
    let r ← match e.getObjValAs? String "rules" with
      | .ok s => match Regime.ofName? s with
        | some r => pure r
        | none => throw s!"{at_}: unknown rule set {s}: expected simple, rdf, rdfs, owl or el"
      | .error _ => throw s!"{at_}: missing \"rules\""
    let c ← match e.getObjValAs? String "cert" with
      | .ok s => pure (System.FilePath.mk s)
      | .error _ => throw s!"{at_}: missing \"cert\""
    return { triple := t, regime := r, cert := c }
  return { derived }

/-- Parse a manifest from JSON text. -/
def Manifest.parse (s : String) : Except String Manifest := do
  Manifest.ofJson (← Json.parse s)

end LeanRDF.Gate
