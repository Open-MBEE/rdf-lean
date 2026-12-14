import Lean.Data.Json

/-!
# A JSON Schema subset

Enough of JSON Schema (draft 2020-12) to check the manifest against `trust/manifest.schema.json`
without a dependency: `type`, `properties`, `required`, `additionalProperties`, `items`, `enum`,
`const`, `minItems`, `minLength` and local `$ref`s into `$defs`. A keyword outside the subset is
an error, so the schema cannot silently say more than is checked.
-/

namespace LeanRDF.Trust

open Lean

def supportedKeywords : List String :=
  ["$schema", "$id", "$defs", "$ref", "title", "description", "type", "properties", "required",
   "additionalProperties", "items", "enum", "const", "minItems", "minLength"]

def jsonType (j : Json) : String :=
  match j with
  | .null => "null" | .bool _ => "boolean" | .str _ => "string" | .arr _ => "array"
  | .obj _ => "object"
  | .num n => if n.exponent == 0 then "integer" else "number"

def typeMatches (want : String) (j : Json) : Bool :=
  let t := jsonType j
  t == want || (want == "number" && t == "integer")

def objFields (j : Json) : List (String × Json) :=
  match j with
  | .obj kvs => kvs.toList
  | _ => []

/-- The errors of `j` against `schema`, each with its JSON path. `root` resolves `$ref`. -/
partial def validate (root schema j : Json) (path : String := "$") : Array String := Id.run do
  let mut errs := #[]
  for (k, _) in objFields schema do
    unless supportedKeywords.contains k do
      errs := errs.push s!"{path}: schema keyword `{k}` is not supported"
  if let .ok (ref : String) := schema.getObjValAs? String "$ref" then
    let name := (ref.drop "#/$defs/".length).toString
    match (root.getObjVal? "$defs").bind (·.getObjVal? name) with
    | .ok s => errs := errs ++ validate root s j path
    | .error _ => errs := errs.push s!"{path}: unresolved $ref {ref}"
  if let .ok t := schema.getObjVal? "type" then
    let wants := match t with
      | .str s => [s]
      | .arr a => a.toList.filterMap fun x => (x.getStr?).toOption
      | _ => []
    unless wants.any (typeMatches · j) do
      errs := errs.push s!"{path}: expected {" or ".intercalate wants}, got {jsonType j}"
      return errs
  if let .ok (.arr vs) := schema.getObjVal? "enum" then
    unless vs.contains j do errs := errs.push s!"{path}: {j.compress} is not one of the enum"
  if let .ok v := schema.getObjVal? "const" then
    unless v == j do errs := errs.push s!"{path}: {j.compress} is not {v.compress}"
  if let .ok n := schema.getObjValAs? Nat "minLength" then
    if let .str s := j then
      if s.length < n then errs := errs.push s!"{path}: shorter than {n}"
  if let .arr xs := j then
    if let .ok n := schema.getObjValAs? Nat "minItems" then
      if xs.size < n then errs := errs.push s!"{path}: fewer than {n} items"
    if let .ok s := schema.getObjVal? "items" then
      for x in xs, i in [0:xs.size] do
        errs := errs ++ validate root s x s!"{path}[{i}]"
  if let .obj _ := j then
    if let .ok (.arr req) := schema.getObjVal? "required" then
      for r in req do
        if let .str k := r then
          if (j.getObjVal? k).toOption.isNone then errs := errs.push s!"{path}: missing `{k}`"
    let props := objFields ((schema.getObjVal? "properties").toOption.getD (Json.mkObj []))
    for (k, v) in objFields j do
      match props.lookup k with
      | some s => errs := errs ++ validate root s v s!"{path}.{k}"
      | none =>
        match schema.getObjVal? "additionalProperties" with
        | .ok (.bool false) => errs := errs.push s!"{path}: unexpected property `{k}`"
        | .ok (.bool true) | .error _ => pure ()
        | .ok s => errs := errs ++ validate root s v s!"{path}.{k}"
  return errs

end LeanRDF.Trust
