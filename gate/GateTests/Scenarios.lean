import LeanRDFGate

/-! Scenarios of `write-gate`, checked at build time on the pure decision. The command-line
scenarios run in `GateTestsMain`. -/

namespace LeanRDF.Gate.Tests

open Cert Check Statements Shacl

private def exS (n : String) : String := "http://example.org/" ++ n
private def ex (n : String) : Term := .iri ⟨exS n⟩
private def hr (n : String) : Term := .iri ⟨"http://example.org/hr/" ++ n⟩
private def ty : Term := .iri ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#type"⟩
private def subClassOf : Term := .iri ⟨"http://www.w3.org/2000/01/rdf-schema#subClassOf"⟩
private def subPropertyOf : Term := .iri ⟨"http://www.w3.org/2000/01/rdf-schema#subPropertyOf"⟩
private def disjointWith : Term := .iri ⟨"http://www.w3.org/2002/07/owl#disjointWith"⟩
private def nt (src : String) : Graph := (NTriples.parse src).toOption.getD (Graph.ofList [])
private def ttl (src : String) : Graph := (Turtle.parse src).toOption.getD (Graph.ofList [])
private def shapesOf (src : String) : Schema := (readSchema (ttl src)).toOption.getD ⟨#[]⟩

/-- A record of the memory, live now. -/
private def mem (eid : Nat) (s p o : Term) : Record :=
  { eid, s := .term s, p := (match p with | .iri i => i | _ => ⟨""⟩), o := .term o, txAdded := 1 }

/-- The memory: lecturers are staff, and a role is a type. -/
private def store : List Record :=
  [mem 1 (ex "Lecturer") subClassOf (ex "Staff"), mem 2 (ex "role") subPropertyOf ty,
   mem 3 (ex "Cat") disjointWith (ex "Dog"), mem 4 (ex "tom") ty (ex "Dog")]

private def ageShapes : Schema := shapesOf "
@prefix sh: <http://www.w3.org/ns/shacl#> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
@prefix hr: <http://example.org/hr/> .
hr:AgeShape a sh:NodeShape ; sh:targetSubjectsOf hr:age ;
  sh:property [ sh:path hr:age ; sh:datatype xsd:integer ; sh:minInclusive 16 ] .
"

private def adaRole : Triple := ⟨ex "ada", ex "role", ex "Lecturer"⟩
private def adaStaff : Triple := ⟨ex "ada", ty, ex "Staff"⟩

/-- The certificate Elpi finds for `ex:ada rdf:type ex:Staff`, without its envelope. -/
private def adaProof : Certificate :=
  { nodes := [
      ⟨0, ⟨ex "role", subPropertyOf, ty⟩, "fact", []⟩,
      ⟨1, adaRole, "fact", []⟩,
      ⟨2, ⟨ex "ada", ty, ex "Lecturer"⟩, "rdfs7", [0, 1]⟩,
      ⟨3, ⟨ex "Lecturer", subClassOf, ex "Staff"⟩, "fact", []⟩,
      ⟨4, adaStaff, "rdfs9", [3, 2]⟩],
    goals := [4] }

/-- The certificate with a version-2 envelope bound to the post-state `post`. -/
private def withEnvelope (post : Graph) (c : Certificate) : Certificate :=
  match Envelope.build post (Graph.ofList [adaStaff]) "rdfs" Regime.rdfs.rules "rdfs"
      "checkQuery_sound" "leanrdf-check test" with
  | .ok e => { c with version := 2, envelope := some e }
  | .error _ => c

/-- The asserted post-state of the admitted write. -/
private def adaPost : Graph := Graph.ofList (storeTriples store ++ [adaRole])

private def adaCert : Certificate := withEnvelope adaPost adaProof

/-- A delta from N-Triples text and a manifest, the certificate given directly. -/
private def mkDelta (add remove : String) (man : Manifest) (c : Certificate) : Delta :=
  ((Delta.build (m := Except String) (nt add) (nt remove) man fun _ => .ok c)).toOption.getD default

private def adaAdd : String :=
  "<http://example.org/ada> <http://example.org/role> <http://example.org/Lecturer> .
<http://example.org/ada> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/Staff> .
"
private def adaManifest : Manifest := { derived := [{ triple := adaStaff, regime := .rdfs, cert := "cert-ada.json" }] }

private def adaInput : Input :=
  { store, delta := mkDelta adaAdd "" adaManifest adaCert, schema := ageShapes, tx := 9, firstEid := 40 }

/-! ## Delta format -/

-- @tg: verifies:: [[openspec:write-gate#Delta format#A delta with one derived triple is read]] {level: unit}
#guard
  let d := mkDelta (adaAdd ++ "<http://example.org/ada> <http://example.org/name> \"Ada\" .\n") "" adaManifest adaCert
  d.asserted.length == 2 && d.derived.length == 1 && d.remove.isEmpty

#guard (Manifest.parse "{\"derived\": [{\"triple\": \"<http://example.org/ada> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/Staff> .\", \"rules\": \"rdfs\", \"cert\": \"cert-ada.json\"}]}").toOption.map
  (·.derived.map (·.triple)) == some [adaStaff]

-- @tg: verifies:: [[openspec:write-gate#Delta format#A derived triple that is not added is an input error]] {level: unit}
#guard match checkManifest [adaRole] adaManifest with
  | .error e => e.startsWith "manifest: the derived triple <http://example.org/ada>"
  | .ok () => false

#guard (Manifest.parse "{\"derived\": [{\"triple\": \"<a> <b>\", \"rules\": \"rdfs\", \"cert\": \"c.json\"}]}").toOption.isNone

/-! ## Admission decision -/

-- @tg: verifies:: [[openspec:write-gate#Admission decision#A conforming, certified write is admitted]] {level: unit}
#guard (admit adaInput).toOption.isSome

-- @tg: verifies:: [[openspec:write-gate#Admission decision#A removal that breaks a derivation is rejected]] {level: unit}
#guard
  let rm := "<http://example.org/Lecturer> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <http://example.org/Staff> .\n"
  let i := { adaInput with delta := mkDelta adaAdd rm adaManifest adaCert }
  match admit i with
  | .error rej => rej.certificates.length == 1 && rej.certificates.all (fun (_, e) => (e.splitOn "node 3").length > 1) &&
      rej.exitCode == 2
  | .ok _ => false

-- @tg: verifies:: [[openspec:write-gate#Admission decision#A write against recursive shapes is admitted]] {level: unit}
#guard
  let staffShapes := shapesOf "
@prefix sh: <http://www.w3.org/ns/shacl#> .
@prefix ex: <http://example.org/> .
ex:StaffShape a sh:NodeShape ; sh:targetClass ex:Staff ;
  sh:property [ sh:path ex:reportsTo ; sh:node ex:StaffShape ] .
"
  -- a chain ada → bob → cy → bob that ends in a cycle; every member is staff
  let chain := "<http://example.org/ada> <http://example.org/reportsTo> <http://example.org/bob> .
<http://example.org/bob> <http://example.org/reportsTo> <http://example.org/cy> .
<http://example.org/cy> <http://example.org/reportsTo> <http://example.org/bob> .
<http://example.org/ada> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/Staff> .
<http://example.org/bob> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/Staff> .
<http://example.org/cy> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/Staff> .
"
  staffShapes.stratify?.isSome && staffShapes.size == 2 &&
  (admit { store, schema := staffShapes, tx := 9, firstEid := 40,
           delta := mkDelta chain "" {derived := []} adaProof }).toOption.isSome

/-! ## Rejection reports -/

private def kidInput : Input :=
  { store, schema := ageShapes, tx := 9, firstEid := 40,
    delta := mkDelta "<http://example.org/hr/kid> <http://example.org/hr/age> \"12\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n" "" {derived := []} adaProof }

-- @tg: verifies:: [[openspec:write-gate#Rejection reports#A shape violation is reported as a repair target]] {level: unit}
#guard match admit kidInput with
  | .error rej => match rej.shacl with
    | [r] => r.focus == hr "kid" && r.value == some (.lit (.typed "12" ⟨"http://www.w3.org/2001/XMLSchema#integer"⟩)) &&
        r.component.val == "http://www.w3.org/ns/shacl#MinInclusiveConstraintComponent" &&
        (r.path.map Path.toTurtle) == some "<http://example.org/hr/age>" && rej.exitCode == 1
    | _ => false
  | .ok _ => false

-- @tg: verifies:: [[openspec:write-gate#Rejection reports#An undetermined focus node rejects the write]] {level: unit}
#guard
  let selfNot := shapesOf "
@prefix sh: <http://www.w3.org/ns/shacl#> .
@prefix ex: <http://example.org/> .
ex:S sh:targetClass ex:Doc ; sh:not ex:S .
"
  match admit { store, schema := selfNot, tx := 9, firstEid := 40,
                delta := mkDelta "<http://example.org/d> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/Doc> .\n" "" {derived := []} adaProof } with
  | .error rej => rej.undetermined == [(ex "d", ex "S")] && rej.shacl.isEmpty && rej.exitCode == 1
  | .ok _ => false

-- @tg: verifies:: [[openspec:write-gate#Rejection reports#A forged derivation is rejected]] {level: unit}
#guard
  let forged := { adaCert with nodes := adaCert.nodes.map fun n =>
    if n.id == 3 then { n with conclusion := ⟨ex "Lecturer", subClassOf, ex "Boss"⟩ } else n }
  match admit { adaInput with delta := mkDelta adaAdd "" adaManifest forged } with
  | .error rej => rej.certificates.length == 1 && rej.exitCode == 2
  | .ok _ => false

-- A certificate without an envelope is not enough.
#guard match admit { adaInput with delta := mkDelta adaAdd "" adaManifest adaProof } with
  | .error rej => rej.certificates.any (fun (_, e) => (e.splitOn "envelope").length > 1)
  | .ok _ => false

/-! ## Consistency policy -/

/-- The clash Elpi finds when Tom, a dog, is said to be a cat. -/
private def tomClash : Certificate :=
  { nodes := [
      ⟨0, ⟨ex "Cat", disjointWith, ex "Dog"⟩, "fact", []⟩,
      ⟨1, ⟨ex "tom", ty, ex "Cat"⟩, "fact", []⟩,
      ⟨2, ⟨ex "tom", ty, ex "Dog"⟩, "fact", []⟩],
    goals := [], clash := some { rule := "cax-dw", premises := [0, 1, 2] } }

private def tomInput : Input :=
  { store, schema := ageShapes, tx := 9, firstEid := 40, clashes := [(.owl, tomClash)],
    delta := mkDelta "<http://example.org/tom> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/Cat> .\n" "" {derived := []} adaProof }

-- @tg: verifies:: [[openspec:write-gate#Consistency policy#An inconsistent write is rejected]] {level: unit}
#guard match admit tomInput with
  | .error rej => rej.clashes.map (·.2) == ["cax-dw"] && rej.exitCode == 4
  | .ok _ => false

-- The same clash certificate is not accepted before the write.
#guard (admit { tomInput with delta := mkDelta "" "" {derived := []} adaProof }).toOption.isSome

-- @tg: verifies:: [[openspec:write-gate#Consistency policy#Require-model without a model]] {level: unit}
#guard match admit { adaInput with policy := .requireModel } with
  | .error rej => rej.model == some .missing && rej.exitCode == 1 && rej.shacl.isEmpty &&
      rej.certificates.isEmpty
  | .ok _ => false

/-! ## Record emission -/

-- @tg: verifies:: [[openspec:write-gate#Record emission#Emitted records carry provenance]] {level: unit}
#guard match admit adaInput with
  | .ok rs =>
    rs.map (·.eid) == [40, 41, 42] && rs.all (·.txAdded == 9) &&
    (rs.find? (·.eid == 40)).any (recordTriple? · == some adaRole) &&
    (rs.find? (·.eid == 41)).any (recordTriple? · == some adaStaff) &&
    (rs.find? (·.eid == 42)).any fun r => r.s == .eid 41 && r.p == certifiedBy &&
      r.o == .term (.lit (.typed (certDigest adaCert) Vocab.xsd.string)) &&
      (certDigest adaCert).startsWith "sha256:"
  | .error _ => false

-- A removal retracts the matching record in the write's transaction.
#guard match emitRecords store (mkDelta "" "<http://example.org/tom> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/Dog> .\n" {derived := []} adaProof) 9 40 with
  | .ok [r] => r.eid == 4 && r.txRetracted == some 9
  | _ => false

-- A removal that no live record holds is an input error.
#guard unmatchedRemovals store [⟨ex "tom", ty, ex "Cat"⟩] == [⟨ex "tom", ty, ex "Cat"⟩]

-- An eid already in the store is refused.
#guard match emitRecords store (mkDelta adaAdd "" adaManifest adaCert) 9 3 with
  | .error es => es == ["eid 3 is already in the store"]
  | .ok _ => false

-- A record that breaks well-formedness is refused: a reserved statement IRI.
#guard match emitRecords store (mkDelta "<urn:tiramemsu:stmt:7> <http://example.org/p> <http://example.org/o> .\n" "" {derived := []} adaProof) 9 40 with
  | .error es => es == ["record 40: reserved-iri"]
  | .ok _ => false

end LeanRDF.Gate.Tests
