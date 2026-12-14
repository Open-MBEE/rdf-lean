import LeanRDFCheck

/-! Scenarios of `certificate-check#Regimes` and `#Regime checker soundness`, checked at build
time. -/

namespace LeanRDF.Check.Tests

open Cert

-- @tg: verifies:: [[openspec:certificate-check#Regimes#Regime names round-trip]] {level: unit}
#guard Regime.all.all fun r => Regime.ofName? r.name == some r
#guard Regime.ofName? "RDFS" == none
#guard Regime.ofName? "owl2" == none

-- @tg: verifies:: [[openspec:certificate-check#Regimes#Each regime names its theorem]] {level: unit}
#guard Regime.all.map Regime.theoremName ==
  ["checkQuery_sound_simple", "checkQuery_sound_rdf", "checkQuery_sound",
   "Derives.owlFor_sound_graph", "Derives.elFor_sound_graph"]

private def ex (s : String) : Term := .iri ⟨"http://example.org/" ++ s⟩
private def nt (src : String) : Graph := (NTriples.parse src).toOption.getD (Graph.ofList [])

/-- The pets data and query of `leanrdf-demo`, and the certificate it writes for them. -/
private def pets : Graph := nt "
<http://example.org/Dog> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <http://example.org/Mammal> .
<http://example.org/hasPet> <http://www.w3.org/2000/01/rdf-schema#domain> <http://example.org/Person> .
<http://example.org/hasDog> <http://www.w3.org/2000/01/rdf-schema#subPropertyOf> <http://example.org/hasPet> .
<http://example.org/hasDog> <http://www.w3.org/2000/01/rdf-schema#range> <http://example.org/Dog> .
<http://example.org/alice> <http://example.org/hasDog> <http://example.org/rex> .
"
private def petsQuery : Graph := nt "
_:pet <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/Mammal> .
"
private def ty : Term := .iri ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#type"⟩
private def petsCert : Certificate :=
  { nodes := [
      ⟨0, ⟨ex "hasDog", .iri ⟨"http://www.w3.org/2000/01/rdf-schema#range"⟩, ex "Dog"⟩, "fact", []⟩,
      ⟨1, ⟨ex "alice", ex "hasDog", ex "rex"⟩, "fact", []⟩,
      ⟨2, ⟨ex "rex", ty, ex "Dog"⟩, "rdfs3", [0, 1]⟩,
      ⟨3, ⟨ex "Dog", .iri ⟨"http://www.w3.org/2000/01/rdf-schema#subClassOf"⟩, ex "Mammal"⟩, "fact", []⟩,
      ⟨4, ⟨ex "rex", ty, ex "Mammal"⟩, "rdfs9", [3, 2]⟩],
    goals := [4], mapping := [(⟨"pet"⟩, ex "rex")] }

-- @tg: verifies:: [[openspec:certificate-check#Regime checker soundness#An accepted RDFS certificate gives RDFS entailment]] {level: unit}
theorem pets_rdfs : pets.RDFSEntails petsQuery :=
  -- native: parsed-data
  checkRegimeB_sound (r := .rdfs) (c := petsCert) (by native_decide)

private def owlData : Graph := nt "
<http://example.org/partOf> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/2002/07/owl#TransitiveProperty> .
<http://example.org/a> <http://example.org/partOf> <http://example.org/b> .
<http://example.org/b> <http://example.org/partOf> <http://example.org/c> .
"
private def owlQuery : Graph := nt "
<http://example.org/a> <http://example.org/partOf> <http://example.org/c> .
"
private def owlCert : Certificate :=
  { nodes := [
      ⟨0, ⟨ex "partOf", ty, .iri ⟨"http://www.w3.org/2002/07/owl#TransitiveProperty"⟩⟩, "fact", []⟩,
      ⟨1, ⟨ex "a", ex "partOf", ex "b"⟩, "fact", []⟩,
      ⟨2, ⟨ex "b", ex "partOf", ex "c"⟩, "fact", []⟩,
      ⟨3, ⟨ex "a", ex "partOf", ex "c"⟩, "prp-trp", [0, 1, 2]⟩],
    goals := [3] }

-- @tg: verifies:: [[openspec:certificate-check#Regime checker soundness#An accepted OWL certificate gives OWL entailment]] {level: unit}
theorem partOf_owl : owlData.OWLEntails owlQuery :=
  -- native: parsed-data
  checkRegimeB_sound (r := .owl) (c := owlCert) (by native_decide)

-- @tg: verifies:: [[openspec:certificate-check#Regime checker soundness#A certificate is checked only under its regime]] {level: unit}
private def errorOf : Except String Unit → String
  | .error e => e
  | .ok () => ""

#guard errorOf (checkRegime .simple pets petsQuery petsCert) == "node 2: unknown rule rdfs3"
#guard errorOf (checkRegime .rdfs owlData owlQuery owlCert) == "node 3: unknown rule prp-trp"

-- @tg: verifies:: [[openspec:certificate-check#Regime checker soundness#The regime theorem is axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Check.checkRegime_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkRegime_sound

-- @tg: verifies:: [[openspec:kernel-check#Kernel checker soundness#Kernel soundness theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Check.checkRegimeK_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkRegimeK_sound

/-! ## List rules -/

private def rdfI (n : String) : Term := .iri ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#" ++ n⟩
private def owlI (n : String) : Term := .iri ⟨"http://www.w3.org/2002/07/owl#" ++ n⟩
private def T (s p o : Term) : Triple := ⟨s, p, o⟩

/-- The list `ns` with members `ms`, node by node. -/
private def listTriples : List Term → List Term → List Triple
  | n :: ns, e :: es => T n (rdfI "first") e :: T n (rdfI "rest") (ns.head?.getD (rdfI "nil")) ::
      listTriples ns es
  | _, _ => []

/-- `ex:Q owl:intersectionOf (ex:A ex:B ex:C ex:D)`. -/
private def quad : Graph := Graph.ofList ([T (ex "Q") (owlI "intersectionOf") (ex "q1")] ++
  listTriples [ex "q1", ex "q2", ex "q3", ex "q4"] [ex "A", ex "B", ex "C", ex "D"])

-- @tg: verifies:: [[openspec:certificate-check#Regimes#Only OWL rule lists depend on the data]] {level: unit}
#guard [Regime.simple, .rdf, .rdfs].all (fun r => (r.rulesFor quad).map (·.name) == r.rules.map (·.name)) &&
  (Regime.owl.rulesFor quad).any (·.name == "cls-int1-4") &&
  (Regime.el.rulesFor quad).any (·.name == "el-int-i-4") &&
  !(Regime.owl.rules.any (·.name == "cls-int1-4"))

/-- `ex:Pet owl:unionOf (ex:Cat ex:Dog ex:Fish)` and `ex:tom a ex:Dog`. -/
private def unionFacts : List Triple :=
  [T (ex "Pet") (owlI "unionOf") (ex "u1")] ++
  listTriples [ex "u1", ex "u2", ex "u3"] [ex "Cat", ex "Dog", ex "Fish"] ++ [T (ex "tom") ty (ex "Dog")]
private def unionData : Graph := Graph.ofList unionFacts
private def unionQuery : Graph := Graph.ofList [T (ex "tom") ty (ex "Pet")]
private def unionCert : Certificate :=
  { nodes := (unionFacts.zip (List.range unionFacts.length)).map (fun (t, i) => ⟨i, t, "fact", []⟩) ++
      [⟨unionFacts.length, T (ex "tom") ty (ex "Pet"), "cls-uni-3-2", List.range unionFacts.length⟩],
    goals := [unionFacts.length] }

-- @tg: verifies:: [[openspec:certificate-check#Regime checker soundness#An accepted list-rule certificate gives OWL entailment]] {level: unit}
theorem tom_pet_owl : unionData.OWLEntails unionQuery :=
  -- native: hash-index
  checkRegimeB_sound (r := .owl) (c := unionCert) (by native_decide)

#guard errorOf (checkRegime .rdfs unionData unionQuery unionCert) == "node 8: unknown rule cls-uni-3-2"

-- @tg: verifies:: [[openspec:certificate-check#Rules digest of a rule system#RDFS digests do not change]] {level: unit}
#guard [Regime.simple, .rdf, .rdfs].all fun r => r.digest == rulesDigest r.rules

-- @tg: verifies:: [[openspec:certificate-check#Rules digest of a rule system#A template change changes the digest]] {level: unit}
/- A test copy of the `owl` rule system with one pattern of `cls-uni` changed, and one with the
pair cap changed: both digests differ from `Regime.digest .owl`. -/
#guard
  let t := Regime.owl.templates
  let changed := t.map fun u => if u.name == "cls-uni" then
    { u with head := { u.head with p := .const (.iri ⟨"http://example.org/type"⟩) } } else u
  rulesDigestWith Regime.owl.rules changed Regime.owl.caps != Regime.owl.digest &&
  rulesDigestWith Regime.owl.rules t { Regime.owl.caps with maxPair := 17 } != Regime.owl.digest &&
  rulesDigestWith Regime.owl.rules t Regime.owl.caps == Regime.owl.digest &&
  Regime.owl.digest != rulesDigest Regime.owl.rules && Regime.el.digest != Regime.owl.digest

-- The regime theorems over recognized datatypes (`--datatypes`) are axiom-clean too.
/-- info: 'LeanRDF.Check.checkRegimeOver_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkRegimeOver_sound
/-- info: 'LeanRDF.Check.checkRegimeClashOver_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkRegimeClashOver_sound

-- Datatype lists are read in any order and written in `DType` order.
#guard (parseDatatypes "xsd:decimal, xsd:integer").toOption == some [.integer, .decimal]
#guard (parseDatatypes "http://www.w3.org/2001/XMLSchema#integer").toOption == some [.integer]
#guard (parseDatatypes "xsd:double").toOption.isNone && (parseDatatypes "").toOption.isNone
#guard Regime.overName .rdfs [.integer, .decimal] == "rdfs+xsd:integer,xsd:decimal"

end LeanRDF.Check.Tests
