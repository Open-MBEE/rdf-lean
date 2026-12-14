import LeanRDF

/-! Scenarios of `certificates#Checking modulo values` and `inconsistency#Ill-typed literal
clashes`: certificates checked over recognized datatypes, checked at build time. -/

namespace LeanRDF.Tests.CertDatatypes

open Vocab LeanRDF.Cert RDFS Xsd

private def ex (n : String) : Term := .iri ⟨"http://example.org/" ++ n⟩
private def T (s p o : Term) : Triple := ⟨s, p, o⟩
private def int (lex : String) : Term := .lit (.typed lex DType.integer.iri)
private def errorOf : Except String Unit → String
  | .error e => e
  | .ok () => ""

/-! ## Checking modulo values -/

private def g042 : Graph := Graph.ofList [T (ex "a") (ex "age") (int "042")]
private def q42 : Graph := Graph.ofList [T (ex "a") (ex "age") (int "42")]
private def c42 : Certificate :=
  { nodes := [⟨0, T (ex "a") (ex "age") (int "42"), "fact", []⟩], goals := [0] }

-- @tg: verifies:: [[openspec:certificates#Checking modulo values#Different lexical forms of one value]] {level: unit}
#guard checkQueryOverB [.integer] simpleRules g042 q42 c42
theorem age_42 : g042.DEntailsOver [.integer] q42 :=
  -- native: guard
  checkQueryOver_sound_d (c := c42) wf (checkQueryOverB_ok (by native_decide))
where
  wf : ∀ t ∈ q42, t.WellFormed := fun t ht => by
    rw [q42, Graph.mem_ofList, List.mem_singleton] at ht
    subst ht; decide

-- @tg: verifies:: [[openspec:certificates#Checking modulo values#Without the datatype the forms differ]] {level: unit}
#guard errorOf (checkQuery simpleRules g042 q42 c42) == "node 0: not a fact of the graph"
#guard !checkQueryOverB [] simpleRules g042 q42 c42
#guard !checkQueryOverB [.decimal] simpleRules g042 q42 c42

-- @tg: verifies:: [[openspec:certificates#Checking modulo values#Value checking theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Cert.checkQueryOver_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkQueryOver_sound
/-- info: 'LeanRDF.Cert.checkQueryOver_sound_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkQueryOver_sound_rdf
/-- info: 'LeanRDF.Cert.checkQueryOver_sound_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkQueryOver_sound_d

/-! ## Ill-typed literal clashes -/

private def tt (l : Term) : Term := .triple (ex "a") (ex "b") l
private def malformed : Graph := Graph.ofList [T (ex "a1") (ex "p1") (tt (int "c"))]
private def wellTyped : Graph := Graph.ofList [T (ex "a1") (ex "p1") (tt (int "1"))]
private def clashO (l : Term) : Certificate :=
  { nodes := [⟨0, T (ex "a1") (ex "p1") (tt l), "fact", []⟩], goals := [], clash := some ⟨"d-clash-o", [0]⟩ }

-- @tg: verifies:: [[openspec:inconsistency#Ill-typed literal clashes#An ill-typed integer in a triple term clashes]] {level: unit}
#guard checkClashB (rdfRulesOver [.integer]) (dClashRulesOver [.integer]) malformed (clashO (int "c"))
theorem malformed_unsat : ¬ ∃ I : XsdInterp [.integer], I.IsRDF ∧ I.Satisfies malformed :=
  -- native: guard
  checkClash_sound_over_rdf (c := clashO (int "c")) (checkClashB_ok (by native_decide))
-- the same certificate under D and under RDFS over `[integer]`
#guard checkClashB simpleRules (dClashRulesOver [.integer]) malformed (clashO (int "c"))
#guard checkClashB (rdfsRulesOver [.integer]) (rdfsClashRules ++ dClashRulesOver [.integer]) malformed
  (clashO (int "c"))
theorem malformed_unsat_d : ¬ ∃ I : XsdInterp [.integer], I.Satisfies malformed :=
  -- native: guard
  checkClash_sound_over_d (c := clashO (int "c")) (checkClashB_ok (by native_decide))

-- @tg: verifies:: [[openspec:inconsistency#Ill-typed literal clashes#A well-typed integer does not clash]] {level: unit}
#guard errorOf (checkClash (rdfRulesOver [.integer]) (dClashRulesOver [.integer]) wellTyped (clashO (int "1"))) ==
  "clash: a guard of d-clash-o fails"
-- without `xsd:integer`, "c"^^xsd:integer is not recognized and does not clash
#guard errorOf (checkClash rdfRules (dClashRulesOver []) malformed (clashO (int "c"))) ==
  "clash: a guard of d-clash-o fails"

-- @tg: verifies:: [[openspec:inconsistency#Ill-typed literal clashes#Datatype clash theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Cert.checkClash_sound_over_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkClash_sound_over_d
/-- info: 'LeanRDF.Cert.checkClash_sound_over_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkClash_sound_over_rdf
/-- info: 'LeanRDF.Cert.checkClash_sound_over_rdfs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkClash_sound_over_rdfs

end LeanRDF.Tests.CertDatatypes
