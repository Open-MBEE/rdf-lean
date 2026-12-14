import LeanRDFCheck

/-! Scenarios of `certificate-check#Full OWL entailment from OWL verdicts`: the OWL verdicts lift
to the full OWL 2 RDF-Based conditions. -/

namespace LeanRDF.Check.Tests.Full

open Cert

private def ex (s : String) : Term := .iri ⟨"http://example.org/" ++ s⟩
private def ty : Term := .iri ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#type"⟩
private def T (s p o : Term) : Triple := ⟨s, p, o⟩

private def owlData : Graph := Graph.ofList
  [T (ex "partOf") ty (.iri ⟨"http://www.w3.org/2002/07/owl#TransitiveProperty"⟩),
   T (ex "a") (ex "partOf") (ex "b"), T (ex "b") (ex "partOf") (ex "c")]
private def owlQuery : Graph := Graph.ofList [T (ex "a") (ex "partOf") (ex "c")]
private def owlCert : Certificate :=
  { nodes := [
      ⟨0, T (ex "partOf") ty (.iri ⟨"http://www.w3.org/2002/07/owl#TransitiveProperty"⟩), "fact", []⟩,
      ⟨1, T (ex "a") (ex "partOf") (ex "b"), "fact", []⟩,
      ⟨2, T (ex "b") (ex "partOf") (ex "c"), "fact", []⟩,
      ⟨3, T (ex "a") (ex "partOf") (ex "c"), "prp-trp", [0, 1, 2]⟩],
    goals := [3] }

private theorem owlCert_ok : checkRegime .owl owlData owlQuery owlCert = .ok () := by
  -- native: hash-index
  have h : checkRegimeB .owl owlData owlQuery owlCert = true := by native_decide
  unfold checkRegimeB at h
  cases hc : checkRegime .owl owlData owlQuery owlCert with
  | ok u => rfl
  | error e => rw [hc] at h; simp [Except.toBool] at h

-- @tg: verifies:: [[openspec:certificate-check#Full OWL entailment from OWL verdicts#An OWL certificate gives full-condition entailment]] {level: unit}
theorem partOf_owl_full : owlData.OWLFullEntails owlQuery :=
  checkRegime_owl_full (.inl rfl) owlCert_ok

/-- The cat and the dog: a kitten is a cat, cats and dogs are disjoint, and `ex:tom` is both a
kitten and a dog. -/
private def cats : Graph := Graph.ofList
  [T (ex "Cat") (.iri ⟨"http://www.w3.org/2002/07/owl#disjointWith"⟩) (ex "Dog"),
   T (ex "Kitten") (.iri ⟨"http://www.w3.org/2000/01/rdf-schema#subClassOf"⟩) (ex "Cat"),
   T (ex "tom") ty (ex "Dog"), T (ex "tom") ty (ex "Kitten")]
private def catsCert : Certificate :=
  { version := 2,
    nodes := [
      ⟨0, T (ex "Cat") (.iri ⟨"http://www.w3.org/2002/07/owl#disjointWith"⟩) (ex "Dog"), "fact", []⟩,
      ⟨1, T (ex "Kitten") (.iri ⟨"http://www.w3.org/2000/01/rdf-schema#subClassOf"⟩) (ex "Cat"), "fact", []⟩,
      ⟨2, T (ex "tom") ty (ex "Dog"), "fact", []⟩,
      ⟨3, T (ex "tom") ty (ex "Kitten"), "fact", []⟩,
      ⟨4, T (ex "tom") ty (ex "Cat"), "rdfs9", [1, 3]⟩],
    goals := [],
    clash := some ⟨"cax-dw", [0, 4, 2]⟩ }

-- @tg: verifies:: [[openspec:certificate-check#Full OWL entailment from OWL verdicts#An OWL clash gives full-condition inconsistency]] {level: unit}
theorem cats_full_unsat : ¬ ∃ I : DInterp, I.IsOWLFull ∧ I.Satisfies cats :=
  checkRegimeClash_owl_full (r := .owl) (c := catsCert) (.inl rfl)
    -- native: hash-index
    (checkClashB_ok (rules := Owl.owlRulesFor cats) (clashes := Owl.owlClashRulesFor cats) (by native_decide))

-- @tg: verifies:: [[openspec:certificate-check#Full OWL entailment from OWL verdicts#The lifted theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Check.checkRegime_owl_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkRegime_owl_full
/-- info: 'LeanRDF.Check.checkRegimeClash_owl_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkRegimeClash_owl_full

end LeanRDF.Check.Tests.Full
