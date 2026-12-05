module
public import LeanRDFOwl

/-! A module can import the OWL package: the vocabulary unfolds and the soundness theorem
applies, and a rule and the rule sets unfold. The build fails if a file of the package stops being a module. -/

namespace OwlTests.Module

open LeanRDF LeanRDF.Owl

example : inverseOf = ⟨"http://www.w3.org/2002/07/owl#inverseOf"⟩ := rfl

example {g : Graph} {t : Triple} (h : Derives owlRules g t) : g.OWLEntails (Graph.singleton t) :=
  h.owl_sound

-- @tg: implements:: [[decisions#Core, OWL and SHACL libraries are Lean modules]]
example : prpSpo2Two ∈ owlRules := by simp [owlRules, owlRLRules, owlRLDerivationRules]

example : prpSpo2Two.body.length = 7 ∧ prpSpo2Two.name = "prp-spo2-2" := ⟨rfl, rfl⟩

example : elIntE1 ∈ owlELRules := by simp [owlELRules, elRules]

example : elIntE1.body.length = 6 ∧ elIntE1.name = "el-int-e1" := ⟨rfl, rfl⟩

example : elEx.body.length = 6 ∧ elIntI3.body.length = 10 := ⟨rfl, rfl⟩

example : eqDiff1 ∈ owlClashRules := by simp [owlClashRules]

example : eqDiff1.body.length = 2 ∧ eqDiff1.name = "eq-diff1" := ⟨rfl, rfl⟩

end OwlTests.Module
