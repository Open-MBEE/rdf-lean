module
public import LeanRDFOwl

/-! A module can import the OWL package: the vocabulary unfolds and the soundness theorem
applies. The build fails if a file of the package stops being a module. -/

namespace OwlTests.Module

open LeanRDF LeanRDF.Owl

example : inverseOf = ⟨"http://www.w3.org/2002/07/owl#inverseOf"⟩ := rfl

example {g : Graph} {t : Triple} (h : Derives owlRules g t) : g.OWLEntails (Graph.singleton t) :=
  h.owl_sound

end OwlTests.Module
