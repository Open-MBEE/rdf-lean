module
public import LeanRDF

/-! A module can import the library: the vocabulary and the rule sets unfold, and the graph API
is usable through its theorems. The build fails if a file of the library stops being a module. -/

namespace Tests.Module

open LeanRDF LeanRDF.Vocab

example : rdf.type = ⟨"http://www.w3.org/1999/02/22-rdf-syntax-ns#type"⟩ := rfl

example : RDFS.rdfsBasicRules.length = 6 := rfl

example (t : Triple) : t ∈ Graph.singleton t := Graph.mem_singleton.2 rfl

example {g q : Graph} {c : Cert.Certificate} (h : Cert.checkQuery RDFS.rdfsRules g q c = .ok ()) :
    g.RDFSEntails q := Cert.checkQuery_sound h

end Tests.Module
