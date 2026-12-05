import LeanRDF

/-! Scenarios of `datasets › Skolemization`. -/

namespace LeanRDF.Tests.Skolem

private def base : String := "http://example.org"
private def ex (n : String) : Term := .iri ⟨"http://example.org/" ++ n⟩
private def b (l : String) : Term := .bnode ⟨l⟩
private def sk (l : String) : Term := .iri ⟨"http://example.org/.well-known/genid/" ++ l⟩
private def reifies : Term := .iri LeanRDF.Vocab.rdf.reifies

private def d : Dataset := Dataset.ofList
  [⟨b "a", ex "p", b "b", some (b "g")⟩, ⟨ex "r", reifies, .triple (b "a") (ex "p") (ex "o"), none⟩]

private def dSk : Dataset := Dataset.ofList
  [⟨sk "a", ex "p", sk "b", some (sk "g")⟩,
   ⟨ex "r", reifies, .triple (sk "a") (ex "p") (ex "o"), none⟩]

-- @tg: verifies:: [[openspec:datasets#Skolemization#Blank nodes become well-known IRIs]] {level: unit}
#guard (d.skolemize base).toList == dSk.toList &&
  ((d.skolemize base).unskolemize base).toList == d.toList &&
  ((Graph.ofList [⟨b "a", ex "p", b "b"⟩]).skolemize base).toList ==
    [(⟨sk "a", ex "p", sk "b"⟩ : Triple)]

-- @tg: verifies:: [[openspec:datasets#Skolemization#Skolemization is reversible]] {level: unit}
theorem reversible (base : String) (d : Dataset) (h : d.SkolemFree base) (q : Quad) :
    q ∈ (d.skolemize base).unskolemize base ↔ q ∈ d := Dataset.mem_unskolemize_skolemize h

-- @tg: verifies:: [[openspec:datasets#Skolemization#An existing skolem IRI is not preserved]] {level: unit}
example : ((sk "x").skolemize base).unskolemize base = b "x" ∧ ¬ (sk "x").SkolemFree base := by
  decide

-- @tg: verifies:: [[openspec:datasets#Skolemization#A predicate is not unskolemized]] {level: unit}
example : (⟨ex "s", sk "p", sk "o", none⟩ : Quad).unskolemize base = ⟨ex "s", sk "p", b "o", none⟩ ∧
    (Term.triple (sk "s") (sk "p") (sk "o")).unskolemize base = .triple (b "s") (sk "p") (b "o") := by
  decide

-- @tg: verifies:: [[openspec:datasets#Skolemization#Skolemized data is ground]] {level: unit}
theorem ground (base : String) (d : Dataset) : (d.skolemize base).Ground :=
  Dataset.ground_skolemize base d

/-- info: 'LeanRDF.Tests.Skolem.reversible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reversible

/-- info: 'LeanRDF.Tests.Skolem.ground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ground

end LeanRDF.Tests.Skolem
