module
public import LeanRDFOwl.Vocab

@[expose] public section

/-!
# Sequences

OWL 2 RDF-Based Semantics §3.3: a node denotes the sequence `c₁ … cₙ` when `rdf:first` gives
`c₁` and `rdf:rest` leads to a node denoting `c₂ … cₙ`, down to `rdf:nil`.
-/

namespace LeanRDF.Owl

open Vocab

/-- `l` denotes the sequence `cs` through `IEXT(rdf:first)` and `IEXT(rdf:rest)`. -/
def ListOf (I : SimpleInterp) : I.Dom → List I.Dom → Prop
  | l, [] => l = I.IS rdf.nil
  | l, c :: cs => I.IEXT (I.IS rdf.first) l c ∧ ∃ l', I.IEXT (I.IS rdf.rest) l l' ∧ ListOf I l' cs

theorem listOf_two {I : SimpleInterp} {l a l2 b : I.Dom} (h1 : I.IEXT (I.IS rdf.first) l a)
    (h2 : I.IEXT (I.IS rdf.rest) l l2) (h3 : I.IEXT (I.IS rdf.first) l2 b)
    (h4 : I.IEXT (I.IS rdf.rest) l2 (I.IS rdf.nil)) : ListOf I l [a, b] :=
  ⟨h1, l2, h2, h3, _, h4, rfl⟩

theorem listOf_three {I : SimpleInterp} {l a l2 b l3 d : I.Dom} (h1 : I.IEXT (I.IS rdf.first) l a)
    (h2 : I.IEXT (I.IS rdf.rest) l l2) (h3 : I.IEXT (I.IS rdf.first) l2 b)
    (h4 : I.IEXT (I.IS rdf.rest) l2 l3) (h5 : I.IEXT (I.IS rdf.first) l3 d)
    (h6 : I.IEXT (I.IS rdf.rest) l3 (I.IS rdf.nil)) : ListOf I l [a, b, d] :=
  ⟨h1, l2, h2, h3, l3, h4, h5, _, h6, rfl⟩

/-- `x` and `y` are joined by the chain of properties `ps`: `x = y` for the empty chain, and a step
along the first property followed by the rest of the chain otherwise. -/
def Chain (I : SimpleInterp) : List I.Dom → I.Dom → I.Dom → Prop
  | [], x, y => x = y
  | q :: qs, x, y => ∃ z, I.IEXT q x z ∧ Chain I qs z y

end LeanRDF.Owl
