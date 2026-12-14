import LeanRDFOwl

/-! Scenarios of `owl-rl#Full OWL conditions` and `#Full conditions imply the rule conditions`.
The non-vacuity model is in `OwlTests/FullModel.lean`. -/

namespace LeanRDF.Owl.Tests.Full

open Vocab Full

variable {I : DInterp}

-- @tg: verifies:: [[openspec:owl-rl#Full OWL conditions#Domains are extensional]] {level: unit}
example (h : I.IsOWLFull) (p c : I.Dom) (hp : I.IP p) (hc : I.IC c)
    (hs : ∀ x y, I.IEXT p x y → I.InClass x c) : I.IEXT (I.IS rdfs.domain) p c :=
  h.domain_of hp hc hs

-- @tg: verifies:: [[openspec:owl-rl#Full OWL conditions#Exact cardinality]] {level: unit}
example (h : I.IsOWLFull) (r p n x : I.Dom) (hn : I.IL (nni 2) = some n)
    (hc : I.IEXT (I.IS cardinality) r n) (ho : I.IEXT (I.IS onProperty) r p)
    (hx : I.InClass x r) : AtMost I.toSimpleInterp p x 2 ∧ AtLeast I.toSimpleInterp p x 2 :=
  h.cardinality_eq hn hc ho hx

-- @tg: verifies:: [[openspec:owl-rl#Full OWL conditions#Union members are classes]] {level: unit}
example (h : I.IsOWLFull) (z l : I.Dom) (cs : List I.Dom) (hl : ListOf I.toSimpleInterp l cs)
    (hu : I.IEXT (I.IS unionOf) z l) : I.IC z ∧ ∀ c ∈ cs, I.IC c :=
  h.unionOf_classes hl hu

-- @tg: verifies:: [[openspec:owl-rl#Full OWL conditions#Cardinality literals are distinct]] {level: unit}
example (h : I.IsOWLFull) : ∃ n n', I.IL (nni 2) = some n ∧ I.IL (nni 3) = some n' ∧ n ≠ n' :=
  h.nni_ne (by decide)

-- @tg: verifies:: [[openspec:owl-rl#Full OWL conditions#Enumerations are exact]] {level: unit}
example (h : I.IsOWLFull) (c l y : I.Dom) (ys : List I.Dom) (hl : ListOf I.toSimpleInterp l ys)
    (ho : I.IEXT (I.IS oneOf) c l) : I.InClass y c ↔ y ∈ ys :=
  h.oneOf_iff hl ho y

-- @tg: verifies:: [[openspec:owl-rl#Full conditions imply the rule conditions#The implication is a theorem]] {level: unit}
example : I.IsRDFS → OWLCondsFull I.toSimpleInterp → OWLConds I.toSimpleInterp :=
  OWLCondsFull.toOWLConds

-- @tg: verifies:: [[openspec:owl-rl#Full conditions imply the rule conditions#Rule soundness lifts to the full conditions]] {level: unit}
example {g : Graph} {t : Triple} (h : Derives owlRules g t) : g.OWLFullEntails (Graph.singleton t) :=
  h.owl_sound.toFull

end LeanRDF.Owl.Tests.Full
