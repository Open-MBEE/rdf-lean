module
public import LeanRDFOwl.Lists

@[expose] public section

/-!
# OWL conditions

The conditions of the OWL 2 RDF-Based Semantics (W3C Recommendation, 2012, §5) that the OWL 2 RL
rules need, on top of the RDFS conditions. Where the specification states an "iff", only the
directions the rules use are included; every field is a consequence of the full semantics, so
admitting more interpretations can only make entailment harder: rules proven sound here are sound
for full OWL 2 RDF-Based entailment.
-- SIMPLIFICATION: [[simplifications#A subset of the OWL 2 RDF-Based conditions]]
-/

namespace LeanRDF.Owl

open Vocab SimpleInterp

/-- The OWL conditions of the 0.7.0 rules (with the `owl:allValuesFrom` correction of
`complete-owl-conditions`): every field of `OWLConds` except the seven list conditions that
`add-list-rule-expansion` adds. `OWLConds.ofNoLists` builds an `OWLConds` from one. -/
structure OWLConds.Base (I : SimpleInterp) : Prop where
  /-- RDF 1.1 Semantics §8.1: `IP` is the class extension of `rdf:Property`. -/
  IP_iff : ∀ x, I.IP x ↔ I.InClass x (I.IS rdf.Property)
  /-- §5.2: `ICEXT(I(owl:Thing)) = IR`. -/
  thing : ∀ x, I.IR x → I.InClass x (I.IS Thing)
  /-- §5.2: `ICEXT(I(owl:Nothing)) = ∅`. -/
  nothing : ∀ x, ¬ I.InClass x (I.IS Nothing)
  /-- §5.9: `⟨x, y⟩ ∈ IEXT(I(owl:sameAs))` iff `x = y` (for resources). -/
  sameAs : ∀ x y, I.IEXT (I.IS sameAs) x y ↔ x = y ∧ I.IR x
  /-- §5.8: `⟨c, d⟩ ∈ IEXT(I(rdfs:subClassOf))` if `c, d ∈ IC` and `ICEXT(c) ⊆ ICEXT(d)`. -/
  subClass_of : ∀ c d, I.IC c → I.IC d → (∀ x, I.InClass x c → I.InClass x d) → I.SubClass c d
  /-- §5.8 (domains are "iff"): a domain extends along `rdfs:subClassOf`. -/
  domain_sub : ∀ p c d, I.IEXT (I.IS rdfs.domain) p c → I.SubClass c d → I.IEXT (I.IS rdfs.domain) p d
  /-- §5.8: a domain is inherited by subproperties. -/
  domain_subProp : ∀ p q c, I.IEXT (I.IS rdfs.domain) q c → I.SubProp p q → I.IEXT (I.IS rdfs.domain) p c
  /-- §5.8 (ranges are "iff"): a range extends along `rdfs:subClassOf`. -/
  range_sub : ∀ p c d, I.IEXT (I.IS rdfs.range) p c → I.SubClass c d → I.IEXT (I.IS rdfs.range) p d
  /-- §5.8: a range is inherited by subproperties. -/
  range_subProp : ∀ p q c, I.IEXT (I.IS rdfs.range) q c → I.SubProp p q → I.IEXT (I.IS rdfs.range) p c
  /-- §5.9: equivalent classes have the same extension. -/
  eqClass : ∀ c d, I.IEXT (I.IS equivalentClass) c d → I.IC c ∧ I.IC d ∧ ∀ x, I.InClass x c ↔ I.InClass x d
  /-- §5.9: classes with the same extension are equivalent. -/
  eqClass_of : ∀ c d, I.IC c → I.IC d → (∀ x, I.InClass x c ↔ I.InClass x d) →
    I.IEXT (I.IS equivalentClass) c d
  /-- §5.9: equivalent properties have the same extension. -/
  eqProp : ∀ p q, I.IEXT (I.IS equivalentProperty) p q → I.IP p ∧ I.IP q ∧ ∀ x y, I.IEXT p x y ↔ I.IEXT q x y
  /-- §5.9 with §5.8: equivalent properties are subproperties of each other. -/
  eqProp_sub : ∀ p q, I.IEXT (I.IS equivalentProperty) p q → I.SubProp p q ∧ I.SubProp q p
  /-- §5.9: every property is equivalent to itself. -/
  eqProp_refl : ∀ p, I.IP p → I.IEXT (I.IS equivalentProperty) p p
  /-- §5.9 with §5.8: mutual subproperties are equivalent. -/
  eqProp_of_sub : ∀ p q, I.SubProp p q → I.SubProp q p → I.IEXT (I.IS equivalentProperty) p q
  /-- §5.12: `IEXT(q)` is the inverse of `IEXT(p)`. -/
  inverse : ∀ p q, I.IEXT (I.IS inverseOf) p q → ∀ x y, I.IEXT p x y ↔ I.IEXT q y x
  /-- §5.13: functional properties. -/
  functional : ∀ p, I.InClass p (I.IS FunctionalProperty) → ∀ x y z, I.IEXT p x y → I.IEXT p x z → y = z
  /-- §5.13: inverse-functional properties. -/
  invFunctional : ∀ p, I.InClass p (I.IS InverseFunctionalProperty) →
    ∀ x y z, I.IEXT p x z → I.IEXT p y z → x = y
  /-- §5.13: symmetric properties. -/
  symmetric : ∀ p, I.InClass p (I.IS SymmetricProperty) → ∀ x y, I.IEXT p x y → I.IEXT p y x
  /-- §5.13: transitive properties. -/
  transitive : ∀ p, I.InClass p (I.IS TransitiveProperty) →
    ∀ x y z, I.IEXT p x y → I.IEXT p y z → I.IEXT p x z
  /-- §5.2: declared classes and properties. -/
  owlClass : ∀ c, I.InClass c (I.IS «Class») → I.IC c
  objProp : ∀ p, I.InClass p (I.IS ObjectProperty) → I.IP p
  dataProp : ∀ p, I.InClass p (I.IS DatatypeProperty) → I.IP p
  /-- §5.6: a restriction is a class. -/
  restriction_class : ∀ r p, I.IEXT (I.IS onProperty) r p → I.IC r
  /-- §5.6: existential restrictions. -/
  svf : ∀ r c p, I.IEXT (I.IS someValuesFrom) r c → I.IEXT (I.IS onProperty) r p →
    ∀ x, I.InClass x r ↔ ∃ y, I.IEXT p x y ∧ I.InClass y c
  /-- §5.6: universal restrictions, on resources (`{x | …}` ranges over `IR`). -/
  avf : ∀ r c p, I.IEXT (I.IS allValuesFrom) r c → I.IEXT (I.IS onProperty) r p →
    ∀ x, I.IR x → (I.InClass x r ↔ ∀ y, I.IEXT p x y → I.InClass y c)
  /-- §5.6: value restrictions. -/
  hasValue : ∀ r v p, I.IEXT (I.IS Owl.hasValue) r v → I.IEXT (I.IS onProperty) r p →
    ∀ x, I.InClass x r ↔ I.IEXT p x v
  /-- §5.6: cardinality at most one. -/
  maxCard1 : ∀ r p n, I.IL one = some n → I.IEXT (I.IS maxCardinality) r n →
    I.IEXT (I.IS onProperty) r p → ∀ x, I.InClass x r → ∀ y z, I.IEXT p x y → I.IEXT p x z → y = z
  /-- §5.6: qualified cardinality at most one. -/
  maxQCard1 : ∀ r p c n, I.IL one = some n → I.IEXT (I.IS maxQualifiedCardinality) r n →
    I.IEXT (I.IS onProperty) r p → I.IEXT (I.IS onClass) r c →
    ∀ x, I.InClass x r → ∀ y z, I.IEXT p x y → I.InClass y c → I.IEXT p x z → I.InClass z c → y = z
  -- @tg: implements:: [[openspec:owl-el#Intersection condition]]
  /-- §5.4: an intersection of a sequence of classes is a class whose extension is the
  intersection of theirs (on resources). -/
  intersection : ∀ x l cs, I.IEXT (I.IS intersectionOf) x l → ListOf I l cs →
    I.IC x ∧ (∀ c ∈ cs, I.IC c) ∧ ∀ y, I.IR y → (I.InClass y x ↔ ∀ c ∈ cs, I.InClass y c)
  -- @tg: implements:: [[openspec:owl-rl#Property chains]]
  /-- §5.11: a property with a chain axiom over a non-empty sequence of properties contains the
  composition of their extensions (the "only if" half of the condition). -/
  propertyChain : ∀ p l ps, ps ≠ [] → I.IEXT (I.IS propertyChainAxiom) p l → ListOf I l ps →
    I.IP p ∧ (∀ q ∈ ps, I.IP q) ∧ ∀ x y, Chain I ps x y → I.IEXT p x y
  /-- §5.9: disjoint classes have no common instance. -/
  disjointWith : ∀ c d, I.IEXT (I.IS Owl.disjointWith) c d → ∀ x, I.InClass x c → ¬ I.InClass x d
  /-- §5.4: a class and its complement have no common instance (the half of
  `ICEXT(c) = IR \ ICEXT(d)` that the clash rules use). -/
  complementOf : ∀ c d, I.IEXT (I.IS Owl.complementOf) c d → ∀ x, I.InClass x c → ¬ I.InClass x d
  /-- §5.9: disjoint properties share no pair. -/
  propDisjoint : ∀ p q, I.IEXT (I.IS propertyDisjointWith) p q → ∀ x y, I.IEXT p x y → ¬ I.IEXT q x y
  /-- §5.9: `⟨x, y⟩ ∈ IEXT(I(owl:differentFrom))` only if `x ≠ y`. -/
  differentFrom : ∀ x y, I.IEXT (I.IS Owl.differentFrom) x y → x ≠ y
  /-- §5.13: irreflexive properties. -/
  irreflexive : ∀ p, I.InClass p (I.IS IrreflexiveProperty) → ∀ x, ¬ I.IEXT p x x
  /-- §5.13: asymmetric properties. -/
  asymmetric : ∀ p, I.InClass p (I.IS AsymmetricProperty) → ∀ x y, I.IEXT p x y → ¬ I.IEXT p y x
  /-- §5.15: a negative property assertion with a target individual excludes the pair. -/
  npaIndividual : ∀ z s p t, I.IEXT (I.IS sourceIndividual) z s → I.IEXT (I.IS assertionProperty) z p →
    I.IEXT (I.IS targetIndividual) z t → ¬ I.IEXT p s t
  /-- §5.15: a negative property assertion with a target value excludes the pair. -/
  npaValue : ∀ z s p t, I.IEXT (I.IS sourceIndividual) z s → I.IEXT (I.IS assertionProperty) z p →
    I.IEXT (I.IS targetValue) z t → ¬ I.IEXT p s t
  /-- §5.6: cardinality zero. -/
  maxCard0 : ∀ r p n, I.IL zero = some n → I.IEXT (I.IS maxCardinality) r n →
    I.IEXT (I.IS onProperty) r p → ∀ x, I.InClass x r → ∀ y, ¬ I.IEXT p x y
  /-- §5.6: qualified cardinality zero. -/
  maxQCard0 : ∀ r p c n, I.IL zero = some n → I.IEXT (I.IS maxQualifiedCardinality) r n →
    I.IEXT (I.IS onProperty) r p → I.IEXT (I.IS onClass) r c →
    ∀ x, I.InClass x r → ∀ y, I.IEXT p x y → ¬ I.InClass y c
  /-- The axiomatic triples of `owlAxioms` (§5.2, §5.3). -/
  axioms : ∀ a ∈ owlAxioms, I.HoldsIRI a

-- @tg: implements:: [[openspec:owl-rl#OWL conditions]]
/-- The OWL conditions used by the OWL 2 RL rules, one field per condition: the fields of
`OWLConds.Base`, and the "only if" halves of the list conditions that the list rule templates
(`LeanRDFOwl.Templates`) need. -/
structure OWLConds (I : SimpleInterp) : Prop extends OWLConds.Base I where
  /-- §5.4: a union of a sequence of classes is a class whose extension is the union of theirs. -/
  unionOf : ∀ c l cs, I.IEXT (I.IS Owl.unionOf) c l → ListOf I l cs →
    I.IC c ∧ (∀ d ∈ cs, I.IC d) ∧ ∀ y, I.InClass y c ↔ ∃ d ∈ cs, I.InClass y d
  /-- §5.5: an enumeration of a sequence of individuals is a class whose extension is exactly
  them. -/
  oneOf : ∀ c l ys, I.IEXT (I.IS Owl.oneOf) c l → ListOf I l ys →
    I.IC c ∧ ∀ y, I.InClass y c ↔ y ∈ ys
  /-- §5.14: two instances of a class with a key that share a value of every key property are
  equal. -/
  hasKey : ∀ c l ps, I.IEXT (I.IS Owl.hasKey) c l → ListOf I l ps →
    I.IC c ∧ (∀ p ∈ ps, I.IP p) ∧
      ∀ x y, I.InClass x c → I.InClass y c → (∀ p ∈ ps, ∃ z, I.IEXT p x z ∧ I.IEXT p y z) → x = y
  /-- §5.10: the members of an `owl:AllDisjointClasses` are classes with pairwise disjoint
  extensions. -/
  allDisjointClasses : ∀ z l cs, I.InClass z (I.IS AllDisjointClasses) → I.IEXT (I.IS members) z l →
    ListOf I l cs → (∀ c ∈ cs, I.IC c) ∧ cs.Pairwise fun c d => ∀ y, ¬ (I.InClass y c ∧ I.InClass y d)
  /-- §5.10: the members of an `owl:AllDisjointProperties` are properties with pairwise
  disjoint extensions. -/
  allDisjointProperties : ∀ z l ps, I.InClass z (I.IS AllDisjointProperties) →
    I.IEXT (I.IS members) z l → ListOf I l ps →
    (∀ p ∈ ps, I.IP p) ∧ ps.Pairwise fun p q => ∀ x y, ¬ (I.IEXT p x y ∧ I.IEXT q x y)
  /-- §5.10: the members (`owl:members`) of an `owl:AllDifferent` are pairwise distinct. -/
  allDifferent : ∀ z l as, I.InClass z (I.IS AllDifferent) → I.IEXT (I.IS members) z l →
    ListOf I l as → as.Nodup
  /-- §5.10: the members (`owl:distinctMembers`) of an `owl:AllDifferent` are pairwise
  distinct. -/
  allDifferentDistinct : ∀ z l as, I.InClass z (I.IS AllDifferent) →
    I.IEXT (I.IS distinctMembers) z l → ListOf I l as → as.Nodup

/-- The list-taking properties of the seven list conditions have empty extensions: a model
that does not interpret lists. -/
structure NoListVocab (I : SimpleInterp) : Prop where
  empty : ∀ p ∈ [Owl.unionOf, Owl.oneOf, Owl.hasKey, members, distinctMembers],
    ∀ x y, ¬ I.IEXT (I.IS p) x y

/-- Build `OWLConds` from the 0.7.0 fields when the list vocabulary is empty: every list
condition then has a false premise. The migration path for hand-built `OWLConds` values. -/
theorem OWLConds.ofNoLists {I : SimpleInterp} (h : OWLConds.Base I) (hn : NoListVocab I) :
    OWLConds I where
  toBase := h
  unionOf c l _ hu := absurd hu (hn.empty _ (by simp) c l)
  oneOf c l _ ho := absurd ho (hn.empty _ (by simp) c l)
  hasKey c l _ hk := absurd hk (hn.empty _ (by simp) c l)
  allDisjointClasses z l _ _ hm := absurd hm (hn.empty _ (by simp) z l)
  allDisjointProperties z l _ _ hm := absurd hm (hn.empty _ (by simp) z l)
  allDifferent z l _ _ hm := absurd hm (hn.empty _ (by simp) z l)
  allDifferentDistinct z l _ _ hm := absurd hm (hn.empty _ (by simp) z l)

/-- The interpretations of the OWL 2 RL rules: the core RDFS conditions and the OWL conditions. -/
def OWLCore (I : SimpleInterp) : Prop := RDFSCore I ∧ OWLConds I

/-- An OWL interpretation: an RDFS interpretation with the OWL conditions. -/
def _root_.LeanRDF.DInterp.IsOWL (I : DInterp) : Prop := I.IsRDFS ∧ OWLConds I.toSimpleInterp

theorem _root_.LeanRDF.DInterp.IsOWL.toCore {I : DInterp} (h : I.IsOWL) : OWLCore I.toSimpleInterp :=
  ⟨h.1.toCore, h.2⟩

/-- OWL entailment under the conditions of `OWLConds`. -/
def _root_.LeanRDF.Graph.OWLEntails (g h : Graph) : Prop :=
  ∀ I : DInterp, I.IsOWL → I.Satisfies g → I.Satisfies h

/-- `owl:sameAs` is identity on resources. -/
theorem sameAs_iff {I : SimpleInterp} (h : OWLConds I) {x y : I.Dom} :
    I.IEXT (I.IS sameAs) x y ↔ x = y ∧ I.IR x := h.sameAs x y

/-- The members of a union are subclasses of it: `ICEXT(dₖ) ⊆ ICEXT(c)`. -/
theorem unionOf_sub {I : SimpleInterp} (h : OWLConds I) {c l : I.Dom} {cs : List I.Dom}
    (hu : I.IEXT (I.IS Owl.unionOf) c l) (hl : ListOf I l cs) :
    ∀ d ∈ cs, ∀ y, I.InClass y d → I.InClass y c :=
  fun d hd y hy => ((h.unionOf c l cs hu hl).2.2 y).2 ⟨d, hd, hy⟩

/-- `owl:differentFrom` excludes identity. -/
theorem differentFrom_ne {I : SimpleInterp} (h : OWLConds I) {x y : I.Dom}
    (hd : I.IEXT (I.IS Owl.differentFrom) x y) : x ≠ y := h.differentFrom x y hd

end LeanRDF.Owl
