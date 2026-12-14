module
public import LeanRDFOwl.Full

@[expose] public section

/-!
# The full conditions imply the rule conditions

`OWLCondsFull.toOWLConds`: an RDFS interpretation that meets the full OWL 2 RDF-Based conditions
meets `OWLConds`, one lemma per field. So every rule proven sound for `OWLConds` is sound for the
full conditions (`Graph.OWLEntails.toFull`). The field `numbers` is not used.
-/

namespace LeanRDF.Owl

open Vocab SimpleInterp Semantics Full

variable {I : SimpleInterp} (h : OWLCondsFull I)
include h

theorem full_thing (x : I.Dom) (hx : I.IR x) : I.InClass x (I.IS Thing) :=
  (h.vocabClasses.thing.2 x).2 hx

theorem full_nothing (x : I.Dom) : ¬ I.InClass x (I.IS Nothing) :=
  (h.vocabClasses.nothing.2 x).1

theorem full_subClass_of (c d : I.Dom) (hc : I.IC c) (hd : I.IC d)
    (hs : ∀ x, I.InClass x c → I.InClass x d) : I.SubClass c d :=
  (h.rdfsVocab.subClassOf c d).2 ⟨hc, hd, hs⟩

theorem full_domain_sub (p c d : I.Dom) (hpc : I.IEXT (I.IS rdfs.domain) p c)
    (hcd : I.SubClass c d) : I.IEXT (I.IS rdfs.domain) p d := by
  obtain ⟨hp, -, hs⟩ := (h.rdfsVocab.domain p c).1 hpc
  obtain ⟨-, hd, hsub⟩ := (h.rdfsVocab.subClassOf c d).1 hcd
  exact (h.rdfsVocab.domain p d).2 ⟨hp, hd, fun x y hxy => hsub x (hs x y hxy)⟩

theorem full_domain_subProp (p q c : I.Dom) (hqc : I.IEXT (I.IS rdfs.domain) q c)
    (hpq : I.SubProp p q) : I.IEXT (I.IS rdfs.domain) p c := by
  obtain ⟨-, hc, hs⟩ := (h.rdfsVocab.domain q c).1 hqc
  obtain ⟨hp, -, hsub⟩ := (h.rdfsVocab.subPropertyOf p q).1 hpq
  exact (h.rdfsVocab.domain p c).2 ⟨hp, hc, fun x y hxy => hs x y (hsub x y hxy)⟩

theorem full_range_sub (p c d : I.Dom) (hpc : I.IEXT (I.IS rdfs.range) p c)
    (hcd : I.SubClass c d) : I.IEXT (I.IS rdfs.range) p d := by
  obtain ⟨hp, -, hs⟩ := (h.rdfsVocab.range p c).1 hpc
  obtain ⟨-, hd, hsub⟩ := (h.rdfsVocab.subClassOf c d).1 hcd
  exact (h.rdfsVocab.range p d).2 ⟨hp, hd, fun x y hxy => hsub y (hs x y hxy)⟩

theorem full_range_subProp (p q c : I.Dom) (hqc : I.IEXT (I.IS rdfs.range) q c)
    (hpq : I.SubProp p q) : I.IEXT (I.IS rdfs.range) p c := by
  obtain ⟨-, hc, hs⟩ := (h.rdfsVocab.range q c).1 hqc
  obtain ⟨hp, -, hsub⟩ := (h.rdfsVocab.subPropertyOf p q).1 hpq
  exact (h.rdfsVocab.range p c).2 ⟨hp, hc, fun x y hxy => hs x y (hsub x y hxy)⟩

theorem full_eqProp_sub (p q : I.Dom) (he : I.IEXT (I.IS equivalentProperty) p q) :
    I.SubProp p q ∧ I.SubProp q p := by
  obtain ⟨hp, hq, hx⟩ := (h.equivalence.equivalentProperty p q).1 he
  exact ⟨(h.rdfsVocab.subPropertyOf p q).2 ⟨hp, hq, fun x y => (hx x y).1⟩,
    (h.rdfsVocab.subPropertyOf q p).2 ⟨hq, hp, fun x y => (hx x y).2⟩⟩

theorem full_eqProp_of_sub (p q : I.Dom) (hpq : I.SubProp p q) (hqp : I.SubProp q p) :
    I.IEXT (I.IS equivalentProperty) p q := by
  obtain ⟨hp, hq, h1⟩ := (h.rdfsVocab.subPropertyOf p q).1 hpq
  obtain ⟨-, -, h2⟩ := (h.rdfsVocab.subPropertyOf q p).1 hqp
  exact (h.equivalence.equivalentProperty p q).2 ⟨hp, hq, fun x y => ⟨h1 x y, h2 x y⟩⟩

theorem full_restriction_class (r p : I.Dom) (ho : I.IEXT (I.IS onProperty) r p) : I.IC r :=
  h.vocabClasses.restriction.2 r (h.vocabProps.onProperty.2 r p ho).1

theorem full_maxCard1 (r p n : I.Dom) (hn : I.IL one = some n)
    (hm : I.IEXT (I.IS maxCardinality) r n) (ho : I.IEXT (I.IS onProperty) r p) (x : I.Dom)
    (hx : I.InClass x r) (y z : I.Dom) (hy : I.IEXT p x y) (hz : I.IEXT p x z) : y = z := by
  rw [← nni_one] at hn
  exact ((h.restrictions.maxCardinality r 1 n p hn hm ho x).1 hx).2.one_eq hy hz

theorem full_maxQCard1 (r p c n : I.Dom) (hn : I.IL one = some n)
    (hm : I.IEXT (I.IS maxQualifiedCardinality) r n) (ho : I.IEXT (I.IS onProperty) r p)
    (hc : I.IEXT (I.IS onClass) r c) (x : I.Dom) (hx : I.InClass x r) (y z : I.Dom)
    (hy : I.IEXT p x y) (hyc : I.InClass y c) (hz : I.IEXT p x z) (hzc : I.InClass z c) :
    y = z := by
  rw [← nni_one] at hn
  exact ((h.restrictions.maxQCardClass r 1 n p c hn hm ho hc x).1 hx).2.one_eq hy hyc hz hzc

theorem full_maxCard0 (r p n : I.Dom) (hn : I.IL zero = some n)
    (hm : I.IEXT (I.IS maxCardinality) r n) (ho : I.IEXT (I.IS onProperty) r p) (x : I.Dom)
    (hx : I.InClass x r) (y : I.Dom) : ¬ I.IEXT p x y := by
  rw [← nni_zero] at hn
  exact ((h.restrictions.maxCardinality r 0 n p hn hm ho x).1 hx).2.zero_none y

theorem full_maxQCard0 (r p c n : I.Dom) (hn : I.IL zero = some n)
    (hm : I.IEXT (I.IS maxQualifiedCardinality) r n) (ho : I.IEXT (I.IS onProperty) r p)
    (hc : I.IEXT (I.IS onClass) r c) (x : I.Dom) (hx : I.InClass x r) (y : I.Dom)
    (hy : I.IEXT p x y) : ¬ I.InClass y c := by
  rw [← nni_zero] at hn
  exact ((h.restrictions.maxQCardClass r 0 n p c hn hm ho hc x).1 hx).2.zero_none y hy

theorem full_axioms : ∀ a ∈ owlAxioms, I.HoldsIRI a := by
  have hc : ∀ e : IRI, I.IC (I.IS e) → I.HoldsIRI (e, rdf.type, «Class») := fun e he =>
    HoldsIRI.of_IEXT I ((h.vocabClasses.owlClass.2 _).2 he)
  have ha : ∀ e : IRI, IOAP I (I.IS e) → I.HoldsIRI (e, rdf.type, AnnotationProperty) :=
    fun e he => HoldsIRI.of_IEXT I he
  intro a hm
  simp only [owlAxioms, List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hc _ h.vocabClasses.thing.1
  · exact hc _ h.vocabClasses.nothing.1
  · exact ha _ h.vocabProps.label.1
  · exact ha _ h.vocabProps.comment.1
  · exact ha _ h.vocabProps.seeAlso.1
  · exact ha _ h.vocabProps.isDefinedBy.1
  · exact ha _ h.vocabProps.deprecated.1
  · exact ha _ h.vocabProps.versionInfo.1
  · exact ha _ h.vocabProps.priorVersion.1.2
  · exact ha _ h.vocabProps.backwardCompatibleWith.1.2
  · exact ha _ h.vocabProps.incompatibleWith.1.2

/-! ## The list conditions (`add-list-rule-expansion`)

Each list field of `OWLConds` is the "only if" half of a row of §5.4, §5.5, §5.10 or §5.14; the
members' membership in `IC` or `IP` is read from the row's right-hand side. -/

/-- Table 5.4, `owl:unionOf`, "only if". -/
theorem full_unionOf (c l : I.Dom) (cs : List I.Dom) (hu : I.IEXT (I.IS unionOf) c l)
    (hl : ListOf I l cs) :
    I.IC c ∧ (∀ d ∈ cs, I.IC d) ∧ ∀ y, I.InClass y c ↔ ∃ d ∈ cs, I.InClass y d :=
  (h.boolean.unionOf c l cs hl).1 hu

/-- Table 5.5, `owl:oneOf` over individuals, "only if". -/
theorem full_oneOf (c l : I.Dom) (ys : List I.Dom) (ho : I.IEXT (I.IS oneOf) c l)
    (hl : ListOf I l ys) : I.IC c ∧ ∀ y, I.InClass y c ↔ y ∈ ys :=
  (h.enumeration.oneOf c l ys hl).1 ho

/-- Table 5.14, `owl:hasKey`, "only if". -/
theorem full_hasKey (c l : I.Dom) (ps : List I.Dom) (hk : I.IEXT (I.IS hasKey) c l)
    (hl : ListOf I l ps) :
    I.IC c ∧ (∀ p ∈ ps, I.IP p) ∧
      ∀ x y, I.InClass x c → I.InClass y c → (∀ p ∈ ps, ∃ z, I.IEXT p x z ∧ I.IEXT p y z) →
        x = y :=
  (h.keys.hasKey c l ps hl).1 hk

/-- Table 5.10, `owl:AllDisjointClasses`, "only if". -/
theorem full_allDisjointClasses (z l : I.Dom) (cs : List I.Dom)
    (hz : I.InClass z (I.IS AllDisjointClasses)) (hm : I.IEXT (I.IS members) z l)
    (hl : ListOf I l cs) :
    (∀ c ∈ cs, I.IC c) ∧ cs.Pairwise fun c d => ∀ y, ¬ (I.InClass y c ∧ I.InClass y d) :=
  h.nary.allDisjointClasses z l cs hl hz hm

/-- Table 5.10, `owl:AllDisjointProperties`, "only if". -/
theorem full_allDisjointProperties (z l : I.Dom) (ps : List I.Dom)
    (hz : I.InClass z (I.IS AllDisjointProperties)) (hm : I.IEXT (I.IS members) z l)
    (hl : ListOf I l ps) :
    (∀ p ∈ ps, I.IP p) ∧ ps.Pairwise fun p q => ∀ x y, ¬ (I.IEXT p x y ∧ I.IEXT q x y) :=
  h.nary.allDisjointProperties z l ps hl hz hm

/-- Table 5.10, `owl:AllDifferent` with `owl:members`, "only if". -/
theorem full_allDifferent (z l : I.Dom) (as : List I.Dom) (hz : I.InClass z (I.IS AllDifferent))
    (hm : I.IEXT (I.IS members) z l) (hl : ListOf I l as) : as.Nodup :=
  h.nary.allDifferentMembers z l as hl hz hm

/-- Table 5.10, `owl:AllDifferent` with `owl:distinctMembers`, "only if". -/
theorem full_allDifferentDistinct (z l : I.Dom) (as : List I.Dom)
    (hz : I.InClass z (I.IS AllDifferent)) (hm : I.IEXT (I.IS distinctMembers) z l)
    (hl : ListOf I l as) : as.Nodup :=
  h.nary.allDifferentDistinct z l as hl hz hm

omit h in
-- @tg: implements:: [[openspec:owl-rl#Full conditions imply the rule conditions]]
/-- An RDFS interpretation that meets the full conditions meets the rule conditions. -/
theorem OWLCondsFull.toOWLConds {I : DInterp} (hR : I.IsRDFS) (h : OWLCondsFull I.toSimpleInterp) :
    OWLConds I.toSimpleInterp where
  IP_iff := hR.1.IP_iff
  thing := full_thing h
  nothing := full_nothing h
  sameAs := h.equivalence.sameAs
  subClass_of := full_subClass_of h
  domain_sub := full_domain_sub h
  domain_subProp := full_domain_subProp h
  range_sub := full_range_sub h
  range_subProp := full_range_subProp h
  eqClass c d he := (h.equivalence.equivalentClass c d).1 he
  eqClass_of c d hc hd hx := (h.equivalence.equivalentClass c d).2 ⟨hc, hd, hx⟩
  eqProp p q he := (h.equivalence.equivalentProperty p q).1 he
  eqProp_sub := full_eqProp_sub h
  eqProp_refl p hp := (h.equivalence.equivalentProperty p p).2 ⟨hp, hp, fun _ _ => Iff.rfl⟩
  eqProp_of_sub := full_eqProp_of_sub h
  inverse p q hi := ((h.inverse.inverseOf p q).1 hi).2.2
  functional p hp := ((h.characteristics.functional p).1 hp).2
  invFunctional p hp := ((h.characteristics.inverseFunctional p).1 hp).2
  symmetric p hp := ((h.characteristics.symmetric p).1 hp).2
  transitive p hp := ((h.characteristics.transitive p).1 hp).2
  owlClass c hc := (h.vocabClasses.owlClass.2 c).1 hc
  objProp p hp := (h.vocabClasses.objectProperty.2 p).1 hp
  dataProp p hp := h.univ.IODP_IP p hp
  restriction_class := full_restriction_class h
  svf r c p hs ho x := by
    rw [h.restrictions.someValuesFrom r c p hs ho x]
    exact ⟨fun hx => hx.2, fun hx => ⟨(I.IEXT_wt _ _ _ hx.choose_spec.1).2.1, hx⟩⟩
  avf r c p ha ho x hx := by
    rw [h.restrictions.allValuesFrom r c p ha ho x]
    exact ⟨fun h' => h'.2, fun h' => ⟨hx, h'⟩⟩
  hasValue r v p hv ho x := by
    rw [h.restrictions.hasValue r v p hv ho x]
    exact ⟨fun h' => h'.2, fun h' => ⟨(I.IEXT_wt _ _ _ h').2.1, h'⟩⟩
  maxCard1 := full_maxCard1 h
  maxQCard1 := full_maxQCard1 h
  intersection x l cs hi hl := (h.boolean.intersectionOf x l cs hl).1 hi
  propertyChain p l ps hne hc hl := (h.chains.propertyChainAxiom p l ps hne hl).1 hc
  disjointWith c d hd x hx hx' := ((h.equivalence.disjointWith c d).1 hd).2.2 x ⟨hx, hx'⟩
  complementOf c d hc x hx := (((h.boolean.complementOf c d).1 hc).2.2 x).1 hx |>.2
  propDisjoint p q hd x y hx hy := ((h.equivalence.propertyDisjointWith p q).1 hd).2.2 x y ⟨hx, hy⟩
  differentFrom x y hd := ((h.equivalence.differentFrom x y).1 hd).1
  irreflexive p hp := ((h.characteristics.irreflexive p).1 hp).2
  asymmetric p hp := ((h.characteristics.asymmetric p).1 hp).2
  npaIndividual := h.npa.individual
  npaValue z s p t hs hp ht := (h.npa.value z s p t hs hp ht).2
  maxCard0 := full_maxCard0 h
  maxQCard0 := full_maxQCard0 h
  axioms := full_axioms h
  unionOf := full_unionOf h
  oneOf := full_oneOf h
  hasKey := full_hasKey h
  allDisjointClasses := full_allDisjointClasses h
  allDisjointProperties := full_allDisjointProperties h
  allDifferent := full_allDifferent h
  allDifferentDistinct := full_allDifferentDistinct h

omit h in
/-- A full OWL interpretation is an OWL interpretation. -/
theorem _root_.LeanRDF.DInterp.IsOWLFull.toIsOWL {I : DInterp} (h : I.IsOWLFull) : I.IsOWL :=
  ⟨h.1, OWLCondsFull.toOWLConds h.1 h.2⟩

omit h in
-- @tg: implements:: [[openspec:owl-rl#Full conditions imply the rule conditions]]
/-- OWL entailment under the rule conditions gives entailment under the full conditions. -/
theorem _root_.LeanRDF.Graph.OWLEntails.toFull {g q : Graph} (he : g.OWLEntails q) :
    g.OWLFullEntails q :=
  fun I hI hg => he I hI.toIsOWL hg

end LeanRDF.Owl
