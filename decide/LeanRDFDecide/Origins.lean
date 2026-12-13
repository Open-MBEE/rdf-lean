import LeanRDFDecide.Fragment
import LeanRDFDecide.CandProps

/-!
# Where the terms of the closure come from

Every term at a position of `C_m` is inside a position of the data or the seeds, or inside a
constant of a rule head (`saturate_subset_universe`). No rule constant is a literal or an
`rdf:_n` (`headConsts_plain`), so a literal or an `rdf:_n` of `C_m` comes from the data or the
seeds.
-/

namespace LeanRDF.Decide

open Vocab Model Canonical RDFS

/-- A term that is neither a literal nor an `rdf:_n`. -/
def plainConst : Term → Bool
  | .lit _ => false
  | .iri i => !isMemberIri i
  | _ => true

/-- Every subterm of every head constant of every regime's rules is plain. -/
def headConstsPlainB (rules : List Rule) : Bool :=
  rules.all fun ru => ru.headConsts.all fun c => (Term.subterms c).all plainConst

theorem headConstsPlainB_rulesOf : ∀ r, headConstsPlainB (rulesOf r) = true := by
  intro r; cases r <;> decide +kernel

theorem headConsts_plain {r : CRegime} {ru : Rule} (hr : ru ∈ rulesOf r) {c : Term}
    (hc : c ∈ ru.headConsts) {u : Term} (hu : u ∈ Term.subterms c) : plainConst u = true := by
  have h := headConstsPlainB_rulesOf r
  simp only [headConstsPlainB, List.all_eq_true] at h
  exact h ru hr c hc u hu

theorem mem_univ {rules : List Rule} {G : Graph} {x : Term} (h : x ∈ univ rules G) :
    (∃ t ∈ G, ∃ y ∈ [t.s, t.p, t.o], x ∈ Term.subterms y) ∨
      ∃ ru ∈ rules, ∃ c ∈ ru.headConsts, x ∈ Term.subterms c := by
  simp only [univ, termUniverse, List.mem_flatMap, List.mem_append] at h
  obtain ⟨y, hy | hy, hx⟩ := h
  · obtain ⟨t, ht, hyt⟩ := hy
    exact .inl ⟨t, Graph.mem_toList.1 ht, y, hyt, hx⟩
  · obtain ⟨ru, hru, hc⟩ := hy
    exact .inr ⟨ru, hru, y, hc, hx⟩

/-- The input graph of the model closure. -/
def modelInput (r : CRegime) (g q : Graph) : Graph := g ∪ Graph.ofList (seeds r q)

theorem mem_modelClosure_univ {r : CRegime} {g q : Graph} {x : Term}
    (h : x ∈ termsAt (modelClosure r g q)) : x ∈ univ (rulesOf r) (modelInput r g q) := by
  unfold termsAt at h
  obtain ⟨t, ht, hx⟩ := List.mem_flatMap.1 h
  have ho := saturate_subset_universe (rulesOK_rulesOf r) (Array.mem_toList_iff.1 ht)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ho.1
  · exact ho.2.1
  · exact ho.2.2

theorem subterms_basic {y : Term} (hy : y.Basic) {x : Term} (h : x ∈ Term.subterms y) : x = y := by
  cases y with
  | triple => exact absurd hy id
  | _ => simpa [Term.subterms] using h

/-- A term at a position of `C_m` that is not plain is at a position of the data, or inside a
position of a seed. -/
theorem origin {r : CRegime} {g q : Graph} (hg : g.Basic) {x : Term}
    (h : x ∈ termsAt (modelClosure r g q)) (hp : plainConst x = false) :
    (∃ t ∈ g, x = t.s ∨ x = t.p ∨ x = t.o) ∨
      ∃ t ∈ seeds r q, ∃ y ∈ [t.s, t.p, t.o], x ∈ Term.subterms y := by
  rcases mem_univ (mem_modelClosure_univ h) with ⟨t, ht, y, hy, hx⟩ | ⟨ru, hru, c, hc, hx⟩
  · rcases Graph.mem_union.1 ht with ht | ht
    · refine .inl ⟨t, ht, ?_⟩
      obtain ⟨b1, b2, b3⟩ := hg t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact .inl (subterms_basic b1 hx)
      · exact .inr (.inl (subterms_basic b2 hx))
      · exact .inr (.inr (subterms_basic b3 hx))
    · exact .inr ⟨t, Graph.mem_ofList.1 ht, y, hy, hx⟩
  · rw [headConsts_plain hru hc hx] at hp; cases hp

/-- The literals inside the seeds are the four representative literals. -/
theorem seeds_lit {r : CRegime} {q : Graph} {t : Triple} (ht : t ∈ seeds r q) {y : Term}
    (hy : y ∈ [t.s, t.p, t.o]) {l : Literal} (hl : Term.lit l ∈ Term.subterms y) :
    l = repString ∨ l = repLang ∨ l = repDir ∨ l = repOther := by
  simp only [seeds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases ht with (((rfl | rfl | rfl | rfl | rfl) | ht) | ⟨i, -, rfl⟩)
  all_goals first
    | (rcases hy with rfl | rfl | rfl <;>
        simp_all [Term.subterms, repTriple])
    | skip
  cases r <;> simp only [cmpSeeds, List.mem_cons, List.not_mem_nil, or_false] at ht <;>
    rcases ht with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    simp_all [Term.subterms]

/-- The `rdf:_n` inside the seeds are `repCmp` and those of the query. -/
theorem seeds_member {r : CRegime} {q : Graph} {t : Triple} (ht : t ∈ seeds r q) {y : Term}
    (hy : y ∈ [t.s, t.p, t.o]) {i : IRI} (hi : Term.iri i ∈ Term.subterms y)
    (hm : isMemberIri i = true) : i = repCmp ∨ i ∈ graphIris q := by
  have n1 : isMemberIri repIri = false := by decide
  have n2 : isMemberIri repProp = false := by decide
  have n3 : isMemberIri rdf.type = false := by decide
  have n4 : isMemberIri rdf.Property = false := by decide
  have n5 : isMemberIri rdfs.ContainerMembershipProperty = false := by decide
  have n6 : isMemberIri rdfs.domain = false := by decide
  have n7 : isMemberIri rdfs.Resource = false := by decide
  have n8 : isMemberIri rdfs.range = false := by decide
  simp only [seeds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases ht with (((rfl | rfl | rfl | rfl | rfl) | ht) | ⟨j, hj, rfl⟩)
  · rcases hy with rfl | rfl | rfl <;> simp_all [Term.subterms]
  · rcases hy with rfl | rfl | rfl <;> simp_all [Term.subterms]
  · rcases hy with rfl | rfl | rfl <;> simp_all [Term.subterms]
  · rcases hy with rfl | rfl | rfl <;> simp_all [Term.subterms]
  · have hT : (Term.subterms repTriple).all plainConst = true := by decide
    rcases hy with rfl | rfl | rfl
    · simp_all [Term.subterms]
    · simp_all [Term.subterms]
    · have := List.all_eq_true.1 hT _ hi
      simp [plainConst, hm] at this
  · cases r <;> simp only [cmpSeeds, List.mem_cons, List.not_mem_nil, or_false] at ht
    · rcases ht with rfl
      rcases hy with rfl | rfl | rfl <;> simp_all [Term.subterms]
    · rcases ht with rfl | rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl <;> simp_all [Term.subterms]
  · rcases hy with rfl | rfl | rfl <;> simp_all [Term.subterms]

end LeanRDF.Decide
