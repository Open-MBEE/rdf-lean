import LeanRDFDecide.CandProps
import LeanRDFDecide.RuleFacts

/-!
# The RDF conditions of the candidate

`cand C` satisfies `RDFSorts` when `C` is closed under the RDF rules, holds the seeds of the
representatives, and its datatype classes hold only literals of their datatype. Membership in
`IEXT` is membership in `C` for sort terms (`ext_iff`), and the sort of an IRI of `C` is its
index (`cand_sI`).
-/

namespace LeanRDF.Decide

open Vocab Model Canonical RDFS Semantics

section
variable {C : List Triple}

local notation "D" => sortTerms C
local notation "τ" => sortIn (sortTerms C)

/-- `IEXT` holds of the sorts of three sort terms exactly when their triple is in `C`. -/
theorem ext_iff {a b d : Term} (ha : a ∈ D) (hb : b ∈ D) (hd : d ∈ D) :
    (τ b, τ a, τ d) ∈ (cand C).ext ↔ ⟨a, b, d⟩ ∈ C := by
  rw [cand_ext, mem_extOf]
  constructor
  · rintro ⟨t, ht, he⟩
    have hm := mem_termsAt ht
    simp only [Prod.mk.injEq] at he
    obtain ⟨e1, e2, e3⟩ := he
    have := sortIn_inj (mem_sortTerms_of_termsAt hm.2.1) hb e1.symm
    have := sortIn_inj (mem_sortTerms_of_termsAt hm.1) ha e2.symm
    have := sortIn_inj (mem_sortTerms_of_termsAt hm.2.2) hd e3.symm
    cases t; simp_all
  · intro h; exact ⟨_, h, rfl⟩

/-- Every `IEXT` entry is the sorts of a triple of `C`. -/
theorem mem_ext {e : Nat × Nat × Nat} (h : e ∈ (cand C).ext) :
    ∃ t ∈ C, e = (τ t.p, τ t.s, τ t.o) := (mem_extOf C).1 h

theorem cand_sI (hw : (cand C).WellFormed) {i : IRI} (h : Term.iri i ∈ D) :
    (cand C).sI i = τ (.iri i) := by
  unfold Presentation.sI
  rw [Presentation.sortOf_IS hw, cand_iriIdx_mem C h]

theorem mem_D_s {t : Triple} (ht : t ∈ C) : t.s ∈ D := mem_sortTerms_of_termsAt (mem_termsAt ht).1
theorem mem_D_p {t : Triple} (ht : t ∈ C) : t.p ∈ D := mem_sortTerms_of_termsAt (mem_termsAt ht).2.1
theorem mem_D_o {t : Triple} (ht : t ∈ C) : t.o ∈ D := mem_sortTerms_of_termsAt (mem_termsAt ht).2.2

/-- `E` over the sorts of three sort terms. -/
theorem cand_E_iff {a b d : Term} (ha : a ∈ D) (hb : b ∈ D) (hd : d ∈ D) :
    (cand C).E (τ b) (τ a) (τ d) ↔ ⟨a, b, d⟩ ∈ C := ext_iff ha hb hd

/-- The sort term of a sort below the number of sorts. -/
theorem sort_term {k : Nat} (hk : k < (cand C).n) : ∃ x ∈ D, k = τ x := by
  rw [cand_n] at hk
  exact ⟨D[k], List.getElem_mem hk, (sortIn_getElem (sortTerms_nodup C) hk).symm⟩

/-- A triple with an IRI predicate puts that IRI among the sort terms. -/
theorem iri_mem_D {t : Triple} (ht : t ∈ C) {i : IRI} (h : t.p = .iri i ∨ t.s = .iri i ∨ t.o = .iri i) :
    Term.iri i ∈ D := by
  rcases h with h | h | h
  · exact h ▸ mem_D_p ht
  · exact h ▸ mem_D_s ht
  · exact h ▸ mem_D_o ht

end

/-- What the RDF conditions need of the model closure. -/
structure RDFFacts (rules : List Rule) (C : List Triple) : Prop where
  closed : Closed rules C
  rdfD2 : rdfD2 ∈ rules
  grdfD1String : grdfD1String ∈ rules
  grdfD1Lang : grdfD1Lang ∈ rules
  grdfD1DirLang : grdfD1DirLang ∈ rules
  axioms : ∀ a ∈ rdfAxioms, axiomRule a ∈ rules
  /-- Every literal at a position of `C` is the object of a triple of `C`. -/
  litObj : ∀ l, Term.lit l ∈ termsAt C → ∃ t ∈ C, t.o = .lit l
  /-- The representatives are at positions of `C`. -/
  fixedIn : ∀ x ∈ fixedTerms, x ∈ termsAt C
  /-- `repCmp` is typed `rdf:Property`. -/
  cmpProp : ⟨.iri Canonical.repCmp, .iri rdf.type, .iri rdf.Property⟩ ∈ C
  /-- Every other `rdf:_n` of `C` is typed `rdf:Property`. -/
  member : ∀ i, isMemberIri i = true → i ≠ Canonical.repCmp → Term.iri i ∈ termsAt C →
    ⟨.iri i, .iri rdf.type, .iri rdf.Property⟩ ∈ C
  /-- The datatype classes hold only literals of their datatype. -/
  typedString : ∀ x, ⟨x, .iri rdf.type, .iri xsd.string⟩ ∈ C → kindOfTerm x = .string
  typedLang : ∀ x, ⟨x, .iri rdf.type, .iri rdf.langString⟩ ∈ C → kindOfTerm x = .lang
  typedDirLang : ∀ x, ⟨x, .iri rdf.type, .iri rdf.dirLangString⟩ ∈ C → kindOfTerm x = .dirLang

section
variable {rules : List Rule} {C : List Triple} (hf : RDFFacts rules C)
include hf

local notation "D" => sortTerms C
local notation "τ" => sortIn (sortTerms C)

theorem RDFFacts.typeProp : ⟨.iri rdf.type, .iri rdf.type, .iri rdf.Property⟩ ∈ C :=
  axiom_mem hf.closed (a := (rdf.type, rdf.type, rdf.Property)) (hf.axioms _ (by simp [rdfAxioms]))

theorem RDFFacts.type_D : Term.iri rdf.type ∈ D := iri_mem_D (t := ⟨_, _, _⟩) hf.typeProp (.inl rfl)
theorem RDFFacts.prop_D : Term.iri rdf.Property ∈ D := iri_mem_D (t := ⟨_, _, _⟩) hf.typeProp (.inr (.inr rfl))

/-- A literal sort term is the object of a triple of `C`. -/
theorem RDFFacts.litObj' {l : Literal} (h : Term.lit l ∈ D) : ∃ t ∈ C, t.o = .lit l := by
  rcases mem_sortTerms.1 h with h | h
  · exact hf.litObj l (hf.fixedIn _ h)
  · exact hf.litObj l h

/-- The datatype class of a literal kind holds exactly that kind's sorts. -/
private theorem class_iff (hw : (cand C).WellFormed) {K : IRI} {κ : SortKind}
    (hK : ∀ x, ⟨x, .iri rdf.type, .iri K⟩ ∈ C → kindOfTerm x = κ)
    (hrule : ∀ l x a, kindOfLit l = κ → ⟨x, a, .lit l⟩ ∈ C → ⟨.lit l, .iri rdf.type, .iri K⟩ ∈ C)
    (hκ : κ ≠ .base ∧ κ ≠ .triple) (hrep : ∃ l, kindOfLit l = κ ∧ Term.lit l ∈ D)
    {k : Nat} (hk : k < (cand C).n) :
    (cand C).E ((cand C).sI rdf.type) k ((cand C).sI K) ↔ (cand C).kind k = κ := by
  have hK' : Term.iri K ∈ D := by
    obtain ⟨l, hl, hlD⟩ := hrep
    obtain ⟨t, ht, hto⟩ := hf.litObj' hlD
    exact iri_mem_D (t := ⟨_, _, _⟩) (hrule l t.s t.p hl (by cases t; simp_all)) (.inr (.inr rfl))
  obtain ⟨x, hx, rfl⟩ := sort_term hk
  rw [cand_kind_sortIn C hx, cand_sI hw hf.type_D]
  constructor
  · intro hE
    obtain ⟨t, ht, he⟩ := mem_ext hE
    simp only [Prod.mk.injEq] at he
    obtain ⟨e1, e2, e3⟩ := he
    have hp := sortIn_inj hf.type_D (mem_D_p ht) e1
    have hs := sortIn_inj hx (mem_D_s ht) e2
    rw [cand_sI hw hK'] at e3
    have ho := sortIn_inj hK' (mem_D_o ht) e3
    apply hK
    cases t; simp_all
  · intro hκk
    cases x with
    | iri => exact absurd hκk.symm hκ.1
    | bnode => exact absurd hκk.symm hκ.1
    | triple => exact absurd hκk.symm hκ.2
    | lit l =>
      obtain ⟨t, ht, hto⟩ := hf.litObj' hx
      have h1 := hrule l t.s t.p hκk (by cases t; simp_all)
      rw [cand_sI hw hK']
      exact (cand_E_iff hx hf.type_D hK').2 h1

theorem sortIn_fixed {x : Term} (hx : x ∈ fixedTerms) : τ x = fixedTerms.idxOf x := by
  unfold sortIn sortTerms
  rw [List.idxOf_append, if_pos hx]

theorem sortIn_repCmp : τ (.iri Canonical.repCmp) = 1 := by
  rw [sortIn_fixed hf (by simp [fixedTerms])]; decide

theorem RDFFacts.ipB_iff (hw : (cand C).WellFormed) {k : Nat} (hk : k < (cand C).n) :
    (cand C).ipB k = true ↔ (cand C).E ((cand C).sI rdf.type) k ((cand C).sI rdf.Property) := by
  rw [cand_sI hw hf.type_D, cand_sI hw hf.prop_D, cand_ipB]
  have hk' : k < (sortTerms C).length := by simpa using hk
  simp only [hk', decide_true, Bool.true_and, isPropSort, Bool.or_eq_true, List.any_eq_true,
    beq_iff_eq, List.contains_iff_mem, ← cand_ext, Presentation.E]
  constructor
  · rintro (⟨e, he, rfl⟩ | h)
    · obtain ⟨t, ht, rfl⟩ := mem_ext he
      exact (ext_iff (mem_D_p ht) hf.type_D hf.prop_D).2 (rdfD2_mem hf.closed hf.rdfD2 ht)
    · exact h
  · exact .inr

theorem RDFFacts.holdsI (hw : (cand C).WellFormed) {a : IRI × IRI × IRI}
    (h : ⟨.iri a.1, .iri a.2.1, .iri a.2.2⟩ ∈ C) : (cand C).HoldsI a := by
  have h1 : Term.iri a.1 ∈ D := iri_mem_D (t := ⟨_, _, _⟩) h (.inr (.inl rfl))
  have h2 : Term.iri a.2.1 ∈ D := iri_mem_D (t := ⟨_, _, _⟩) h (.inl rfl)
  have h3 : Term.iri a.2.2 ∈ D := iri_mem_D (t := ⟨_, _, _⟩) h (.inr (.inr rfl))
  unfold Presentation.HoldsI
  rw [cand_sI hw h1, cand_sI hw h2, cand_sI hw h3]
  exact ⟨cand_ipB_pred (t := ⟨_, _, _⟩) h, (ext_iff h1 h2 h3).2 h⟩

-- @tg: implements:: [[openspec:entailment-decision#Decision completeness]] {note: "build_accepted_conditions, RDF"}
/-- The candidate satisfies the RDF conditions. -/
theorem RDFFacts.rdfSorts (hw : (cand C).WellFormed) : (cand C).RDFSorts := by
  have hrep : ∀ x ∈ fixedTerms, x ∈ D := fun x hx => mem_sortTerms_of_fixed hx
  refine ⟨fun k hk => hf.ipB_iff hw hk, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    exact class_iff hf hw hf.typedString (fun l x a hl h => by
        cases l with
        | typed s dt =>
          simp only [kindOfLit] at hl
          split at hl
          · rename_i e; subst e; exact grdfD1String_mem hf.closed hf.grdfD1String h
          · cases hl
        | lang => cases hl
        | dirLang => cases hl)
      ⟨by decide, by decide⟩ ⟨repString, rfl, hrep _ (by simp [fixedTerms])⟩ hk
  · intro k hk
    exact class_iff hf hw hf.typedLang (fun l x a hl h => by
        cases l with
        | typed s dt => simp only [kindOfLit] at hl; split at hl <;> cases hl
        | lang => exact grdfD1Lang_mem hf.closed hf.grdfD1Lang h
        | dirLang => cases hl)
      ⟨by decide, by decide⟩ ⟨repLang, rfl, hrep _ (by simp [fixedTerms])⟩ hk
  · intro k hk
    exact class_iff hf hw hf.typedDirLang (fun l x a hl h => by
        cases l with
        | typed s dt => simp only [kindOfLit] at hl; split at hl <;> cases hl
        | lang => cases hl
        | dirLang => exact grdfD1DirLang_mem hf.closed hf.grdfD1DirLang h)
      ⟨by decide, by decide⟩ ⟨repDir, rfl, hrep _ (by simp [fixedTerms])⟩ hk
  · intro a ha
    exact hf.holdsI hw (axiom_mem hf.closed (hf.axioms a ha))
  · intro k hk
    have hT : (cand C).ipB ((cand C).sI rdf.type) = true := by
      rw [cand_sI hw hf.type_D]; exact cand_ipB_pred (t := ⟨_, _, _⟩) hf.typeProp
    refine ⟨hT, ?_⟩
    rw [cand_sI hw hf.type_D, cand_sI hw hf.prop_D]
    have hcmp : Term.iri Canonical.repCmp ∈ D := hrep _ (by simp [fixedTerms])
    simp only [Presentation.memberSorts, List.mem_cons, List.mem_map, List.mem_filter] at hk
    rcases hk with rfl | ⟨e, ⟨he, hm⟩, rfl⟩
    · show (cand C).E _ 1 _
      rw [← sortIn_repCmp hf]
      exact (ext_iff hcmp hf.type_D hf.prop_D).2 hf.cmpProp
    · obtain ⟨hk, hfe⟩ := mem_indexed he
      have hx : D[e.2] = .iri e.1 := by revert hfe; cases D[e.2] <;> simp [iriOf]
      have hxD : Term.iri e.1 ∈ D := hx ▸ List.getElem_mem hk
      have he2 : e.2 = τ (.iri e.1) := by
        rw [← hx]; exact (sortIn_getElem (sortTerms_nodup C) hk).symm
      rw [he2]
      by_cases hc : e.1 = Canonical.repCmp
      · rw [hc]; exact (ext_iff hcmp hf.type_D hf.prop_D).2 hf.cmpProp
      · have hin : Term.iri e.1 ∈ termsAt C := by
          rcases mem_sortTerms.1 hxD with h | h
          · exfalso
            simp only [fixedTerms, List.mem_cons, List.not_mem_nil, or_false, Term.iri.injEq,
              reduceCtorEq] at h
            rcases h with h | h | h | h | h | h | h
            · rw [h] at hm; revert hm; decide
            · exact hc h
            all_goals simp_all [repTriple]
          · exact h
        exact (ext_iff hxD hf.type_D hf.prop_D).2 (hf.member e.1 hm hc hin)

end

end LeanRDF.Decide
