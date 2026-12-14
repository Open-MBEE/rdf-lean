import LeanRDFDecide.Candidate

/-!
# The candidate, read back

Lemmas that read the fields of `cand C` back as statements about the closure `C`: sorts are
indices of `sortTerms C`, injective on it; `IEXT` is the image of `C`; IRIs, literals and blank
nodes of `sortTerms C` are looked up at their index.
-/

namespace LeanRDF.Decide

open Vocab Model Canonical

/-! ## Lists -/

theorem nodup_dedup {α : Type} [DecidableEq α] : ∀ (l : List α), (dedup l).Nodup
  | [] => by simp [dedup]
  | x :: xs => by
    unfold dedup
    split
    · exact nodup_dedup xs
    · rename_i h; exact List.nodup_cons.2 ⟨h, nodup_dedup xs⟩

/-- A lookup in the indexed entries that a partial map picks out of a list: the index of an
element that maps to the key, when no other element does. -/
theorem lookup_zipIdx_some {α : Type} [BEq α] [LawfulBEq α] (f : Term → Option α)
    (hf : ∀ x y a, f x = some a → f y = some a → x = y) {a : α} {x : Term} (hx : f x = some a) :
    ∀ (D : List Term) (i : Nat), x ∈ D →
      ((D.zipIdx i).filterMap fun e => (f e.1).map (·, e.2)).lookup a = some (i + D.idxOf x)
  | [], _, h => absurd h (List.not_mem_nil)
  | y :: ys, i, h => by
    rw [List.zipIdx_cons, List.filterMap_cons, List.idxOf_cons]
    by_cases hyx : y = x
    · subst hyx
      simp [hx]
    · have hm : x ∈ ys := (List.mem_cons.1 h).resolve_left (Ne.symm hyx)
      have hb : (y == x) = false := by simpa using hyx
      simp only [hb, Bool.false_eq_true, ite_false]
      have ih := lookup_zipIdx_some f hf hx ys (i + 1) hm
      cases hy : f y with
      | none => simp only [Option.map_none]; rw [ih]; congr 1; omega
      | some b =>
        simp only [Option.map_some, List.lookup_cons]
        have hab : (a == b) = false := by
          simp only [beq_eq_false_iff_ne]; intro e; subst e; exact hyx (hf _ _ _ hy hx)
        simp only [hab]; rw [ih]; congr 1; omega

theorem lookup_zipIdx_none {α : Type} [BEq α] [LawfulBEq α] (f : Term → Option α) {a : α} :
    ∀ (D : List Term) (i : Nat), (∀ x ∈ D, f x ≠ some a) →
      ((D.zipIdx i).filterMap fun e => (f e.1).map (·, e.2)).lookup a = none
  | [], _, _ => by simp
  | y :: ys, i, h => by
    rw [List.zipIdx_cons, List.filterMap_cons]
    have ih := lookup_zipIdx_none f ys (i + 1) fun x hx => h x (.tail _ hx)
    cases hy : f y with
    | none => simpa using ih
    | some b =>
      simp only [Option.map_some, List.lookup_cons]
      have hab : (a == b) = false := by
        simp only [beq_eq_false_iff_ne]; intro e; subst e; exact h y (.head _) hy
      simpa [hab] using ih

/-! ## The sort terms -/

theorem fixedTerms_nodup : fixedTerms.Nodup := by decide

theorem sortTerms_nodup (C : List Triple) : (sortTerms C).Nodup := by
  unfold sortTerms
  rw [List.nodup_append]
  refine ⟨fixedTerms_nodup, by rw [dedupX_eq]; exact nodup_dedup _, ?_⟩
  intro a ha b hb e
  subst e
  rw [dedupX_eq, mem_dedup, List.mem_filter] at hb
  exact absurd ha (by simpa using hb.2)

theorem mem_sortTerms_of_termsAt {C : List Triple} {x : Term} (h : x ∈ termsAt C) :
    x ∈ sortTerms C := by
  unfold sortTerms
  by_cases hx : x ∈ fixedTerms
  · exact List.mem_append_left _ hx
  · refine List.mem_append_right _ ?_
    rw [dedupX_eq, mem_dedup, List.mem_filter]
    exact ⟨h, by simpa using hx⟩

theorem mem_termsAt {C : List Triple} {t : Triple} (ht : t ∈ C) :
    t.s ∈ termsAt C ∧ t.p ∈ termsAt C ∧ t.o ∈ termsAt C := by
  unfold termsAt
  refine ⟨?_, ?_, ?_⟩ <;> exact List.mem_flatMap.2 ⟨t, ht, by simp⟩

theorem mem_sortTerms_of_fixed {C : List Triple} {x : Term} (h : x ∈ fixedTerms) :
    x ∈ sortTerms C := List.mem_append_left _ h

/-- Every term of `sortTerms C` is a representative or a term at a position of `C`. -/
theorem mem_sortTerms {C : List Triple} {x : Term} :
    x ∈ sortTerms C ↔ x ∈ fixedTerms ∨ x ∈ termsAt C := by
  unfold sortTerms
  rw [List.mem_append, dedupX_eq, mem_dedup, List.mem_filter]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact .inl h
    · by_cases hx : x ∈ fixedTerms
      · exact .inl hx
      · exact .inr ⟨h, by simpa using hx⟩

/-- The sort of a term of `sortTerms C` is below the number of sorts. -/
theorem sortIn_lt {D : List Term} {x : Term} (h : x ∈ D) : sortIn D x < D.length :=
  List.idxOf_lt_length_of_mem h

/-- Sorts are injective on the sort terms. -/
theorem sortIn_inj {D : List Term} {x y : Term} (hx : x ∈ D) (hy : y ∈ D)
    (h : sortIn D x = sortIn D y) : x = y := by
  unfold sortIn at h
  have hx' := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx)
  have hy' := List.getElem_idxOf (List.idxOf_lt_length_of_mem hy)
  simp only [h] at hx'
  exact hx'.symm.trans hy'

/-- The term of a sort. -/
theorem getElem_sortIn {D : List Term} {x : Term} (h : x ∈ D) :
    D[sortIn D x]'(sortIn_lt h) = x := List.getElem_idxOf _

/-- The sort of the term at an index, for a list without repetitions. -/
theorem sortIn_getElem {D : List Term} (hd : D.Nodup) {k : Nat} (hk : k < D.length) :
    sortIn D D[k] = k := by
  have h1 : sortIn D D[k] < D.length := sortIn_lt (List.getElem_mem hk)
  have h2 : D[sortIn D D[k]] = D[k] := getElem_sortIn (List.getElem_mem hk)
  exact (hd.getElem_inj).1 h2

end LeanRDF.Decide

namespace LeanRDF.Decide

open Vocab Model Canonical

/-! ## The fields of the candidate -/

section
variable (C : List Triple)

theorem lookup_indexed_some {α : Type} [BEq α] [LawfulBEq α] {f : Term → Option α}
    (hf : ∀ x y a, f x = some a → f y = some a → x = y) {D : List Term} {x : Term} {a : α}
    (hx : f x = some a) (hm : x ∈ D) : (indexed f D).lookup a = some (sortIn D x) := by
  unfold indexed sortIn
  rw [lookup_zipIdx_some f hf hx D 0 hm, Nat.zero_add]

theorem lookup_indexed_none {α : Type} [BEq α] [LawfulBEq α] {f : Term → Option α}
    {D : List Term} {a : α} (h : ∀ x ∈ D, f x ≠ some a) : (indexed f D).lookup a = none :=
  lookup_zipIdx_none f D 0 h

theorem iriOf_inj : ∀ x y a, iriOf x = some a → iriOf y = some a → x = y := by
  intro x y a hx hy; cases x <;> cases y <;> simp_all [iriOf]
theorem litOf_inj : ∀ x y a, litOf x = some a → litOf y = some a → x = y := by
  intro x y a hx hy; cases x <;> cases y <;> simp_all [litOf]
theorem bnodeOf_inj : ∀ x y a, bnodeOf x = some a → bnodeOf y = some a → x = y := by
  intro x y a hx hy; cases x <;> cases y <;> simp_all [bnodeOf]

@[simp] theorem cand_n : (cand C).n = (sortTerms C).length := by
  simp [cand, Presentation.n]

theorem cand_kind {k : Nat} (hk : k < (sortTerms C).length) :
    (cand C).kind k = kindOfTerm (sortTerms C)[k] := by
  simp [cand, Presentation.kind, hk]

theorem cand_kind_sortIn {x : Term} (hx : x ∈ sortTerms C) :
    (cand C).kind (sortIn (sortTerms C) x) = kindOfTerm x := by
  rw [cand_kind C (sortIn_lt hx), getElem_sortIn hx]

theorem cand_irB (k : Nat) : (cand C).irB k = decide (k < (sortTerms C).length) := by
  by_cases hk : k < (sortTerms C).length <;> simp [cand, Presentation.irB, hk]

theorem cand_ipB (k : Nat) : (cand C).ipB k =
    (decide (k < (sortTerms C).length) && isPropSort (sortTerms C) (extOf (sortTerms C) C) k) := by
  by_cases hk : k < (sortTerms C).length <;> simp [cand, Presentation.ipB, hk]

@[simp] theorem cand_ext : (cand C).ext = extOf (sortTerms C) C := rfl

theorem mem_extOf {D : List Term} {e : Nat × Nat × Nat} :
    e ∈ extOf D C ↔ ∃ t ∈ C, e = (sortIn D t.p, sortIn D t.s, sortIn D t.o) := by
  unfold extOf
  rw [dedupX_eq, mem_dedup, List.mem_map]
  exact ⟨fun ⟨t, ht, he⟩ => ⟨t, ht, he.symm⟩, fun ⟨t, ht, he⟩ => ⟨t, ht, he.symm⟩⟩

theorem cand_iris_lookup {i : IRI} :
    (cand C).iris.lookup i = if .iri i ∈ sortTerms C then some (sortIn (sortTerms C) (.iri i))
      else none := by
  split
  · rename_i hm; exact lookup_indexed_some iriOf_inj (x := .iri i) rfl hm
  · rename_i hm
    refine lookup_indexed_none ?_
    intro x _ hx; cases x <;> simp_all [iriOf]

theorem cand_iriIdx (i : IRI) : (cand C).iriIdx i =
    if .iri i ∈ sortTerms C then sortIn (sortTerms C) (.iri i)
    else if isMemberIri i then 1 else 0 := by
  unfold Presentation.iriIdx
  rw [cand_iris_lookup]
  by_cases hm : Term.iri i ∈ sortTerms C <;> simp [hm, cand]

theorem cand_iriIdx_mem {i : IRI} (h : .iri i ∈ sortTerms C) :
    (cand C).iriIdx i = sortIn (sortTerms C) (.iri i) := by
  rw [cand_iriIdx, ite_eq_left_iff.2 (fun h' => absurd h h')]

theorem cand_overrides_lookup {l : Literal} :
    (cand C).overrides.lookup l = if .lit l ∈ sortTerms C then some (sortIn (sortTerms C) (.lit l))
      else none := by
  split
  · rename_i hm; exact lookup_indexed_some litOf_inj (x := .lit l) rfl hm
  · rename_i hm
    refine lookup_indexed_none ?_
    intro x _ hx; cases x <;> simp_all [litOf]

theorem cand_assign_lookup {b : BlankNode} :
    (cand C).assign.lookup b = if .bnode b ∈ sortTerms C then some (sortIn (sortTerms C) (.bnode b))
      else none := by
  split
  · rename_i hm; exact lookup_indexed_some bnodeOf_inj (x := .bnode b) rfl hm
  · rename_i hm
    refine lookup_indexed_none ?_
    intro x _ hx; cases x <;> simp_all [bnodeOf]

end

/-! ## Well-formedness -/

theorem mem_indexed {α : Type} {f : Term → Option α} {D : List Term} {e : α × Nat}
    (h : e ∈ indexed f D) : ∃ hk : e.2 < D.length, f D[e.2] = some e.1 := by
  unfold indexed at h
  rw [List.mem_filterMap] at h
  obtain ⟨⟨x, k⟩, hxk, he⟩ := h
  rw [List.mem_zipIdx_iff_getElem?] at hxk
  obtain ⟨hk, hx⟩ := List.getElem?_eq_some_iff.1 hxk
  cases hf : f x with
  | none => simp [hf] at he
  | some a =>
    simp only [hf, Option.map_some, Option.some.injEq] at he
    subst he
    exact ⟨hk, by simpa [hx] using hf⟩

theorem mem_indexed_of {α : Type} {f : Term → Option α} {D : List Term} {k : Nat}
    (hk : k < D.length) {a : α} (h : f D[k] = some a) : (a, k) ∈ indexed f D := by
  unfold indexed
  rw [List.mem_filterMap]
  refine ⟨(D[k], k), ?_, by simp [h]⟩
  rw [List.mem_zipIdx_iff_getElem?]
  simp [hk]

theorem normLit_of_normal {l : Literal} (h : litNormal l = true) : normLit l = l := by
  cases l with
  | typed => rfl
  | lang s t => simp only [litNormal, beq_iff_eq] at h; simp [normLit, h]
  | dirLang s t d => simp only [litNormal, beq_iff_eq] at h; simp [normLit, h]

/-- Every literal among the sort terms is a value. -/
def LitsNormal (C : List Triple) : Prop := ∀ l, Term.lit l ∈ sortTerms C → litNormal l = true

theorem fixed_getElem (C : List Triple) (k : Nat) (hk : k < 7) :
    (sortTerms C)[k]'(by have : fixedTerms.length = 7 := rfl; unfold sortTerms; simp; omega) =
      fixedTerms[k] := by
  unfold sortTerms
  exact List.getElem_append_left (by simp [fixedTerms]; omega)

theorem cand_wellFormed {C : List Triple} (hl : LitsNormal C) : (cand C).WellFormed := by
  have hn : 7 ≤ (sortTerms C).length := by
    unfold sortTerms; simp [fixedTerms]
  have hd := sortTerms_nodup C
  have kfix : ∀ k (hk : k < 7), (cand C).kind k = kindOfTerm fixedTerms[k] := fun k hk => by
    rw [cand_kind C (by omega), fixed_getElem C k hk]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- zero
    refine ⟨by rw [cand_n]; omega, ?_, by rw [cand_irB]; simp only [decide_eq_true_eq]; omega⟩
    rw [kfix 0 (by omega)]; rfl
  · -- IRIs
    intro k hk
    simp only [Presentation.iriSorts, List.mem_cons, List.mem_map] at hk
    rcases hk with rfl | rfl | ⟨e, he, rfl⟩
    · refine ⟨by show 0 < _; rw [cand_n]; omega, by rw [show (cand C).defaultIri = 0 from rfl, kfix 0 (by omega)]; rfl,
        .inl ?_⟩
      rw [show (cand C).defaultIri = 0 from rfl, cand_irB]; simp only [decide_eq_true_eq]; omega
    · refine ⟨by show 1 < _; rw [cand_n]; omega, by rw [show (cand C).defaultCmp = 1 from rfl, kfix 1 (by omega)]; rfl,
        .inl ?_⟩
      rw [show (cand C).defaultCmp = 1 from rfl, cand_irB]; simp only [decide_eq_true_eq]; omega
    · obtain ⟨hk, hf⟩ := mem_indexed he
      refine ⟨by simpa using hk, ?_, .inl (by simpa [cand_irB] using hk)⟩
      rw [cand_kind C hk]
      revert hf; cases (sortTerms C)[e.2] <;> simp [iriOf, kindOfTerm]
  · -- literal defaults (no value kinds over D₀)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, nofun⟩
    · rw [show (cand C).strSort = 2 from rfl, kfix 2 (by omega)]; rfl
    · rw [show (cand C).langSort = 3 from rfl, kfix 3 (by omega)]; rfl
    · rw [show (cand C).dirSort = 4 from rfl, kfix 4 (by omega)]; rfl
    · rw [show (cand C).otherSort = 5 from rfl, kfix 5 (by omega)]; rfl
    · intro k hk
      simp only [Presentation.litDefaults, cand, List.mem_cons, List.not_mem_nil, or_false] at hk
      rw [cand_irB]; simp only [decide_eq_true_eq]; omega
  · -- triple sorts
    intro k hk
    simp only [Presentation.tripleSortList, cand, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hk
    subst hk
    exact ⟨by rw [kfix 6 (by omega)]; rfl, by rw [cand_irB]; simp only [decide_eq_true_eq]; omega⟩
  · exact ⟨by simp [cand], by simp [cand]⟩
  · -- overrides
    intro e he
    obtain ⟨hk, hf⟩ := mem_indexed he
    have hx : (sortTerms C)[e.2] = .lit e.1 := by
      revert hf; cases (sortTerms C)[e.2] <;> simp [litOf]
    refine ⟨hl _ (hx ▸ List.getElem_mem hk), ?_, by simpa [cand_irB] using hk⟩
    rw [cand_kind C hk, hx]; rfl
  · -- every literal sort is used
    intro k hk h1 h2
    simp only [cand_n] at hk
    rw [cand_kind C hk] at h1 h2
    cases hx : (sortTerms C)[k] with
    | iri => rw [hx] at h1; exact absurd rfl h1
    | bnode => rw [hx] at h1; exact absurd rfl h1
    | triple => rw [hx] at h2; exact absurd rfl h2
    | lit l => exact .inr ⟨(l, k), mem_indexed_of (f := litOf) hk (by simp [hx, litOf]), rfl⟩
  · -- IEXT
    intro e he
    obtain ⟨t, ht, rfl⟩ := (mem_extOf C).1 he
    have hm := mem_termsAt ht
    have hp := sortIn_lt (mem_sortTerms_of_termsAt hm.2.1)
    refine ⟨?_, by simpa [cand_irB] using sortIn_lt (mem_sortTerms_of_termsAt hm.1),
      by simpa [cand_irB] using sortIn_lt (mem_sortTerms_of_termsAt hm.2.2)⟩
    rw [cand_ipB]
    simp only [hp, decide_true, Bool.true_and, isPropSort, Bool.or_eq_true, List.any_eq_true]
    exact .inl ⟨_, he, by simp⟩
  · -- blank nodes
    intro e he
    obtain ⟨hk, hf⟩ := mem_indexed he
    refine ⟨by simpa using hk, ?_, by simpa [cand_irB] using hk⟩
    rw [cand_kind C hk]
    revert hf; cases (sortTerms C)[e.2] <;> simp [bnodeOf, kindOfTerm]

/-! ## Denotations -/

section
variable {C : List Triple}

theorem cand_sden_iri (hw : (cand C).WellFormed) (σ : BlankNode → Nat) {i : IRI}
    (h : Term.iri i ∈ sortTerms C) :
    (cand C).sden σ (.iri i) = some (sortIn (sortTerms C) (.iri i)) := by
  show some ((cand C).sortOf ((cand C).IS i)) = _
  rw [Presentation.sortOf_IS hw, cand_iriIdx_mem C h]

theorem cand_sden_lit (hl : LitsNormal C) (σ : BlankNode → Nat) {l : Literal}
    (h : Term.lit l ∈ sortTerms C) :
    (cand C).sden σ (.lit l) = some (sortIn (sortTerms C) (.lit l)) := by
  have hn := hl l h
  show (if litDenotes l then some ((cand C).sortOfLit (normLit l)) else none) = _
  rw [if_pos (litDenotes_of_normal hn), normLit_of_normal hn]
  unfold Presentation.sortOfLit
  rw [if_pos hn, cand_overrides_lookup, if_pos h]
  rfl

theorem cand_assignSort {b : BlankNode} (h : Term.bnode b ∈ sortTerms C) :
    (cand C).assignSort b = sortIn (sortTerms C) (.bnode b) := by
  unfold Presentation.assignSort
  rw [cand_assign_lookup, if_pos h]
  rfl

/-- A basic term among the sort terms denotes its sort, blank nodes through `assignSort`. -/
theorem cand_sden_assign (hw : (cand C).WellFormed) (hl : LitsNormal C) {x : Term}
    (hx : x ∈ sortTerms C) (hb : x.Basic) :
    (cand C).sden (cand C).assignSort x = some (sortIn (sortTerms C) x) := by
  cases x with
  | iri i => exact cand_sden_iri hw _ hx
  | bnode b => show some _ = _; rw [cand_assignSort hx]
  | lit l => exact cand_sden_lit hl _ hx
  | triple => exact absurd hb id

theorem cand_ipB_pred {t : Triple} (ht : t ∈ C) :
    (cand C).ipB (sortIn (sortTerms C) t.p) = true := by
  have hp := sortIn_lt (mem_sortTerms_of_termsAt (mem_termsAt ht).2.1)
  rw [cand_ipB]
  simp only [hp, decide_true, Bool.true_and, isPropSort, Bool.or_eq_true, List.any_eq_true]
  exact .inl ⟨_, (mem_extOf C).2 ⟨t, ht, rfl⟩, by simp⟩

-- @tg: implements:: [[openspec:entailment-decision#Decision completeness]] {note: "build_dataHolds"}
/-- Every basic triple of the closure holds in the candidate. -/
theorem cand_dataHolds (hw : (cand C).WellFormed) (hl : LitsNormal C) {g : Graph}
    (hg : ∀ t ∈ g, t ∈ C) (hb : g.Basic) : (cand C).DataHolds g := by
  intro t ht
  have ht' := Graph.mem_toList.1 ht
  have hc := hg t ht'
  have hm := mem_termsAt hc
  obtain ⟨b1, b2, b3⟩ := hb t ht'
  unfold Presentation.sHolds
  rw [cand_sden_assign hw hl (mem_sortTerms_of_termsAt hm.1) b1,
    cand_sden_assign hw hl (mem_sortTerms_of_termsAt hm.2.1) b2,
    cand_sden_assign hw hl (mem_sortTerms_of_termsAt hm.2.2) b3]
  simp only [cand_ipB_pred hc, Bool.true_and, List.contains_iff_mem, cand_ext]
  exact (mem_extOf C).2 ⟨t, hc, rfl⟩

end

end LeanRDF.Decide
