module
public import LeanRDFShacl.ValidateSchema

@[expose] public section

/-!
# The schema validator is correct

`compResultsR_nil`: a component has no results exactly when `CompHoldsR` holds with the
readings given to it, so `violB` is `violOp` (`violB_iff`). On a set of pairs closed under the
pairs a typing reads (`Closed`), the operators restricted to the set are exact
(`violOp_le_onU`), and so are their least fixpoints computed by iteration (`lfpB_spec`):
`stableB`, `certainB` and the possible violations compute `stable`, `certain` and `possible`
there. The pairs reached from the focus pairs are such a set, computed by `closureL` within the
domain, so `typingB_eq` and the report theorems `validateSchema_conforms`,
`validateSchema_sound` and `validateSchema_undetermined` follow.
-/

namespace LeanRDF.Shacl

open Vocab

/-! ## Components -/

section Comp

variable {G : Graph} (X : GIdx G)

theorem oneB_iff (pB nB : Term → Nat → Bool) : ∀ (js : List Nat) (v : Term),
    oneB pB nB js v = true ↔ OneR (fun v j => pB v j = true) (fun v j => nB v j = true) js v
  | [], v => by simp [oneB, OneR]
  | j :: js, v => by
    rw [oneB, OneR, ← oneB_iff pB nB js v]
    simp

theorem compResultsR_nil (k : Ctx) (pB nB : Term → Nat → Bool) : ∀ (c : RComponent) (x : Term),
    compResultsR X k pB nB c x = [] ↔
      CompHoldsR G (fun v j => pB v j = true) (fun v j => nB v j = true) k.path c x
  | .test t, x => by
    rw [compResultsR, CompHoldsR]; exact filter_vals X fun v => by simp
  | .class_ c, x => by
    rw [compResultsR, CompHoldsR]; exact filter_vals X fun v => by simp [instB_iff]
  | .minCount n, x => by
    rw [compResultsR, CompHoldsR, if_nil, Nat.not_lt,
      count_ge (vals_nodup X _ _) (fun y => mem_vals X)]
  | .maxCount n, x => by
    rw [compResultsR, CompHoldsR, if_nil, Nat.not_lt,
      count_le (vals_nodup X _ _) (fun y => mem_vals X)]
  | .uniqueLang, x => by
    rw [compResultsR, CompHoldsR, List.map_eq_nil_iff, dupLangs_nil]
    exact ⟨fun h y z hy hz => h y ((mem_vals X).2 hy) z ((mem_vals X).2 hz),
      fun h y hy z hz => h y z ((mem_vals X).1 hy) ((mem_vals X).1 hz)⟩
  | .equals p, x => by
    simp only [compResultsR, CompHoldsR, List.map_eq_nil_iff, List.append_eq_nil_iff,
      List.filter_eq_nil_iff, Bool.not_eq_true, Bool.not_eq_false', List.contains_iff_mem, mem_pred]
    constructor
    · rintro ⟨h1, h2⟩ v
      exact ⟨fun hv => h1 v ((mem_vals X).2 hv), fun hv => (mem_vals X).1 (h2 v hv)⟩
    · intro h
      exact ⟨fun v hv => (h v).1 ((mem_vals X).1 hv), fun v hv => (mem_vals X).2 ((h v).2 hv)⟩
  | .disjoint p, x => by
    rw [compResultsR, CompHoldsR]; exact filter_vals X fun v => by simp
  | .lessThan p, x => by
    simp only [compResultsR, CompHoldsR, List.map_eq_nil_iff, List.flatMap_eq_nil_iff,
      List.filter_eq_nil_iff, Bool.not_eq_true, Bool.not_eq_false', mem_pred]
    exact ⟨fun h v w hv hw => h v ((mem_vals X).2 hv) w hw,
      fun h v hv w hw => h v w ((mem_vals X).1 hv) hw⟩
  | .lessThanOrEquals p, x => by
    simp only [compResultsR, CompHoldsR, List.map_eq_nil_iff, List.flatMap_eq_nil_iff,
      List.filter_eq_nil_iff, Bool.not_eq_true, Bool.not_eq_false', mem_pred]
    exact ⟨fun h v w hv hw => h v ((mem_vals X).2 hv) w hw,
      fun h v hv w hw => h v w ((mem_vals X).1 hv) hw⟩
  | .not j, x => by
    rw [compResultsR, CompHoldsR]; exact filter_vals X fun v => by simp
  | .and js, x => by
    rw [compResultsR, CompHoldsR]; exact filter_vals X fun v => by simp [List.all_eq_true]
  | .or js, x => by
    rw [compResultsR, CompHoldsR]; exact filter_vals X fun v => by simp [List.any_eq_true]
  | .xone js, x => by
    rw [compResultsR, CompHoldsR]
    exact filter_vals X fun v => by rw [Bool.not_eq_false', oneB_iff]
  | .node j, x => by
    rw [compResultsR, CompHoldsR]; exact filter_vals X fun v => by simp
  | .property j, x => by
    rw [compResultsR, CompHoldsR]; exact filter_vals X fun v => by simp
  | .qualifiedMin j n sibs, x => by
    rw [compResultsR, CompHoldsR, if_nil, Nat.not_lt]
    refine count_ge ((vals_nodup X _ _).sublist List.filter_sublist) (fun y => ?_) n
    simp [List.mem_filter, mem_vals X, List.all_eq_true]
  | .qualifiedMax j n sibs, x => by
    rw [compResultsR, CompHoldsR, if_nil, Nat.not_lt]
    refine count_le ((vals_nodup X _ _).sublist List.filter_sublist) (fun y => ?_) n
    simp [List.mem_filter, mem_vals X, List.all_eq_true]
  | .closed allowed, x => by
    have hc : ∀ v, ((X.bySubj.get.getD v []).filter fun t => !allowedB allowed t.p) =
        G.toList.filter fun t => t.s == v && !allowedB allowed t.p := fun v => by
      rw [X.bySubj_eq, List.filter_filter]
      congr 1; funext t; exact Bool.and_comm _ _
    simp only [compResultsR, hc, CompHoldsR, List.flatMap_eq_nil_iff, List.map_eq_nil_iff,
      List.filter_eq_nil_iff, Graph.mem_toList, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      not_and, Bool.not_eq_false]
    constructor
    · intro h v hv p o ht
      have := h v ((mem_vals X).2 hv) ⟨v, p, o⟩ ht rfl
      exact allowedB_iff.1 (by simpa using this)
    · intro h v hv t ht hs
      obtain ⟨s', p, o⟩ := t
      simp only at hs; subst hs
      have := allowedB_iff.2 (h _ ((mem_vals X).1 hv) p o ht)
      simpa using this
  | .hasValue t, x => by
    rw [compResultsR, CompHoldsR]
    by_cases h : (vals X k.path x).contains t = true
    · simp only [h, ↓reduceIte]
      exact iff_of_true trivial ((mem_vals X).1 (List.contains_iff_mem.1 h))
    · have h' : (vals X k.path x).contains t = false := by simpa using h
      simp only [h', Bool.false_eq_true, ↓reduceIte]
      exact iff_of_false (by simp) fun hv => h (List.contains_iff_mem.2 ((mem_vals X).2 hv))

/-- A component's results name the shape, the component and the focus node. -/
theorem compResultsR_own {k : Ctx} {pB nB : Term → Nat → Bool} {c : RComponent} {x : Term}
    {r : Result} (h : r ∈ compResultsR X k pB nB c x) :
    r.source = k.id ∧ r.component = c.iri ∧ r.focus = x := by
  cases c <;> simp only [compResultsR] at h
  all_goals first
    | (obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; exact ⟨rfl, rfl, rfl⟩)
    | (obtain ⟨_, _, h⟩ := List.mem_flatMap.1 h
       obtain ⟨_, _, rfl⟩ := List.mem_map.1 h; exact ⟨rfl, rfl, rfl⟩)
    | (split at h
       · rw [List.mem_singleton] at h; subst h; exact ⟨rfl, rfl, rfl⟩
       · exact absurd h List.not_mem_nil)
    | (split at h
       · exact absurd h List.not_mem_nil
       · rw [List.mem_singleton] at h; subst h; exact ⟨rfl, rfl, rfl⟩)

/-- `violB` is the violation operator with the readings it is given. -/
theorem violB_iff (σ : Schema) (B W : Term → Nat → Bool) (x : Term) (i : Nat) :
    violB X σ (fun v j => !B v j) (fun v j => !W v j) x i = true ↔
      violOp G σ (fun v j => B v j = true) (fun v j => W v j = true) x i := by
  have e1 : (fun v j => (!B v j) = true) = (fun v j => ¬ B v j = true) := by funext v j; simp
  have e2 : (fun v j => (!W v j) = true) = (fun v j => ¬ W v j = true) := by funext v j; simp
  have hc : ∀ c, (!(compResultsR X (σ.get i).ctx (fun v j => !B v j) (fun v j => !W v j) c x).isEmpty)
      = true ↔ ¬ CompHoldsR G (fun v j => ¬ B v j = true) (fun v j => ¬ W v j = true) (σ.get i).path c x := by
    intro c
    rw [← e1, ← e2]
    have := compResultsR_nil X (σ.get i).ctx (fun v j => !B v j) (fun v j => !W v j) c x
    rw [show (σ.get i).ctx.path = (σ.get i).path from rfl] at this
    rw [← this]
    simp
  simp only [violB, violOp, Bool.and_eq_true, List.any_eq_true, hc]
  simp

end Comp

/-! ## Finite assignments and their least fixpoints -/

section Loop

variable (U : List (Term × Nat))

/-- A well-formed finite assignment on `U`: its pairs are in `U` and it counts them. -/
def BSet.WF (B : BSet) : Prop :=
  (∀ x i, B.mem x i = true → (x, i) ∈ U) ∧ B.count = (U.filter fun p => B.mem p.1 p.2).length

theorem mem_matB {f : Term → Nat → Bool} {x : Term} {i : Nat} :
    (matB U f).mem x i = true ↔ (x, i) ∈ U ∧ f x i = true := by
  simp [matB, BSet.mem, Std.HashSet.contains_ofList, List.mem_filter]

theorem wf_matB (f : Term → Nat → Bool) : (matB U f).WF U := by
  refine ⟨fun x i h => ((mem_matB U).1 h).1, ?_⟩
  show (U.filter fun p => f p.1 p.2).length = _
  congr 1
  apply List.filter_congr
  intro p hp
  have := (mem_matB U (f := f) (x := p.1) (i := p.2))
  cases h : f p.1 p.2
  · cases h' : (matB U f).mem p.1 p.2
    · rfl
    · rw [this.1 h'|>.2] at h; exact absurd h (by decide)
  · exact (this.2 ⟨hp, h⟩).symm

theorem mem_empty {x : Term} {i : Nat} : BSet.empty.mem x i = false := by
  simp [BSet.empty, BSet.mem]

theorem wf_empty : BSet.empty.WF U :=
  ⟨fun x i h => by rw [mem_empty] at h; exact absurd h Bool.false_ne_true,
    by
      show 0 = _
      rw [eq_comm, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro p _; simp [BSet.empty, BSet.mem]⟩

/-- The Prop reading of a finite assignment. -/
abbrev BSet.toA (B : BSet) : Assign := fun x i => B.mem x i = true

theorem count_le_length {B : BSet} (h : B.WF U) : B.count ≤ U.length := by
  rw [h.2]; exact List.length_filter_le _ _

theorem fixLoop_spec (next : BSet → BSet) (Ψ : Assign → Assign) (hm : Monotone' Ψ)
    (hnext : ∀ B, B.WF U → (next B).WF U ∧ ∀ x i, (next B).mem x i = true ↔ Ψ B.toA x i) :
    ∀ (n : Nat) (B : BSet), B.WF U → (∀ x i, B.mem x i = true → lfp Ψ x i) →
      (∀ x i, B.mem x i = true → (next B).mem x i = true) → U.length < n + B.count →
        (fixLoop next n B).WF U ∧ ∀ x i, (fixLoop next n B).mem x i = true ↔ lfp Ψ x i
  | 0, B, hB, _, _, hn => absurd (count_le_length U hB) (by omega)
  | n + 1, B, hB, hlo, hup, hn => by
    obtain ⟨hB', hiff⟩ := hnext B hB
    simp only [fixLoop]
    split
    · next heq =>
      refine ⟨hB, fun x i => ⟨hlo x i, fun h => ?_⟩⟩
      have hsub : ∀ a ∈ U, (next B).mem a.1 a.2 = true → B.mem a.1 a.2 = true :=
        Schema.eq_of_length_filter_eq (fun a _ => hup a.1 a.2) (by rw [← hB.2, ← hB'.2, heq])
      refine lfp_le (V := B.toA) (fun y j hy => ?_) h
      have := (hiff y j).2 hy
      exact hsub (y, j) (hB'.1 y j this) this
    · next hne =>
      have hlo' : ∀ x i, (next B).mem x i = true → lfp Ψ x i := fun x i h =>
        lfp_unfold hm (hm _ _ hlo x i ((hiff x i).1 h))
      have hup' : ∀ x i, (next B).mem x i = true → (next (next B)).mem x i = true := fun x i h =>
        ((hnext (next B) hB').2 x i).2 (hm _ _ hup x i ((hiff x i).1 h))
      have hlt : B.count < (next B).count := by
        rw [hB.2, hB'.2]
        have hle := Schema.length_filter_le_of_imp (l := U) (p := fun p => B.mem p.1 p.2)
          (q := fun p => (next B).mem p.1 p.2) (fun a _ => hup a.1 a.2)
        rw [hB.2, hB'.2] at hne
        omega
      exact fixLoop_spec next Ψ hm hnext n (next B) hB' hlo' hup' (by omega)

/-- The computed least fixpoint is the least fixpoint, when `next` computes `Ψ`. -/
theorem lfpB_spec (next : BSet → BSet) (Ψ : Assign → Assign) (hm : Monotone' Ψ)
    (hnext : ∀ B, B.WF U → (next B).WF U ∧ ∀ x i, (next B).mem x i = true ↔ Ψ B.toA x i) :
    (lfpB U next).WF U ∧ ∀ x i, (lfpB U next).mem x i = true ↔ lfp Ψ x i :=
  fixLoop_spec U next Ψ hm hnext _ _ (wf_empty U)
    (fun x i h => by rw [mem_empty] at h; exact absurd h Bool.false_ne_true)
    (fun x i h => by rw [mem_empty] at h; exact absurd h Bool.false_ne_true)
    (by simp [BSet.empty])

end Loop

/-! ## Locality -/

section Local

variable (G : Graph) (σ : Schema) (U : List (Term × Nat))

/-- `U` holds every pair the violation of a pair of `U` reads: each value node of the pair's
focus node with each shape a component refers to. -/
def Closed : Prop :=
  ∀ x i, (x, i) ∈ U → ∀ c ∈ (σ.get i).comps, ∀ v, VN G (σ.get i).path x v →
    ∀ j p, (j, p) ∈ c.refs → (v, j) ∈ U

/-- The operator restricted to `U`. -/
def onU (Φ : Assign → Assign) : Assign → Assign := fun A x i => (x, i) ∈ U ∧ Φ A x i

/-- On `U`, the operator reads its argument on `U` only. -/
def LocalOn (Φ : Assign → Assign) : Prop :=
  ∀ A A' : Assign, (∀ x i, (x, i) ∈ U → (A x i ↔ A' x i)) → ∀ x i, (x, i) ∈ U → (Φ A x i ↔ Φ A' x i)

variable {G σ U}

theorem onU_monotone {Φ : Assign → Assign} (hm : Monotone' Φ) : Monotone' (onU U Φ) :=
  fun V V' h x i hx => ⟨hx.1, hm V V' h x i hx.2⟩

/-- On `U`, the least fixpoint of a local operator is that of its restriction to `U`. -/
theorem lfp_onU {Φ : Assign → Assign} (hm : Monotone' Φ) (hl : LocalOn U Φ) {x : Term} {i : Nat}
    (hx : (x, i) ∈ U) : lfp Φ x i ↔ lfp (onU U Φ) x i := by
  have hle : ∀ y j, lfp (onU U Φ) y j → lfp Φ y j := fun y j h =>
    lfp_le (V := lfp Φ) (fun z k hz => lfp_unfold hm hz.2) h
  constructor
  · intro h
    let V : Assign := fun y j => ((y, j) ∈ U ∧ lfp (onU U Φ) y j) ∨ ((y, j) ∉ U ∧ lfp Φ y j)
    have hVle : ∀ y j, V y j → lfp Φ y j := fun y j h =>
      h.elim (fun h => hle y j h.2) (fun h => h.2)
    have hpre : ∀ y j, Φ V y j → V y j := by
      intro y j hy
      by_cases hU : (y, j) ∈ U
      · refine .inl ⟨hU, ?_⟩
        have hagree : ∀ z k, (z, k) ∈ U → (V z k ↔ lfp (onU U Φ) z k) := fun z k hz =>
          ⟨fun h => h.elim (fun h => h.2) (fun h => absurd hz h.1), fun h => .inl ⟨hz, h⟩⟩
        exact lfp_unfold (onU_monotone hm) ⟨hU, (hl _ _ hagree y j hU).1 hy⟩
      · exact .inr ⟨hU, lfp_unfold hm (hm V _ hVle y j hy)⟩
    have := lfp_le (V := V) hpre h
    exact this.elim (fun h => h.2) (fun h => absurd hx h.1)
  · exact hle x i

/-- Restrictions that agree on `U` have the same least fixpoint. -/
theorem lfp_onU_congr {Φ Φ' : Assign → Assign}
    (h : ∀ A x i, (x, i) ∈ U → (Φ A x i ↔ Φ' A x i)) : lfp (onU U Φ) = lfp (onU U Φ') := by
  have : onU U Φ = onU U Φ' := by
    funext A x i
    exact propext ⟨fun hx => ⟨hx.1, (h A x i hx.1).1 hx.2⟩, fun hx => ⟨hx.1, (h A x i hx.1).2 hx.2⟩⟩
  rw [this]

theorem violOp_local (hU : Closed G σ U) {V W V' W' : Assign}
    (hV : ∀ x i, (x, i) ∈ U → (V x i ↔ V' x i)) (hW : ∀ x i, (x, i) ∈ U → (W x i ↔ W' x i))
    {x : Term} {i : Nat} (hx : (x, i) ∈ U) : violOp G σ V W x i ↔ violOp G σ V' W' x i := by
  have pos : ∀ {c : RComponent} {j : Nat}, j ∈ c.posRefs → ∃ p, (j, p) ∈ c.refs := fun h =>
    (RComp.mem_posRefs.1 h).elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
  have neg : ∀ {c : RComponent} {j : Nat}, j ∈ c.negRefs → ∃ p, (j, p) ∈ c.refs := fun h =>
    (RComp.mem_negRefs.1 h).elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
  constructor
  · exact violOp_le_on
      (fun c hc v hv j hj h => let ⟨p, hp⟩ := pos hj; (hV v j (hU x i hx c hc v hv j p hp)).1 h)
      (fun c hc v hv j hj h => let ⟨p, hp⟩ := neg hj; (hW v j (hU x i hx c hc v hv j p hp)).2 h)
  · exact violOp_le_on
      (fun c hc v hv j hj h => let ⟨p, hp⟩ := pos hj; (hV v j (hU x i hx c hc v hv j p hp)).2 h)
      (fun c hc v hv j hj h => let ⟨p, hp⟩ := neg hj; (hW v j (hU x i hx c hc v hv j p hp)).1 h)

theorem stable_local (hU : Closed G σ U) {W W' : Assign}
    (hW : ∀ x i, (x, i) ∈ U → (W x i ↔ W' x i)) {x : Term} {i : Nat} (hx : (x, i) ∈ U) :
    stable G σ W x i ↔ stable G σ W' x i := by
  have hl : ∀ W : Assign, LocalOn U (fun V => violOp G σ V W) := fun W A A' hA y j hy =>
    violOp_local hU hA (fun _ _ _ => Iff.rfl) hy
  unfold stable
  rw [lfp_onU (violOp_monotone W) (hl W) hx, lfp_onU (violOp_monotone W') (hl W') hx,
    lfp_onU_congr (Φ' := fun V => violOp G σ V W')
      (fun A y j hy => violOp_local hU (fun _ _ _ => Iff.rfl) hW hy)]

theorem stable2_local (hU : Closed G σ U) : LocalOn U (fun W => stable G σ (stable G σ W)) :=
  fun _ _ hA _ _ hx => stable_local hU (fun _ _ hy => stable_local hU hA hy) hx

end Local

/-! ## The computed typing -/

section Typing

variable {G : Graph} (X : GIdx G) (σ : Schema) {U : List (Term × Nat)}

theorem stableB_spec (hU : Closed G σ U) {W : BSet} :
    (stableB X σ U W).WF U ∧
      ∀ x i, (stableB X σ U W).mem x i = true ↔ (x, i) ∈ U ∧ stable G σ W.toA x i := by
  have hm : Monotone' (onU U fun V => violOp G σ V W.toA) := onU_monotone (violOp_monotone _)
  obtain ⟨hwf, hiff⟩ := lfpB_spec U _ _ hm fun B _ => ⟨wf_matB U _, fun x i => by
    rw [mem_matB, violB_iff]; rfl⟩
  refine ⟨hwf, fun x i => ?_⟩
  rw [stableB, hiff]
  constructor
  · intro h
    have hx := (lfp_fold hm h).1
    exact ⟨hx, (lfp_onU (violOp_monotone _) (fun A A' hA y j hy =>
      violOp_local hU hA (fun _ _ _ => Iff.rfl) hy) hx).2 h⟩
  · rintro ⟨hx, h⟩
    exact (lfp_onU (violOp_monotone _) (fun A A' hA y j hy =>
      violOp_local hU hA (fun _ _ _ => Iff.rfl) hy) hx).1 h

theorem certainB_spec (hU : Closed G σ U) :
    (certainB X σ U).WF U ∧
      ∀ x i, (certainB X σ U).mem x i = true ↔ (x, i) ∈ U ∧ certain G σ x i := by
  have hm : Monotone' (onU U fun W => stable G σ (stable G σ W)) := onU_monotone (stable2_monotone)
  obtain ⟨hwf, hiff⟩ := lfpB_spec U _ _ hm fun B _ => by
    obtain ⟨h1, i1⟩ := stableB_spec X σ hU (W := B)
    obtain ⟨h2, i2⟩ := stableB_spec X σ hU (W := stableB X σ U B)
    refine ⟨h2, fun x i => ?_⟩
    rw [i2]
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx, (stable_local hU (fun y j hy => (i1 y j).trans (and_iff_right hy)) hx).1 h⟩
    · rintro ⟨hx, h⟩
      exact ⟨hx, (stable_local hU (fun y j hy => (i1 y j).trans (and_iff_right hy)) hx).2 h⟩
  refine ⟨hwf, fun x i => ?_⟩
  rw [certainB, hiff]
  constructor
  · intro h
    have hx := (lfp_fold hm h).1
    exact ⟨hx, (lfp_onU stable2_monotone (stable2_local hU) hx).2 h⟩
  · rintro ⟨hx, h⟩
    exact (lfp_onU stable2_monotone (stable2_local hU) hx).1 h

theorem possibleB_spec (hU : Closed G σ U) :
    ∀ x i, (stableB X σ U (certainB X σ U)).mem x i = true ↔ (x, i) ∈ U ∧ possible G σ x i := by
  intro x i
  rw [(stableB_spec X σ hU).2]
  refine and_congr_right fun hx => stable_local hU (fun y j hy => ?_) hx
  exact ((certainB_spec X σ hU).2 y j).trans (and_iff_right hy)

/-- On a closed set of pairs, the computed typing is the typing. -/
theorem typingOf_eq (hU : Closed G σ U) {x : Term} {i : Nat} (hx : (x, i) ∈ U) :
    typingOf (certainB X σ U) (stableB X σ U (certainB X σ U)) x i = Typing G σ x i := by
  have h1 := (certainB_spec X σ hU).2 x i
  have h2 := possibleB_spec X σ hU x i
  unfold typingOf Typing
  cases e1 : (certainB X σ U).mem x i <;> cases e2 : (stableB X σ U (certainB X σ U)).mem x i
  all_goals
    have c1 : certain G σ x i ↔ _ := (and_iff_right hx).symm.trans h1.symm
    have c2 : possible G σ x i ↔ _ := (and_iff_right hx).symm.trans h2.symm
    rw [e1] at c1; rw [e2] at c2
    simp [c1, c2]

end Typing

/-! ## The pairs the computation covers -/

section Closure

theorem addNewGo_eq' {α : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α] :
    ∀ (l : List α) (seen : Std.HashSet α) (acc : Array α),
      (∀ a, seen.contains a = true ↔ a ∈ acc.toList) →
        (addNewGo seen acc l).toList = addNew acc.toList l
  | [], _, _, _ => by simp [addNewGo, addNew]
  | a :: l, seen, acc, h => by
    simp only [addNewGo, addNew]
    by_cases ha : a ∈ acc.toList
    · simp only [(h a).2 ha, ↓reduceIte, ha]
      exact addNewGo_eq' l seen acc h
    · have hs : seen.contains a = false := by
        cases e : seen.contains a
        · rfl
        · exact absurd ((h a).1 e) ha
      simp only [hs, Bool.false_eq_true, ↓reduceIte, ha]
      rw [addNewGo_eq' l (seen.insert a) (acc.push a) fun b => ?_, Array.toList_push]
      rw [Std.HashSet.contains_insert, Array.toList_push, List.mem_append, List.mem_singleton,
        Bool.or_eq_true, h b, beq_iff_eq]
      exact ⟨fun e => e.elim (fun e => .inr e.symm) .inl, fun e => e.elim .inr (fun e => .inl e.symm)⟩

theorem addNewF_eq {α : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α] (acc l : List α) :
    addNewF acc l = addNew acc l := by
  unfold addNewF
  rw [addNewGo_eq' l _ _ (fun a => by simp [Std.HashSet.contains_ofList])]

theorem closureL_spec {α : Type} [BEq α] [LawfulBEq α] [Hashable α] [DecidableEq α]
    (step : α → List α) (D : List α) (hD : ∀ a ∈ D, ∀ b ∈ step a, b ∈ D) :
    ∀ (n : Nat) (S : List α), S.Nodup → (∀ a ∈ S, a ∈ D) → D.length < n + S.length →
      (∀ a ∈ S, a ∈ closureL step n S) ∧
        ∀ a ∈ closureL step n S, ∀ b ∈ step a, b ∈ closureL step n S
  | 0, S, hn, hS, hl => absurd (List.Nodup.length_le_of_subset hn hS) (by omega)
  | n + 1, S, hn, hS, hl => by
    simp only [closureL]
    rw [addNewF_eq]
    split
    · next heq =>
      refine ⟨fun a ha => ha, fun a ha b hb => ?_⟩
      apply Classical.byContradiction
      intro hbS
      have := length_addNew_lt (acc := S) (List.mem_flatMap.2 ⟨a, ha, hb⟩) hbS
      omega
    · next hne =>
      have hS' : ∀ a ∈ addNew S (S.flatMap step), a ∈ D := fun a ha =>
        (mem_addNew.1 ha).elim (hS a) fun h =>
          let ⟨c, hc, hb⟩ := List.mem_flatMap.1 h; hD c (hS c hc) a hb
      have hlt : S.length < (addNew S (S.flatMap step)).length :=
        Nat.lt_of_le_of_ne length_addNew_le (Ne.symm hne)
      obtain ⟨h1, h2⟩ := closureL_spec step D hD n _ (nodup_addNew hn) hS' (by omega)
      exact ⟨fun a ha => h1 a (mem_addNew.2 (.inl ha)), h2⟩

variable {G : Graph} (X : GIdx G) (σ : Schema)

theorem lt_bound {i j : Nat} {p : Polarity} {c : RComponent} (hc : c ∈ (σ.get i).comps)
    (hj : (j, p) ∈ c.refs) : j < σ.bound := by
  have hr : (i, j, p) ∈ σ.refs := σ.mem_refs.2 ⟨c, hc, hj⟩
  have key : ∀ (l : List Nat), j ∈ l → j ≤ l.foldr max 0 := by
    intro l hm
    induction l with
    | nil => exact absurd hm List.not_mem_nil
    | cons k l ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.1 hm with rfl | hm
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)
  have := key (σ.refs.map (·.2.1)) (List.mem_map.2 ⟨(i, j, p), hr, rfl⟩)
  unfold Schema.bound; omega

theorem mem_depsX {x v : Term} {i j : Nat} :
    (v, j) ∈ depsX X σ (x, i) ↔
      ∃ c ∈ (σ.get i).comps, VN G (σ.get i).path x v ∧ ∃ p, (j, p) ∈ c.refs := by
  simp only [depsX, List.mem_flatMap, List.mem_map, Prod.mk.injEq, mem_vals]
  constructor
  · rintro ⟨c, hc, w, hw, k, ⟨⟨k', p⟩, hk, rfl⟩, rfl, rfl⟩
    exact ⟨c, hc, hw, p, hk⟩
  · rintro ⟨c, hc, hv, p, hp⟩
    exact ⟨c, hc, v, hv, j, ⟨(j, p), hp, rfl⟩, rfl, rfl⟩

/-- The pairs the computation may reach from `seeds`. -/
def domPairs (seeds : List (Term × Nat)) : List (Term × Nat) :=
  (seeds.map (·.1) ++ domainX X σ).flatMap fun x => (List.range σ.bound).map (x, ·)

theorem mem_domPairs {seeds : List (Term × Nat)} {x : Term} {i : Nat} :
    (x, i) ∈ domPairs X σ seeds ↔ (x ∈ seeds.map (·.1) ∨ x ∈ domainX X σ) ∧ i < σ.bound := by
  simp only [domPairs, List.mem_flatMap, List.mem_map, List.mem_append, List.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ⟨y, hy, k, hk, rfl, rfl⟩; exact ⟨hy, hk⟩
  · rintro ⟨hy, hk⟩; exact ⟨x, hy, i, hk, rfl, rfl⟩

theorem length_domPairs (seeds : List (Term × Nat)) :
    (domPairs X σ seeds).length = (seeds.length + (domainX X σ).length) * σ.bound := by
  have hsum : ∀ {β : Type} (l : List β), (l.map fun _ => σ.bound).sum = l.length * σ.bound := by
    intro β l; induction l with
    | nil => simp
    | cons a l ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  simp only [domPairs, List.length_flatMap, List.length_map, List.length_range, List.map_append,
    List.sum_append, Nat.add_mul]
  rw [← hsum, ← hsum, List.map_map]; rfl

theorem mem_domainX_of_graph {x : Term} (h : x ∈ graphTerms G) : x ∈ domainX X σ := by
  unfold domainX
  rw [X.terms_eq]
  exact List.mem_append.2 (.inl (mem_uniq.2 h))

theorem domPairs_closed (seeds : List (Term × Nat)) :
    ∀ a ∈ domPairs X σ seeds, ∀ b ∈ depsX X σ a, b ∈ domPairs X σ seeds := by
  rintro ⟨x, i⟩ ha ⟨v, j⟩ hb
  obtain ⟨c, hc, hv, p, hp⟩ := (mem_depsX X σ).1 hb
  obtain ⟨hx, -⟩ := (mem_domPairs X σ).1 ha
  refine (mem_domPairs X σ).2 ⟨?_, lt_bound σ hc hp⟩
  cases hpath : (σ.get i).path with
  | none => rw [hpath] at hv; subst hv; exact hx
  | some q =>
    rw [hpath] at hv
    rcases hv.ends with rfl | ⟨-, hv⟩
    · exact hx
    · exact .inr (mem_domainX_of_graph X σ hv)

/-- The pairs the computation covers hold the seeds and are closed. -/
theorem universeX_spec {seeds : List (Term × Nat)} (hs : ∀ p ∈ seeds, p.2 < σ.bound) :
    (∀ p ∈ seeds, p ∈ universeX X σ seeds) ∧ Closed G σ (universeX X σ seeds) := by
  have h0 : ∀ a ∈ addNewF [] seeds, a ∈ domPairs X σ seeds := by
    intro ⟨x, i⟩ ha
    rw [addNewF_eq, mem_addNew] at ha
    rcases ha with ha | ha
    · exact absurd ha List.not_mem_nil
    · exact (mem_domPairs X σ).2 ⟨.inl (List.mem_map.2 ⟨_, ha, rfl⟩), hs _ ha⟩
  obtain ⟨h1, h2⟩ := closureL_spec (depsX X σ) _ (domPairs_closed X σ seeds)
    ((seeds.length + (domainX X σ).length) * σ.bound + 1) (addNewF [] seeds)
    (by rw [addNewF_eq]; exact nodup_addNew List.nodup_nil) h0
    (by rw [length_domPairs]; omega)
  refine ⟨fun p hp => h1 p (by rw [addNewF_eq]; exact mem_addNew.2 (.inr hp)), ?_⟩
  intro x i hx c hc v hv j p hp
  exact h2 (x, i) hx (v, j) ((mem_depsX X σ).2 ⟨c, hc, hv, p, hp⟩)

end Closure

/-! ## The report -/

section Report

variable {G : Graph}

theorem typingOf_conforms {c p : BSet} {x : Term} {i : Nat} :
    typingOf c p x i = .conforms ↔ c.mem x i = false ∧ p.mem x i = false := by
  unfold typingOf; cases c.mem x i <;> cases p.mem x i <;> simp

theorem typingOf_undetermined {c p : BSet} {x : Term} {i : Nat} :
    typingOf c p x i = .undetermined ↔ c.mem x i = false ∧ p.mem x i = true := by
  unfold typingOf; cases c.mem x i <;> cases p.mem x i <;> simp

theorem not_possible_of_ge {σ : Schema} {x : Term} {i : Nat} (h : σ.size ≤ i) :
    ¬ possible G σ x i := by
  intro hp
  obtain ⟨-, c, hc, -⟩ := lfp_fold (violOp_monotone _) hp
  rw [Schema.comps_of_ge σ h] at hc
  exact absurd hc List.not_mem_nil

-- @tg: implements:: [[openspec:shacl-core#Proven schema validator]]
/-- The computed typing of any pair is its typing. -/
theorem typingB_eq (σ : Schema) (x : Term) (i : Nat) : typingB G σ x i = Typing G σ x i := by
  let X := GIdx.build G
  let seeds : List (Term × Nat) := if i < σ.bound then [(x, i)] else []
  have hs : ∀ p ∈ seeds, p.2 < σ.bound := by
    intro p hp
    by_cases hi : i < σ.bound
    · simp only [seeds, hi, ↓reduceIte, List.mem_singleton] at hp; subst hp; exact hi
    · simp only [seeds, hi, ↓reduceIte] at hp; exact absurd hp List.not_mem_nil
  obtain ⟨hseed, hU⟩ := universeX_spec X σ hs
  show typingOf (certainB X σ (universeX X σ seeds))
    (stableB X σ (universeX X σ seeds) (certainB X σ (universeX X σ seeds))) x i = _
  by_cases hi : i < σ.bound
  · exact typingOf_eq X σ hU (hseed _ (by simp [seeds, hi]))
  · have hge : σ.size ≤ i := by unfold Schema.bound at hi; omega
    have hp := not_possible_of_ge (G := G) (x := x) hge
    have hc : ¬ certain G σ x i := fun h => hp (certain_le_possible h)
    rw [(typing_conforms).2 ⟨hc, hp⟩, typingOf_conforms]
    constructor
    · cases e : (certainB X σ _).mem x i
      · rfl
      · exact absurd ((certainB_spec X σ hU).2 x i |>.1 e).2 hc
    · cases e : (stableB X σ _ (certainB X σ _)).mem x i
      · rfl
      · exact absurd ((possibleB_spec X σ hU) x i |>.1 e).2 hp

theorem mem_fociX (X : GIdx G) (σ : Schema) {x : Term} {i : Nat} :
    (x, i) ∈ fociX X σ ↔ i < σ.size ∧ IsFocusR G (σ.get i) x := by
  simp only [fociX, focusNodesR, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq,
    uniqF_eq, mem_uniq, mem_targetNodes, IsFocusR]
  constructor
  · rintro ⟨j, hj, y, ⟨tg, htg, hy⟩, rfl, rfl⟩; exact ⟨hj, tg, htg, hy⟩
  · rintro ⟨hj, tg, htg, hy⟩; exact ⟨i, hj, x, ⟨tg, htg, hy⟩, rfl, rfl⟩

theorem fociX_bound (X : GIdx G) (σ : Schema) : ∀ p ∈ fociX X σ, p.2 < σ.bound := by
  rintro ⟨x, i⟩ hp
  have := ((mem_fociX X σ).1 hp).1
  unfold Schema.bound; omega

/-- The results of a pair that certainly violates its shape are violations. -/
theorem resultsR_sound (X : GIdx G) (σ : Schema) {U : List (Term × Nat)} (hU : Closed G σ U)
    {cB pB : Term → Nat → Bool} (hc : ∀ x i, cB x i = true ↔ (x, i) ∈ U ∧ certain G σ x i)
    (hp : ∀ x i, pB x i = true ↔ (x, i) ∈ U ∧ possible G σ x i) {r : Result} :
    ∀ (n : Nat) (anc : List (Term × Nat)) (v : Term) (j : Nat), (v, j) ∈ U → cB v j = true →
      r ∈ resultsR X σ cB pB n anc v j → ViolationR G σ r
  | 0, _, _, _, _, _, h => absurd h List.not_mem_nil
  | n + 1, anc, v, j, hv, hcv, h => by
    have own : ∀ c ∈ (σ.get j).comps,
        r ∈ compResultsR X (σ.get j).ctx (fun w l => !cB w l) (fun w l => !pB w l) c v →
          ViolationR G σ r := by
      intro c hcc hr
      obtain ⟨hs, hcomp, hf⟩ := compResultsR_own X hr
      refine ⟨j, Schema.lt_of_mem_comps σ hcc, hs.symm, c, hcc, hcomp.symm, ?_, fun hh => ?_⟩
      · rw [hf, typing_violates]; exact ((hc v j).1 hcv).2
      · rw [hf] at hh
        have hnil := (compResultsR_nil X (σ.get j).ctx (fun w l => !cB w l) (fun w l => !pB w l) c v).2
          (CompHoldsR.mono_on (fun w hw l hl hn => ?_) (fun w hw l hl hn => ?_) hh)
        · rw [hnil] at hr; exact absurd hr List.not_mem_nil
        · obtain ⟨q, hq⟩ : ∃ q, (l, q) ∈ c.refs :=
            (RComp.mem_posRefs.1 hl).elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
          have hwl := hU v j hv c hcc w hw l q hq
          cases e : cB w l
          · rfl
          · exact absurd ((hc w l).1 e).2 hn
        · obtain ⟨q, hq⟩ : ∃ q, (l, q) ∈ c.refs :=
            (RComp.mem_negRefs.1 hl).elim (fun h => ⟨_, h⟩) (fun h => ⟨_, h⟩)
          have hwl := hU v j hv c hcc w hw l q hq
          intro hpos
          have : pB w l = true := (hp w l).2 ⟨hwl, hpos⟩
          simp [this] at hn
    simp only [resultsR] at h
    split at h
    · exact absurd h List.not_mem_nil
    · obtain ⟨c, hcc, hr⟩ := List.mem_flatMap.1 h
      cases c with
      | property l =>
        obtain ⟨w, hw, hr⟩ := List.mem_flatMap.1 hr
        rw [List.mem_filter, Bool.and_eq_true] at hw
        have hwl : (w, l) ∈ U :=
          hU v j hv _ hcc w ((mem_vals X).1 hw.1) l .pos (by simp [RComp.refs])
        exact resultsR_sound X σ hU hc hp n _ w l hwl hw.2.1 hr
      | _ => exact own _ hcc hr

-- @tg: implements:: [[openspec:shacl-core#Proven schema validator]]
/-- The schema report conforms exactly when the data graph conforms to the schema. -/
theorem validateSchema_conforms (G : Graph) (σ : Schema) :
    (validateSchema G σ).conforms = true ↔ SchemaConforms G σ := by
  let X := GIdx.build G
  obtain ⟨hseed, hU⟩ := universeX_spec X σ (fociX_bound X σ)
  show ((fociX X σ).all fun (x, i) =>
      !(certainB X σ (universeX X σ (fociX X σ))).mem x i &&
        !(stableB X σ (universeX X σ (fociX X σ)) (certainB X σ (universeX X σ (fociX X σ)))).mem x i)
      = true ↔ _
  rw [List.all_eq_true]
  constructor
  · intro h i hi x hx
    have hm := (mem_fociX X σ).2 ⟨hi, hx⟩
    have := h _ hm
    rw [← typingOf_eq X σ hU (hseed _ hm), typingOf_conforms]
    simpa using this
  · rintro h ⟨x, i⟩ hm
    obtain ⟨hi, hx⟩ := (mem_fociX X σ).1 hm
    have := h i hi x hx
    rw [← typingOf_eq X σ hU (hseed _ hm), typingOf_conforms] at this
    simp [this.1, this.2]

-- @tg: implements:: [[openspec:shacl-core#Proven schema validator]]
/-- The undetermined focus nodes of the report are exactly those whose typing is
undetermined. -/
theorem validateSchema_undetermined (G : Graph) (σ : Schema) (x : Term) (i : Nat) :
    (x, i) ∈ (validateSchema G σ).undetermined ↔
      i < σ.size ∧ IsFocusR G (σ.get i) x ∧ Typing G σ x i = .undetermined := by
  let X := GIdx.build G
  obtain ⟨hseed, hU⟩ := universeX_spec X σ (fociX_bound X σ)
  show (x, i) ∈ (fociX X σ).filter (fun (x, i) =>
      !(certainB X σ (universeX X σ (fociX X σ))).mem x i &&
        (stableB X σ (universeX X σ (fociX X σ)) (certainB X σ (universeX X σ (fociX X σ)))).mem x i)
      ↔ _
  rw [List.mem_filter, mem_fociX]
  constructor
  · rintro ⟨⟨hi, hx⟩, h⟩
    have hm := (mem_fociX X σ).2 ⟨hi, hx⟩
    refine ⟨hi, hx, ?_⟩
    rw [← typingOf_eq X σ hU (hseed _ hm), typingOf_undetermined]
    simpa using h
  · rintro ⟨hi, hx, h⟩
    have hm := (mem_fociX X σ).2 ⟨hi, hx⟩
    rw [← typingOf_eq X σ hU (hseed _ hm), typingOf_undetermined] at h
    exact ⟨⟨hi, hx⟩, by simp [h.1, h.2]⟩

-- @tg: implements:: [[openspec:shacl-core#Proven schema validator]]
/-- Every result of the schema report is a violation under the typing. -/
theorem validateSchema_sound (G : Graph) (σ : Schema) {r : Result}
    (h : r ∈ (validateSchema G σ).results) : ViolationR G σ r := by
  let X := GIdx.build G
  obtain ⟨hseed, hU⟩ := universeX_spec X σ (fociX_bound X σ)
  let U := universeX X σ (fociX X σ)
  have hc := (certainB_spec X σ hU).2
  have hp := possibleB_spec X σ hU
  change r ∈ (fociX X σ).flatMap (fun (x, i) => if (certainB X σ U).mem x i then
    resultsR X σ (certainB X σ U).mem (stableB X σ U (certainB X σ U)).mem (U.length + 1)
      [(x, i)] x i else []) at h
  obtain ⟨⟨x, i⟩, hm, hr⟩ := List.mem_flatMap.1 h
  simp only at hr
  split at hr
  · next hcx => exact resultsR_sound X σ hU hc hp _ _ x i (hseed _ hm) hcx hr
  · exact absurd hr List.not_mem_nil

end Report

end LeanRDF.Shacl
