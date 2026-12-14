module
public import LeanRDF.Entailment.Rule

@[expose] public section

/-!
# Pattern matching

The checker computes a rule instance by matching body patterns against premise triples, left to
right, threading a partial substitution. No unification and no search: premises are ground.
`matchBody_spec` is all the checker's soundness proof needs about matching.
-/

namespace LeanRDF.Cert

/-- A partial substitution, newest binding first. -/
abbrev PSubst := List (String × Term)

/-- The binding of a variable. -/
def PSubst.find? : PSubst → String → Option Term
  | [], _ => none
  | (k, v) :: rest, n => if k = n then some v else PSubst.find? rest n

/-- A total substitution from a partial one; unbound variables (never used by range-restricted
rules) map to an arbitrary term. -/
def PSubst.toSubst (σ : PSubst) : Subst := fun n => (σ.find? n).getD (.iri ⟨""⟩)

/-- `σ'` keeps every binding of `σ`. -/
def Ext (σ σ' : PSubst) : Prop := ∀ n u, σ.find? n = some u → σ'.find? n = some u

theorem Ext.refl (σ : PSubst) : Ext σ σ := fun _ _ h => h

theorem Ext.trans {σ₁ σ₂ σ₃ : PSubst} (h₁ : Ext σ₁ σ₂) (h₂ : Ext σ₂ σ₃) : Ext σ₁ σ₃ :=
  fun n u h => h₂ n u (h₁ n u h)

/-- A pattern position is matched by a term under `σ`; a triple-term pattern only by a triple
term whose components it matches. -/
def Fits (σ : PSubst) : Pat → Term → Prop
  | .const c, t => c = t
  | .var n, t => σ.find? n = some t
  | .triple ps pp po, t =>
    ∃ ts tp to, t = .triple ts tp to ∧ Fits σ ps ts ∧ Fits σ pp tp ∧ Fits σ po to

theorem Fits.mono {σ σ' : PSubst} {p : Pat} {t : Term} (e : Ext σ σ') (h : Fits σ p t) :
    Fits σ' p t := by
  induction p generalizing t with
  | const c => exact h
  | var n => exact e n t h
  | triple ps pp po ihs ihp iho =>
    obtain ⟨ts, tp, to, rfl, hs, hp, ho⟩ := h
    exact ⟨ts, tp, to, rfl, ihs hs, ihp hp, iho ho⟩

theorem Fits.apply {σ : PSubst} {p : Pat} {t : Term} (h : Fits σ p t) :
    p.apply σ.toSubst = t := by
  induction p generalizing t with
  | const c => exact h
  | var n => simp only [Pat.apply, PSubst.toSubst, Fits] at h ⊢; rw [h]; rfl
  | triple ps pp po ihs ihp iho =>
    obtain ⟨ts, tp, to, rfl, hs, hp, ho⟩ := h
    simp only [Pat.apply, ihs hs, ihp hp, iho ho]

/-- Match one pattern position; a triple-term pattern matches a triple term component by
component, left to right. -/
def matchPat (σ : PSubst) : Pat → Term → Option PSubst
  | .const c, t => if c = t then some σ else none
  | .var n, t =>
    match σ.find? n with
    | some u => if u = t then some σ else none
    | none => some ((n, t) :: σ)
  | .triple ps pp po, .triple ts tp to =>
    match matchPat σ ps ts with
    | none => none
    | some σ₁ =>
      match matchPat σ₁ pp tp with
      | none => none
      | some σ₂ => matchPat σ₂ po to
  | .triple _ _ _, _ => none

theorem matchPat_spec {σ σ' : PSubst} {p : Pat} {t : Term} (h : matchPat σ p t = some σ') :
    Ext σ σ' ∧ Fits σ' p t := by
  induction p generalizing σ σ' t with
  | const c =>
    simp only [matchPat] at h
    split at h
    · rename_i hc; cases h; exact ⟨Ext.refl _, hc⟩
    · cases h
  | var n =>
    simp only [matchPat] at h
    split at h
    · rename_i u hu
      split at h
      · rename_i hut; cases h; exact ⟨Ext.refl _, by simp only [Fits]; rw [hu, hut]⟩
      · cases h
    · rename_i hn
      cases h
      refine ⟨fun m u hm => ?_, by simp [Fits, PSubst.find?]⟩
      simp only [PSubst.find?]
      split
      · rename_i hnm; subst hnm; rw [hn] at hm; cases hm
      · exact hm
  | triple ps pp po ihs ihp iho =>
    cases t with
    | triple ts tp to =>
      simp only [matchPat] at h
      split at h
      · cases h
      rename_i σ₁ h₁
      split at h
      · cases h
      rename_i σ₂ h₂
      obtain ⟨e₁, f₁⟩ := ihs h₁
      obtain ⟨e₂, f₂⟩ := ihp h₂
      obtain ⟨e₃, f₃⟩ := iho h
      exact ⟨e₁.trans (e₂.trans e₃), ts, tp, to, rfl, f₁.mono (e₂.trans e₃), f₂.mono e₃, f₃⟩
    | iri _ | bnode _ | lit _ => simp [matchPat] at h

/-- A triple pattern is matched by a triple under `σ`. -/
def FitsT (σ : PSubst) (b : TPat) (t : Triple) : Prop :=
  Fits σ b.s t.s ∧ Fits σ b.p t.p ∧ Fits σ b.o t.o

theorem FitsT.mono {σ σ' : PSubst} {b : TPat} {t : Triple} (e : Ext σ σ') (h : FitsT σ b t) :
    FitsT σ' b t :=
  ⟨h.1.mono e, h.2.1.mono e, h.2.2.mono e⟩

theorem FitsT.apply {σ : PSubst} {b : TPat} {t : Triple} (h : FitsT σ b t) :
    b.apply σ.toSubst = t := by
  simp only [TPat.apply, h.1.apply, h.2.1.apply, h.2.2.apply]

/-- Match a triple pattern: subject, predicate, object. -/
def matchTPat (σ : PSubst) (b : TPat) (t : Triple) : Option PSubst :=
  match matchPat σ b.s t.s with
  | none => none
  | some σ₁ =>
    match matchPat σ₁ b.p t.p with
    | none => none
    | some σ₂ => matchPat σ₂ b.o t.o

theorem matchTPat_spec {σ σ' : PSubst} {b : TPat} {t : Triple} (h : matchTPat σ b t = some σ') :
    Ext σ σ' ∧ FitsT σ' b t := by
  unfold matchTPat at h
  split at h
  · cases h
  rename_i σ₁ h₁
  split at h
  · cases h
  rename_i σ₂ h₂
  obtain ⟨e₁, f₁⟩ := matchPat_spec h₁
  obtain ⟨e₂, f₂⟩ := matchPat_spec h₂
  obtain ⟨e₃, f₃⟩ := matchPat_spec h
  exact ⟨e₁.trans (e₂.trans e₃), (f₁.mono (e₂.trans e₃)), f₂.mono e₃, f₃⟩

/-- Match body patterns against premises, pairwise and in order. -/
def matchBody (σ : PSubst) : List TPat → List Triple → Option PSubst
  | [], [] => some σ
  | b :: bs, t :: ts =>
    match matchTPat σ b t with
    | none => none
    | some σ₁ => matchBody σ₁ bs ts
  | _, _ => none

/-- A successful match extends the substitution and fits every body pattern to a premise. -/
theorem matchBody_spec {σ σ' : PSubst} {bs : List TPat} {ts : List Triple}
    (h : matchBody σ bs ts = some σ') : Ext σ σ' ∧ ∀ b ∈ bs, ∃ t ∈ ts, FitsT σ' b t := by
  induction bs generalizing σ ts with
  | nil =>
    cases ts with
    | nil => cases h; exact ⟨Ext.refl _, fun _ hb => absurd hb List.not_mem_nil⟩
    | cons _ _ => cases h
  | cons b bs ih =>
    cases ts with
    | nil => cases h
    | cons t ts =>
      simp only [matchBody] at h
      split at h
      · cases h
      rename_i σ₁ h₁
      obtain ⟨e₁, f₁⟩ := matchTPat_spec h₁
      obtain ⟨e, f⟩ := ih h
      refine ⟨e₁.trans e, fun b' hb' => ?_⟩
      rcases List.mem_cons.1 hb' with rfl | hb'
      · exact ⟨t, List.mem_cons_self .., f₁.mono e⟩
      · obtain ⟨t', ht', hf⟩ := f b' hb'
        exact ⟨t', List.mem_cons_of_mem _ ht', hf⟩

/-! ## Completeness

A rule instance given by a total substitution `τ` is found by matching: from any partial
substitution that agrees with `τ`, matching a pattern against its instance under `τ` succeeds,
binds every variable of the pattern to its value under `τ`, and still agrees with `τ`. The
decision procedure's saturation (`leanrdf-decide`) uses this to prove its closure closed. -/

/-- Every binding of `σ` is the value of its variable under `τ`. -/
def Agrees (σ : PSubst) (τ : Subst) : Prop := ∀ n u, σ.find? n = some u → τ n = u

theorem Agrees.nil (τ : Subst) : Agrees [] τ := fun _ _ h => by simp [PSubst.find?] at h

/-- A pattern's instance depends only on the values of its variables. -/
theorem Pat.apply_congr {τ₁ τ₂ : Subst} : ∀ {p : Pat}, (∀ n ∈ p.vars, τ₁ n = τ₂ n) →
    p.apply τ₁ = p.apply τ₂
  | .var n, h => h n (by simp [Pat.vars])
  | .const _, _ => rfl
  | .triple ps pp po, h => by
    simp only [Pat.apply]
    rw [Pat.apply_congr (p := ps) fun n hn => h n (by simp [Pat.vars, hn]),
      Pat.apply_congr (p := pp) fun n hn => h n (by simp [Pat.vars, hn]),
      Pat.apply_congr (p := po) fun n hn => h n (by simp [Pat.vars, hn])]

theorem TPat.apply_congr {τ₁ τ₂ : Subst} {b : TPat} (h : ∀ n ∈ b.vars, τ₁ n = τ₂ n) :
    b.apply τ₁ = b.apply τ₂ := by
  simp only [TPat.apply]
  rw [Pat.apply_congr (p := b.s) fun n hn => h n (by simp [TPat.vars, hn]),
    Pat.apply_congr (p := b.p) fun n hn => h n (by simp [TPat.vars, hn]),
    Pat.apply_congr (p := b.o) fun n hn => h n (by simp [TPat.vars, hn])]

theorem matchPat_complete {τ : Subst} : ∀ (p : Pat) {σ : PSubst}, Agrees σ τ →
    ∃ σ', matchPat σ p (p.apply τ) = some σ' ∧ Ext σ σ' ∧ Agrees σ' τ ∧
      ∀ n ∈ p.vars, σ'.find? n = some (τ n)
  | .const c, σ, ha => ⟨σ, by simp [matchPat, Pat.apply], Ext.refl _, ha, by simp [Pat.vars]⟩
  | .var n, σ, ha => by
    cases hn : σ.find? n with
    | some u =>
      have hu : τ n = u := ha n u hn
      refine ⟨σ, ?_, Ext.refl _, ha, ?_⟩
      · simp [matchPat, Pat.apply, hn, hu]
      · simp only [Pat.vars, List.mem_singleton]; rintro m rfl; rw [hn, hu]
    | none =>
      refine ⟨(n, τ n) :: σ, by simp [matchPat, Pat.apply, hn], ?_, ?_, ?_⟩
      · intro m u hm
        simp only [PSubst.find?]
        split
        · rename_i hnm; subst hnm; rw [hn] at hm; cases hm
        · exact hm
      · intro m u hm
        simp only [PSubst.find?] at hm
        split at hm
        · rename_i hnm; subst hnm; cases hm; rfl
        · exact ha m u hm
      · simp only [Pat.vars, List.mem_singleton]; rintro m rfl; simp [PSubst.find?]
  | .triple ps pp po, σ, ha => by
    obtain ⟨σ₁, h₁, e₁, a₁, v₁⟩ := matchPat_complete ps ha
    obtain ⟨σ₂, h₂, e₂, a₂, v₂⟩ := matchPat_complete pp a₁
    obtain ⟨σ₃, h₃, e₃, a₃, v₃⟩ := matchPat_complete po a₂
    refine ⟨σ₃, ?_, e₁.trans (e₂.trans e₃), a₃, ?_⟩
    · simp only [Pat.apply, matchPat, h₁, h₂, h₃]
    · intro n hn
      simp only [Pat.vars, List.mem_append] at hn
      rcases hn with (hn | hn) | hn
      · exact (e₂.trans e₃) _ _ (v₁ n hn)
      · exact e₃ _ _ (v₂ n hn)
      · exact v₃ n hn

theorem matchTPat_complete {τ : Subst} (b : TPat) {σ : PSubst} (ha : Agrees σ τ) :
    ∃ σ', matchTPat σ b (b.apply τ) = some σ' ∧ Ext σ σ' ∧ Agrees σ' τ ∧
      ∀ n ∈ b.vars, σ'.find? n = some (τ n) := by
  obtain ⟨σ₁, h₁, e₁, a₁, v₁⟩ := matchPat_complete b.s ha
  obtain ⟨σ₂, h₂, e₂, a₂, v₂⟩ := matchPat_complete b.p a₁
  obtain ⟨σ₃, h₃, e₃, a₃, v₃⟩ := matchPat_complete b.o a₂
  refine ⟨σ₃, ?_, e₁.trans (e₂.trans e₃), a₃, ?_⟩
  · simp only [matchTPat, TPat.apply, h₁, h₂, h₃]
  · intro n hn
    simp only [TPat.vars, List.mem_append] at hn
    rcases hn with (hn | hn) | hn
    · exact (e₂.trans e₃) _ _ (v₁ n hn)
    · exact e₃ _ _ (v₂ n hn)
    · exact v₃ n hn

/-- Completeness of body matching: the instances of the body under `τ` are matched, and the
result binds every body variable to its value under `τ`. -/
theorem matchBody_complete {τ : Subst} : ∀ (bs : List TPat) {σ : PSubst}, Agrees σ τ →
    ∃ σ', matchBody σ bs (bs.map (·.apply τ)) = some σ' ∧ Ext σ σ' ∧ Agrees σ' τ ∧
      ∀ n ∈ bs.flatMap TPat.vars, σ'.find? n = some (τ n)
  | [], σ, ha => ⟨σ, rfl, Ext.refl _, ha, by simp⟩
  | b :: bs, σ, ha => by
    obtain ⟨σ₁, h₁, e₁, a₁, v₁⟩ := matchTPat_complete b ha
    obtain ⟨σ', h', e', a', v'⟩ := matchBody_complete bs a₁
    refine ⟨σ', ?_, e₁.trans e', a', ?_⟩
    · simp only [List.map_cons, matchBody, h₁, h']
    · intro n hn
      simp only [List.flatMap_cons, List.mem_append] at hn
      rcases hn with hn | hn
      · exact e' _ _ (v₁ n hn)
      · exact v' n hn

/-- A substitution that binds every variable of a pattern to its value under `τ` instantiates
it as `τ` does. -/
theorem PSubst.toSubst_apply_eq {σ : PSubst} {τ : Subst} {vs : List String}
    (h : ∀ n ∈ vs, σ.find? n = some (τ n)) : ∀ n ∈ vs, σ.toSubst n = τ n := by
  intro n hn; simp [PSubst.toSubst, h n hn]

end LeanRDF.Cert
