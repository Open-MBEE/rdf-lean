module
public import LeanRDFShacl.Fixpoint
public import LeanRDFShacl.Correct

@[expose] public section

/-!
# Agreement with the tree semantics

On an index that stands for a tree shape (`Schema.Rep`), the typing is two-valued and is
`Conforms` (`typing_of_rep`): the certain and the possible violations are both the
non-conforming nodes, by induction on the tree. Every index of `Schema.ofShapes S` stands for
the tree it was built from, so the typing of a schema of trees is `Conforms`
(`typing_ofShapes`) and the data graph conforms to it exactly when it conforms to the trees
(`schemaConforms_ofShapes`).

On a stratified schema no pair is undetermined (`typing_total_of_stratified`), and the
conforming pairs are the greatest assignment closed under the components with negative
references read from the typing (`typing_stratified_greatest`). A total typing is a supported
model in the sense of Corman, Reutter and Savković (`typing_supported`).
-/

namespace LeanRDF.Shacl

open Classical Schema

section Agree

variable (G : Graph)

/-- The reading `R` of each index is conformance to the tree at the same position. -/
def Agree (R : Term → Nat → Prop) : List Nat → List Shape → Prop
  | [], [] => True
  | j :: js, s :: ss => (∀ v, R v j ↔ Conforms G s v) ∧ Agree R js ss
  | _, _ => False

variable {G}

theorem agree_all {R : Term → Nat → Prop} :
    ∀ {js : List Nat} {ss : List Shape}, Agree G R js ss → ∀ v, AllConform G ss v ↔ ∀ j ∈ js, R v j
  | [], [], _, _ => by simp [AllConform]
  | j :: js, s :: ss, h, v => by
    rw [AllConform, List.forall_mem_cons, ← h.1 v, agree_all h.2 v]
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem agree_some {R : Term → Nat → Prop} :
    ∀ {js : List Nat} {ss : List Shape}, Agree G R js ss → ∀ v, SomeConforms G ss v ↔ ∃ j ∈ js, R v j
  | [], [], _, _ => by simp [SomeConforms]
  | j :: js, s :: ss, h, v => by
    rw [SomeConforms, agree_some h.2 v, ← h.1 v]; simp
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem agree_none {R : Term → Nat → Prop} :
    ∀ {js : List Nat} {ss : List Shape}, Agree G R js ss → ∀ v, NoneConform G ss v ↔ ∀ k ∈ js, ¬ R v k
  | [], [], _, _ => by simp [NoneConform]
  | j :: js, s :: ss, h, v => by
    rw [NoneConform, List.forall_mem_cons, ← h.1 v, agree_none h.2 v]
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem agree_one {P N : Term → Nat → Prop} :
    ∀ {js : List Nat} {ss : List Shape}, Agree G P js ss → Agree G N js ss →
      ∀ v, OneConforms G ss v ↔ OneR P N js v
  | [], [], _, _, _ => by simp [OneConforms, OneR]
  | j :: js, s :: ss, hP, hN, v => by
    rw [OneConforms, OneR, hP.1 v, hN.1 v, agree_none hN.2 v, agree_one hP.2 hN.2 v]
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

end Agree

/-! ## An index that stands for a tree -/

section Rep

variable {G : Graph} {σ : Schema}

/-- Conformance read from the certain violations. -/
abbrev C1 (G : Graph) (σ : Schema) : Term → Nat → Prop := fun v j => ¬ certain G σ v j
/-- Conformance read from the possible violations. -/
abbrev C2 (G : Graph) (σ : Schema) : Term → Nat → Prop := fun v j => ¬ possible G σ v j

mutual
theorem rep_good : ∀ (s : Shape) (k : Nat), Rep σ k s →
    ∀ x, (certain G σ x k ↔ ¬ Conforms G s x) ∧ (possible G σ x k ↔ ¬ Conforms G s x)
  | .mk id path tg comps deact sev msgs, k, h, x => by
    obtain ⟨-, -, hp, hd, -, -, hc⟩ := h
    have hcs := compsRep_good comps _ hc path x
    rw [certain_iff, possible_iff]
    simp only [violOp, Conforms, hp, hd]
    rw [hcs.1]
    constructor
    · cases deact <;> simp
    · rw [← hcs.1, hcs.2]; cases deact <;> simp
theorem compsRep_good : ∀ (cs : List Component) (rcs : List RComponent), CompsRep σ rcs cs →
    ∀ path x, (CompsHold G path cs x ↔ ∀ rc ∈ rcs, CompHoldsR G (C1 G σ) (C2 G σ) path rc x) ∧
      (CompsHold G path cs x ↔ ∀ rc ∈ rcs, CompHoldsR G (C2 G σ) (C1 G σ) path rc x)
  | [], [], _, _, _ => by simp [CompsHold]
  | c :: cs, rc :: rcs, h, path, x => by
    have a := compRep_good c rc h.1 path x
    have b := compsRep_good cs rcs h.2 path x
    simp only [CompsHold, List.forall_mem_cons]
    exact ⟨and_congr a.1 b.1, and_congr a.2 b.2⟩
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim
theorem compRep_good : ∀ (c : Component) (rc : RComponent), CompRep σ rc c →
    ∀ path x, (CompHolds G path c x ↔ CompHoldsR G (C1 G σ) (C2 G σ) path rc x) ∧
      (CompHolds G path c x ↔ CompHoldsR G (C2 G σ) (C1 G σ) path rc x)
  | .not s, rc, h, path, x => by
    cases rc <;> simp only [CompRep] at h
    have g := rep_good s _ h
    have g1 : ∀ v, Conforms G s v ↔ ¬ certain G σ v _ := fun v => by rw [(g v).1, Classical.not_not]
    have g2 : ∀ v, Conforms G s v ↔ ¬ possible G σ v _ := fun v => by rw [(g v).2, Classical.not_not]
    exact ⟨by simp only [CompHolds, CompHoldsR, g2], by simp only [CompHolds, CompHoldsR, g1]⟩
  | .and ss, rc, h, path, x => by
    cases rc <;> simp only [CompRep] at h
    have a := listRep_good ss _ h
    exact ⟨by simp only [CompHolds, CompHoldsR, agree_all a.1],
      by simp only [CompHolds, CompHoldsR, agree_all a.2]⟩
  | .or ss, rc, h, path, x => by
    cases rc <;> simp only [CompRep] at h
    have a := listRep_good ss _ h
    exact ⟨by simp only [CompHolds, CompHoldsR, agree_some a.1],
      by simp only [CompHolds, CompHoldsR, agree_some a.2]⟩
  | .xone ss, rc, h, path, x => by
    cases rc <;> simp only [CompRep] at h
    have a := listRep_good ss _ h
    exact ⟨by simp only [CompHolds, CompHoldsR, agree_one a.1 a.2],
      by simp only [CompHolds, CompHoldsR, agree_one a.2 a.1]⟩
  | .node s, rc, h, path, x => by
    cases rc <;> simp only [CompRep] at h
    have g := rep_good s _ h
    have g1 : ∀ v, Conforms G s v ↔ ¬ certain G σ v _ := fun v => by rw [(g v).1, Classical.not_not]
    have g2 : ∀ v, Conforms G s v ↔ ¬ possible G σ v _ := fun v => by rw [(g v).2, Classical.not_not]
    exact ⟨by simp only [CompHolds, CompHoldsR, g1], by simp only [CompHolds, CompHoldsR, g2]⟩
  | .property s, rc, h, path, x => by
    cases rc <;> simp only [CompRep] at h
    have g := rep_good s _ h
    have g1 : ∀ v, Conforms G s v ↔ ¬ certain G σ v _ := fun v => by rw [(g v).1, Classical.not_not]
    have g2 : ∀ v, Conforms G s v ↔ ¬ possible G σ v _ := fun v => by rw [(g v).2, Classical.not_not]
    exact ⟨by simp only [CompHolds, CompHoldsR, g1], by simp only [CompHolds, CompHoldsR, g2]⟩
  | .qualifiedMin s n sibs, rc, h, path, x => by
    cases rc <;> simp only [CompRep] at h
    obtain ⟨h1, rfl, h3⟩ := h
    have g := rep_good s _ h1
    have g1 : ∀ v, Conforms G s v ↔ ¬ certain G σ v _ := fun v => by rw [(g v).1, Classical.not_not]
    have g2 : ∀ v, Conforms G s v ↔ ¬ possible G σ v _ := fun v => by rw [(g v).2, Classical.not_not]
    have a := listRep_good sibs _ h3
    simp only [CompHolds, CompHoldsR]
    exact ⟨by simp only [C1, C2, g1, agree_none a.2], by simp only [C1, C2, g2, agree_none a.1]⟩
  | .qualifiedMax s n sibs, rc, h, path, x => by
    cases rc <;> simp only [CompRep] at h
    obtain ⟨h1, rfl, h3⟩ := h
    have g := rep_good s _ h1
    have g1 : ∀ v, Conforms G s v ↔ ¬ certain G σ v _ := fun v => by rw [(g v).1, Classical.not_not]
    have g2 : ∀ v, Conforms G s v ↔ ¬ possible G σ v _ := fun v => by rw [(g v).2, Classical.not_not]
    have a := listRep_good sibs _ h3
    simp only [CompHolds, CompHoldsR]
    exact ⟨by simp only [C1, C2, g2, agree_none a.1], by simp only [C1, C2, g1, agree_none a.2]⟩
  | .test t, rc, h, path, x => by
    cases rc <;> simp only [CompRep] at h
    subst h; exact ⟨Iff.rfl, Iff.rfl⟩
  | .class_ t, rc, h, path, x => by
    cases rc <;> simp only [CompRep] at h
    subst h; exact ⟨Iff.rfl, Iff.rfl⟩
  | .minCount t, rc, h, path, x => by
    cases rc <;> simp only [CompRep] at h
    subst h; exact ⟨Iff.rfl, Iff.rfl⟩
  | .maxCount t, rc, h, path, x => by
    cases rc <;> simp only [CompRep] at h
    subst h; exact ⟨Iff.rfl, Iff.rfl⟩
  | .uniqueLang, rc, h, path, x => by
    cases rc <;> simp only [CompRep] at h
    exact ⟨Iff.rfl, Iff.rfl⟩
  | .equals t, rc, h, path, x => by
    cases rc <;> simp only [CompRep] at h
    subst h; exact ⟨Iff.rfl, Iff.rfl⟩
  | .disjoint t, rc, h, path, x => by
    cases rc <;> simp only [CompRep] at h
    subst h; exact ⟨Iff.rfl, Iff.rfl⟩
  | .lessThan t, rc, h, path, x => by
    cases rc <;> simp only [CompRep] at h
    subst h; exact ⟨Iff.rfl, Iff.rfl⟩
  | .lessThanOrEquals t, rc, h, path, x => by
    cases rc <;> simp only [CompRep] at h
    subst h; exact ⟨Iff.rfl, Iff.rfl⟩
  | .closed t, rc, h, path, x => by
    cases rc <;> simp only [CompRep] at h
    subst h; exact ⟨Iff.rfl, Iff.rfl⟩
  | .hasValue t, rc, h, path, x => by
    cases rc <;> simp only [CompRep] at h
    subst h; exact ⟨Iff.rfl, Iff.rfl⟩
theorem listRep_good : ∀ (ss : List Shape) (js : List Nat), ListRep σ js ss →
    Agree G (C1 G σ) js ss ∧ Agree G (C2 G σ) js ss
  | [], [], _ => ⟨trivial, trivial⟩
  | s :: ss, j :: js, h => by
    have g := rep_good s j h.1
    have r := listRep_good ss js h.2
    exact ⟨⟨fun v => by simp only [C1]; rw [(g v).1, Classical.not_not], r.1⟩,
      ⟨fun v => by simp only [C2]; rw [(g v).2, Classical.not_not], r.2⟩⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
end

-- @tg: implements:: [[openspec:shacl-core#Agreement with the tree semantics]]
/-- On an index that stands for a tree, the typing is two-valued and is `Conforms`. -/
theorem typing_of_rep {s : Shape} {k : Nat} (h : Rep σ k s) (x : Term) :
    (Typing G σ x k = .conforms ↔ Conforms G s x) ∧ (Typing G σ x k = .violates ↔ ¬ Conforms G s x) := by
  have g := rep_good (G := G) s k h x
  rw [typing_conforms, typing_violates, g.1, g.2]
  exact ⟨by simp, Iff.rfl⟩

/-- An index standing for a tree has the tree's node, path and components. -/
theorem rep_comp {s : Shape} {k : Nat} (h : Rep σ k s) {rc : RComponent} (hrc : rc ∈ (σ.get k).comps) :
    (σ.get k).id = s.id ∧ (σ.get k).path = s.path ∧ ∃ c ∈ s.comps, CompRep σ rc c := by
  obtain ⟨id, path, tg, comps, deact, sev, msgs⟩ := s
  obtain ⟨-, hi, hp, -, -, -, hc⟩ := h
  refine ⟨hi, hp, ?_⟩
  clear hi hp
  revert hc
  generalize (σ.get k).comps = rcs at hrc
  induction comps generalizing rcs with
  | nil => intro hc; cases rcs with
    | nil => exact absurd hrc List.not_mem_nil
    | cons _ _ => exact hc.elim
  | cons c cs ih => intro hc; cases rcs with
    | nil => exact absurd hrc List.not_mem_nil
    | cons rc' rcs =>
      rcases List.mem_cons.1 hrc with rfl | hm
      · exact ⟨c, List.mem_cons_self, hc.1⟩
      · obtain ⟨c', hc', h'⟩ := ih rcs hm hc.2
        exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩

theorem compRep_iri {rc : RComponent} {c : Component} (h : CompRep σ rc c) : rc.iri = c.iri := by
  cases c <;> cases rc <;> simp only [CompRep] at h <;> (try subst h) <;> rfl

end Rep

/-! ## The schema of tree shapes -/

section Flat

theorem FlatAcc.get_schema (acc : FlatAcc) (k : Nat) :
    acc.schema.get k = ((acc[k]?).map (·.1)).getD default := by
  simp [FlatAcc.schema, Schema.get, Array.getD_eq_getD_getElem?]

theorem FlatAcc.size_schema (acc : FlatAcc) : acc.schema.size = acc.length := by
  simp [FlatAcc.schema, Schema.size]

/-- `σ'` extends `σ`: it has the same shapes at the indices of `σ`. -/
def Sub (σ σ' : Schema) : Prop := ∀ k < σ.size, k < σ'.size ∧ σ'.get k = σ.get k

theorem sub_append (acc l : FlatAcc) : Sub acc.schema (acc ++ l).schema := by
  intro k hk
  rw [FlatAcc.size_schema] at hk
  refine ⟨by rw [FlatAcc.size_schema, List.length_append]; omega, ?_⟩
  rw [FlatAcc.get_schema, FlatAcc.get_schema, List.getElem?_append_left hk]

variable {σ σ' : Schema}

mutual
theorem rep_mono (hσ : Sub σ σ') : ∀ (s : Shape) (k : Nat), Rep σ k s → Rep σ' k s
  | .mk id path tg comps deact sev msgs, k, h => by
    obtain ⟨hk, h1, h2, h3, h4, h5, h6⟩ := h
    obtain ⟨hk', hg⟩ := hσ k hk
    simp only [Rep, hg]
    exact ⟨hk', h1, h2, h3, h4, h5, compsRep_mono hσ comps _ h6⟩
theorem compsRep_mono (hσ : Sub σ σ') : ∀ (cs : List Component) (rcs : List RComponent),
    CompsRep σ rcs cs → CompsRep σ' rcs cs
  | [], [], _ => trivial
  | c :: cs, rc :: rcs, h => ⟨compRep_mono hσ c rc h.1, compsRep_mono hσ cs rcs h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
theorem compRep_mono (hσ : Sub σ σ') : ∀ (c : Component) (rc : RComponent),
    CompRep σ rc c → CompRep σ' rc c
  | .not s, rc, h => by
    cases rc <;> simp only [CompRep] at h ⊢; exact rep_mono hσ s _ h
  | .node s, rc, h => by
    cases rc <;> simp only [CompRep] at h ⊢; exact rep_mono hσ s _ h
  | .property s, rc, h => by
    cases rc <;> simp only [CompRep] at h ⊢; exact rep_mono hσ s _ h
  | .and ss, rc, h => by
    cases rc <;> simp only [CompRep] at h ⊢; exact listRep_mono hσ ss _ h
  | .or ss, rc, h => by
    cases rc <;> simp only [CompRep] at h ⊢; exact listRep_mono hσ ss _ h
  | .xone ss, rc, h => by
    cases rc <;> simp only [CompRep] at h ⊢; exact listRep_mono hσ ss _ h
  | .qualifiedMin s n ss, rc, h => by
    cases rc <;> simp only [CompRep] at h ⊢
    exact ⟨rep_mono hσ s _ h.1, h.2.1, listRep_mono hσ ss _ h.2.2⟩
  | .qualifiedMax s n ss, rc, h => by
    cases rc <;> simp only [CompRep] at h ⊢
    exact ⟨rep_mono hσ s _ h.1, h.2.1, listRep_mono hσ ss _ h.2.2⟩
  | .test _, rc, h => by cases rc <;> simp only [CompRep] at h ⊢; exact h
  | .class_ _, rc, h => by cases rc <;> simp only [CompRep] at h ⊢; exact h
  | .minCount _, rc, h => by cases rc <;> simp only [CompRep] at h ⊢; exact h
  | .maxCount _, rc, h => by cases rc <;> simp only [CompRep] at h ⊢; exact h
  | .uniqueLang, rc, h => by cases rc <;> simp only [CompRep] at h ⊢
  | .equals _, rc, h => by cases rc <;> simp only [CompRep] at h ⊢; exact h
  | .disjoint _, rc, h => by cases rc <;> simp only [CompRep] at h ⊢; exact h
  | .lessThan _, rc, h => by cases rc <;> simp only [CompRep] at h ⊢; exact h
  | .lessThanOrEquals _, rc, h => by cases rc <;> simp only [CompRep] at h ⊢; exact h
  | .closed _, rc, h => by cases rc <;> simp only [CompRep] at h ⊢; exact h
  | .hasValue _, rc, h => by cases rc <;> simp only [CompRep] at h ⊢; exact h
theorem listRep_mono (hσ : Sub σ σ') : ∀ (ss : List Shape) (js : List Nat),
    ListRep σ js ss → ListRep σ' js ss
  | [], [], _ => trivial
  | s :: ss, j :: js, h => ⟨rep_mono hσ s j h.1, listRep_mono hσ ss js h.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
end

/-- Every numbered shape stands for its tree. -/
def FlatInv (acc : FlatAcc) : Prop := ∀ k p, acc[k]? = some p → Rep acc.schema k p.2

/-- What numbering a shape gives. -/
def SpecShape (top : Bool) (acc : FlatAcc) (s : Shape) (r : FlatAcc × Nat) : Prop :=
  (∃ l, r.1 = acc ++ l) ∧ FlatInv r.1 ∧
    (∃ R : RShape, r.1[r.2]? = some (R, s) ∧ R.targets = if top then s.targets else []) ∧
    (∀ k p, acc.length ≤ k → r.1[k]? = some p → k ≠ r.2 → p.1.targets = [])

/-- What numbering components or a list of shapes gives. -/
def SpecRest {β : Type} (acc : FlatAcc) (P : Schema → β → Prop) (r : FlatAcc × β) : Prop :=
  (∃ l, r.1 = acc ++ l) ∧ FlatInv r.1 ∧ P r.1.schema r.2 ∧
    (∀ k p, acc.length ≤ k → r.1[k]? = some p → p.1.targets = [])

theorem SpecShape.rest {acc : FlatAcc} {s : Shape} {r : FlatAcc × Nat} (h : SpecShape false acc s r) :
    SpecRest acc (fun σ k => Rep σ k s) r := by
  obtain ⟨he, hi, ⟨R, hR, ht⟩, hn⟩ := h
  refine ⟨he, hi, hi _ _ hR, fun k p hk hp => ?_⟩
  by_cases hkr : k = r.2
  · subst hkr; rw [hR] at hp; cases hp; simpa using ht
  · exact hn k p hk hp hkr

theorem SpecRest.chain {β γ : Type} {acc : FlatAcc} {P : Schema → β → Prop} {Q : Schema → γ → Prop}
    {r : FlatAcc × β} {r' : FlatAcc × γ} (hP : ∀ {σ σ'} b, Sub σ σ' → P σ b → P σ' b)
    (h : SpecRest acc P r) (h' : SpecRest r.1 Q r') :
    SpecRest acc (fun σ (bc : β × γ) => P σ bc.1 ∧ Q σ bc.2) (r'.1, (r.2, r'.2)) := by
  obtain ⟨⟨l, hl⟩, hi, hp, hn⟩ := h
  obtain ⟨⟨l', hl'⟩, hi', hq, hn'⟩ := h'
  refine ⟨⟨l ++ l', by rw [hl', hl, List.append_assoc]⟩, hi', ⟨hP _ (by rw [hl']; exact sub_append _ _) hp, hq⟩,
    fun k p hk hkp => ?_⟩
  by_cases hk' : k < r.1.length
  · rw [hl', List.getElem?_append_left hk'] at hkp
    exact hn k p hk hkp
  · exact hn' k p (by omega) hkp

theorem SpecRest.same {β : Type} {acc : FlatAcc} {P : Schema → β → Prop} {b : β} (hi : FlatInv acc)
    (h : P acc.schema b) : SpecRest acc P (acc, b) :=
  ⟨⟨[], by simp⟩, hi, h, fun k p hk hp => by
    rw [List.getElem?_eq_none (by omega)] at hp; cases hp⟩

theorem SpecRest.map {β γ : Type} {acc : FlatAcc} {P : Schema → β → Prop} {Q : Schema → γ → Prop}
    {r : FlatAcc × β} (f : β → γ) (hf : ∀ σ b, P σ b → Q σ (f b)) (h : SpecRest acc P r) :
    SpecRest acc Q (r.1, f r.2) := ⟨h.1, h.2.1, hf _ _ h.2.2.1, h.2.2.2⟩

mutual
theorem flatShape_spec (top : Bool) : ∀ (s : Shape) (acc : FlatAcc), FlatInv acc →
    SpecShape top acc s (flatShape top acc s)
  | .mk id path tg comps deact sev msgs, acc, hi => by
    have h := flatComps_spec comps acc hi
    obtain ⟨⟨l, hl⟩, hi1, hc, hn⟩ := h
    simp only [flatShape]
    generalize flatComps acc comps = r at hl hi1 hc hn
    have hsub := sub_append r.1 [(⟨id, path, if top then tg else [], r.2, deact, sev, msgs⟩,
      .mk id path tg comps deact sev msgs)]
    refine ⟨⟨l ++ _, by rw [hl, List.append_assoc]⟩, fun k p hk => ?_,
      ⟨⟨id, path, if top then tg else [], r.2, deact, sev, msgs⟩, by simp, rfl⟩,
      fun k p hk hkp hne => ?_⟩
    · by_cases hk' : k < r.1.length
      · rw [List.getElem?_append_left hk'] at hk
        exact rep_mono hsub _ _ (hi1 k p hk)
      · have hk2 : k = r.1.length := by
          have := (List.getElem?_eq_some_iff.1 hk).1; simp at this; omega
        subst hk2
        rw [List.getElem?_append_right (by omega)] at hk
        simp at hk; subst hk
        have hget : (r.1 ++ [((⟨id, path, if top then tg else [], r.2, deact, sev, msgs⟩ : RShape),
            Shape.mk id path tg comps deact sev msgs)]).schema.get r.1.length =
            (⟨id, path, if top then tg else [], r.2, deact, sev, msgs⟩ : RShape) := by
          rw [FlatAcc.get_schema]; simp
        unfold Rep
        rw [hget, FlatAcc.size_schema]
        exact ⟨by simp, rfl, rfl, rfl, rfl, rfl, compsRep_mono hsub comps _ hc⟩
    · by_cases hk' : k < r.1.length
      · rw [List.getElem?_append_left hk'] at hkp
        exact hn k p hk hkp
      · have := (List.getElem?_eq_some_iff.1 hkp).1; simp at this; omega
theorem flatComps_spec : ∀ (cs : List Component) (acc : FlatAcc), FlatInv acc →
    SpecRest acc (fun σ rcs => CompsRep σ rcs cs) (flatComps acc cs)
  | [], acc, hi => by simp only [flatComps]; exact SpecRest.same hi trivial
  | c :: cs, acc, hi => by
    have h := flatComp_spec c acc hi
    have h' := flatComps_spec cs _ h.2.1
    simp only [flatComps]
    exact SpecRest.map (Q := fun σ rcs => CompsRep σ rcs (c :: cs))
      (fun (bc : RComponent × List RComponent) => bc.1 :: bc.2) (fun _ _ hb => hb)
      (SpecRest.chain (fun b hs hb => compRep_mono hs c b hb) h h')
theorem flatComp_spec : ∀ (c : Component) (acc : FlatAcc), FlatInv acc →
    SpecRest acc (fun σ rc => CompRep σ rc c) (flatComp acc c)
  | .not s, acc, hi => by
    simp only [flatComp]
    exact SpecRest.map RComp.not (fun _ _ hb => hb) (flatShape_spec false s acc hi).rest
  | .node s, acc, hi => by
    simp only [flatComp]
    exact SpecRest.map RComp.node (fun _ _ hb => hb) (flatShape_spec false s acc hi).rest
  | .property s, acc, hi => by
    simp only [flatComp]
    exact SpecRest.map RComp.property (fun _ _ hb => hb) (flatShape_spec false s acc hi).rest
  | .and ss, acc, hi => by
    simp only [flatComp]
    exact SpecRest.map RComp.and (fun _ _ hb => hb) (flatList_spec ss acc hi)
  | .or ss, acc, hi => by
    simp only [flatComp]
    exact SpecRest.map RComp.or (fun _ _ hb => hb) (flatList_spec ss acc hi)
  | .xone ss, acc, hi => by
    simp only [flatComp]
    exact SpecRest.map RComp.xone (fun _ _ hb => hb) (flatList_spec ss acc hi)
  | .qualifiedMin s n ss, acc, hi => by
    have h := (flatShape_spec false s acc hi).rest
    have h' := flatList_spec ss _ h.2.1
    simp only [flatComp]
    exact SpecRest.map (Q := fun σ rc => CompRep σ rc (.qualifiedMin s n ss))
      (fun (bc : Nat × List Nat) => RComp.qualifiedMin bc.1 n bc.2)
      (fun _ _ hb => ⟨hb.1, rfl, hb.2⟩) (SpecRest.chain (fun b hs hb => rep_mono hs s b hb) h h')
  | .qualifiedMax s n ss, acc, hi => by
    have h := (flatShape_spec false s acc hi).rest
    have h' := flatList_spec ss _ h.2.1
    simp only [flatComp]
    exact SpecRest.map (Q := fun σ rc => CompRep σ rc (.qualifiedMax s n ss))
      (fun (bc : Nat × List Nat) => RComp.qualifiedMax bc.1 n bc.2)
      (fun _ _ hb => ⟨hb.1, rfl, hb.2⟩) (SpecRest.chain (fun b hs hb => rep_mono hs s b hb) h h')
  | .test _, acc, hi => SpecRest.same hi rfl
  | .class_ _, acc, hi => SpecRest.same hi rfl
  | .minCount _, acc, hi => SpecRest.same hi rfl
  | .maxCount _, acc, hi => SpecRest.same hi rfl
  | .uniqueLang, acc, hi => SpecRest.same hi trivial
  | .equals _, acc, hi => SpecRest.same hi rfl
  | .disjoint _, acc, hi => SpecRest.same hi rfl
  | .lessThan _, acc, hi => SpecRest.same hi rfl
  | .lessThanOrEquals _, acc, hi => SpecRest.same hi rfl
  | .closed _, acc, hi => SpecRest.same hi rfl
  | .hasValue _, acc, hi => SpecRest.same hi rfl
theorem flatList_spec : ∀ (ss : List Shape) (acc : FlatAcc), FlatInv acc →
    SpecRest acc (fun σ js => ListRep σ js ss) (flatList acc ss)
  | [], acc, hi => by simp only [flatList]; exact SpecRest.same hi trivial
  | s :: ss, acc, hi => by
    have h := (flatShape_spec false s acc hi).rest
    have h' := flatList_spec ss _ h.2.1
    simp only [flatList]
    exact SpecRest.map (Q := fun σ js => ListRep σ js (s :: ss))
      (fun (bc : Nat × List Nat) => bc.1 :: bc.2) (fun _ _ hb => hb)
      (SpecRest.chain (fun b hs hb => rep_mono hs s b hb) h h')
end

/-- What numbering the trees of a list gives: every index stands for its tree, only the
roots have targets, and every root has its own. -/
def FlatRoots (acc : FlatAcc) (D : List Shape) : Prop :=
  FlatInv acc ∧ (∀ (k : Nat) (p : RShape × Shape), acc[k]? = some p →
      p.1.targets = [] ∨ (p.2 ∈ D ∧ p.1.targets = p.2.targets)) ∧
    ∀ s ∈ D, ∃ (k : Nat) (R : RShape), acc[k]? = some (R, s) ∧ R.targets = s.targets

theorem flatRoots_foldl : ∀ (S : List Shape) (acc : FlatAcc) (D : List Shape), FlatRoots acc D →
    FlatRoots (S.foldl (fun acc s => (flatShape true acc s).1) acc) (D ++ S)
  | [], acc, D, h => by simpa using h
  | s :: S, acc, D, h => by
    simp only [List.foldl_cons]
    have := flatRoots_foldl S (flatShape true acc s).1 (D ++ [s]) ?_
    · simpa using this
    obtain ⟨hi, ht, hr⟩ := h
    obtain ⟨⟨l, hl⟩, hi', ⟨R, hR, hRt⟩, hn⟩ := flatShape_spec true s acc hi
    refine ⟨hi', fun k p hk => ?_, fun s' hs' => ?_⟩
    · by_cases hk' : k < acc.length
      · rw [hl, List.getElem?_append_left hk'] at hk
        rcases ht k p hk with h1 | ⟨h1, h2⟩
        · exact .inl h1
        · exact .inr ⟨List.mem_append_left _ h1, h2⟩
      · by_cases hkr : k = (flatShape true acc s).2
        · subst hkr; rw [hR] at hk; cases hk
          exact .inr ⟨by simp, by simpa using hRt⟩
        · exact .inl (hn k p (by omega) hk hkr)
    · rcases List.mem_append.1 hs' with hs' | hs'
      · obtain ⟨k, R', hk, hkt⟩ := hr s' hs'
        refine ⟨k, R', ?_, hkt⟩
        rw [hl, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hk).1, hk]
      · rw [List.mem_singleton.1 hs']
        exact ⟨_, R, hR, by simpa using hRt⟩

theorem flatRoots_flatShapes (S : List Shape) : FlatRoots (flatShapes S) S := by
  have := flatRoots_foldl S [] [] ⟨fun k p h => by simp at h, fun k p h => by simp at h, fun s h => by simp at h⟩
  simpa [flatShapes] using this

end Flat

section OfShapes

variable {G : Graph}

theorem rep_ofShapes {S : List Shape} {k : Nat} {p : RShape × Shape} (h : (flatShapes S)[k]? = some p) :
    Rep (Schema.ofShapes S) k p.2 :=
  (flatRoots_flatShapes S).1 k p h

-- @tg: implements:: [[openspec:shacl-core#Agreement with the tree semantics]]
/-- On the schema of tree shapes, the typing of a subshape is two-valued and is `Conforms`. -/
theorem typing_ofShapes (S : List Shape) (s : Shape) (hs : s ∈ Schema.subshapes S) (x : Term) :
    (Typing G (Schema.ofShapes S) x (Schema.idx S s) = .conforms ↔ Conforms G s x) ∧
    (Typing G (Schema.ofShapes S) x (Schema.idx S s) = .violates ↔ ¬ Conforms G s x) := by
  have hlt : Schema.idx S s < (Schema.subshapes S).length :=
    List.findIdx_lt_length_of_exists ⟨s, hs, by simp⟩
  have heq : (Schema.subshapes S)[Schema.idx S s] = s := by
    have := List.findIdx_getElem (w := hlt)
    unfold Schema.idx at this ⊢
    simpa using this
  have hlt' : Schema.idx S s < (flatShapes S).length := by simpa [Schema.subshapes] using hlt
  have hp : (flatShapes S)[Schema.idx S s]? = some (flatShapes S)[Schema.idx S s] :=
    List.getElem?_eq_getElem hlt'
  have h2 : ((flatShapes S)[Schema.idx S s]).2 = s := by simpa [Schema.subshapes] using heq
  have := rep_ofShapes hp
  rw [h2] at this
  exact typing_of_rep this x

theorem get_ofShapes {S : List Shape} {k : Nat} {p : RShape × Shape} (h : (flatShapes S)[k]? = some p) :
    (Schema.ofShapes S).get k = p.1 := by
  simp [Schema.ofShapes, FlatAcc.get_schema, h]

theorem exists_ofShapes {S : List Shape} {k : Nat} (hk : k < (Schema.ofShapes S).size) :
    ∃ p, (flatShapes S)[k]? = some p := by
  rw [Schema.ofShapes, FlatAcc.size_schema] at hk
  exact ⟨_, List.getElem?_eq_getElem hk⟩

-- @tg: implements:: [[openspec:shacl-core#Agreement with the tree semantics]]
/-- The data graph conforms to the schema of tree shapes exactly when it conforms to the
trees. -/
theorem schemaConforms_ofShapes (S : List Shape) :
    SchemaConforms G (Schema.ofShapes S) ↔ DataConforms G S := by
  obtain ⟨hi, ht, hr⟩ := flatRoots_flatShapes S
  constructor
  · intro h s hs x hx
    obtain ⟨k, R, hk, hkt⟩ := hr s hs
    have hlt : k < (Schema.ofShapes S).size := by
      rw [Schema.ofShapes, FlatAcc.size_schema]; exact (List.getElem?_eq_some_iff.1 hk).1
    have hf : IsFocusR G ((Schema.ofShapes S).get k) x := by
      rw [get_ofShapes hk, IsFocusR, hkt]; exact hx
    exact (typing_of_rep (rep_ofShapes hk) x).1.1 (h k hlt x hf)
  · intro h k hk x hx
    obtain ⟨p, hp⟩ := exists_ofShapes hk
    rw [get_ofShapes hp] at hx
    rcases ht k p hp with h1 | ⟨h1, h2⟩
    · obtain ⟨tg, htg, -⟩ := hx; rw [h1] at htg; exact absurd htg List.not_mem_nil
    · have hc : Conforms G p.2 x := h p.2 h1 x (by rw [IsFocus, ← h2]; exact hx)
      exact (typing_of_rep (rep_ofShapes hp) x).1.2 hc

/-- A real violation under the typing of a schema of trees is a real violation of a tree. -/
theorem violationR_ofShapes {S : List Shape} {r : Result} (h : ViolationR G (Schema.ofShapes S) r) :
    Violation G r := by
  obtain ⟨i, hi, hid, rc, hrc, hiri, -, hn⟩ := h
  obtain ⟨p, hp⟩ := exists_ofShapes hi
  have hrep := rep_ofShapes hp
  obtain ⟨h1, h2, c, hc, hcr⟩ := rep_comp hrep hrc
  refine ⟨p.2, h1.symm.trans hid, c, hc, (compRep_iri hcr).symm.trans hiri, fun hh => hn ?_⟩
  rw [h2]
  exact ((compRep_good c rc hcr p.2.path r.focus).1).1 hh

end OfShapes

/-! ## Stratified schemas -/

section Strat

variable {G : Graph} {σ : Schema}

/-- On a set of shapes closed under positive references, the least violations depend only on
the negative reading at the negative references of the set. -/
theorem stable_le_on (Z : Nat → Prop)
    (hZ : ∀ i, Z i → ∀ c ∈ (σ.get i).comps, ∀ j ∈ c.posRefs, Z j) {W W' : Assign}
    (hW : ∀ i, Z i → ∀ c ∈ (σ.get i).comps, ∀ j ∈ c.negRefs, ∀ v, W' v j → W v j)
    {x : Term} {i : Nat} (hi : Z i) (h : stable G σ W x i) : stable G σ W' x i := by
  refine lfp_le (f := fun V => violOp G σ V W) (V := fun y j => Z j → stable G σ W' y j) ?_ h hi
  intro y j hy hj
  apply stable_iff.2
  exact violOp_le_on (fun c hc _ _ k hk hY => hY (hZ j hj c hc k hk))
    (fun c hc v _ k hk hw => hW j hj c hc k hk v hw) hy

theorem edge_of_pos {a j : Nat} {c : RComponent} (hc : c ∈ (σ.get a).comps) (hj : j ∈ c.posRefs) :
    σ.Edge a j := by
  rcases RComp.mem_posRefs.1 hj with h | h
  · exact ⟨_, σ.mem_refs.2 ⟨c, hc, h⟩⟩
  · exact ⟨_, σ.mem_refs.2 ⟨c, hc, h⟩⟩

theorem negEdge_of_neg {a j : Nat} {c : RComponent} (hc : c ∈ (σ.get a).comps) (hj : j ∈ c.negRefs) :
    σ.NegEdge a j := by
  rcases RComp.mem_negRefs.1 hj with h | h
  · exact .inl (σ.mem_refs.2 ⟨c, hc, h⟩)
  · exact .inr (σ.mem_refs.2 ⟨c, hc, h⟩)

/-- The number of shapes below a shape. -/
noncomputable def below (σ : Schema) (i : Nat) : Nat := (σ.nodes.filter fun k => decide (σ.Above i k)).length

theorem below_lt (hs : σ.Stratified) {i j : Nat} (h : σ.Above i j) : below σ j < below σ i := by
  unfold below
  refine length_filter_lt_of_imp (fun k _ hk => ?_) h.mem_nodes (by simpa using h)
    (by simpa using Above.irrefl hs j)
  simp only [decide_eq_true_eq] at hk ⊢
  exact h.trans hk

theorem certain_iff_possible_aux (hs : σ.Stratified) :
    ∀ n i, below σ i ≤ n → ∀ k, σ.Reach i k → ∀ x, certain G σ x k ↔ possible G σ x k := by
  intro n
  induction n with
  | zero =>
    intro i hm k hk x
    have hneg : ∀ a, σ.Reach i a → ∀ c ∈ (σ.get a).comps, ∀ j ∈ c.negRefs, False := by
      intro a ha c hc j hj
      have := below_lt hs ⟨a, j, ha, negEdge_of_neg hc hj, .refl⟩
      omega
    rw [certain_iff_stable]
    constructor
    · exact stable_le_on (σ.Reach i) (fun a ha c hc j hj => ha.tail (edge_of_pos hc hj))
        (fun a ha c hc j hj => (hneg a ha c hc j hj).elim) hk
    · exact stable_le_on (σ.Reach i) (fun a ha c hc j hj => ha.tail (edge_of_pos hc hj))
        (fun a ha c hc j hj => (hneg a ha c hc j hj).elim) hk
  | succ n ih =>
    intro i hm k hk x
    have hneg : ∀ a, σ.Reach i a → ∀ c ∈ (σ.get a).comps, ∀ j ∈ c.negRefs, ∀ v,
        certain G σ v j ↔ possible G σ v j := by
      intro a ha c hc j hj v
      have := below_lt hs ⟨a, j, ha, negEdge_of_neg hc hj, .refl⟩
      exact ih j (by omega) j .refl v
    rw [certain_iff_stable]
    constructor
    · exact stable_le_on (σ.Reach i) (fun a ha c hc j hj => ha.tail (edge_of_pos hc hj))
        (fun a ha c hc j hj v hw => (hneg a ha c hc j hj v).1 hw) hk
    · exact stable_le_on (σ.Reach i) (fun a ha c hc j hj => ha.tail (edge_of_pos hc hj))
        (fun a ha c hc j hj v hw => (hneg a ha c hc j hj v).2 hw) hk

theorem certain_iff_possible (hs : σ.Stratified) (x : Term) (i : Nat) :
    certain G σ x i ↔ possible G σ x i :=
  certain_iff_possible_aux hs _ i (Nat.le_refl _) i .refl x

-- @tg: implements:: [[openspec:shacl-core#Agreement with the tree semantics]]
/-- A stratified schema has no undetermined pair. -/
theorem typing_total_of_stratified (hs : σ.Stratified) (x : Term) (i : Nat) :
    Typing G σ x i ≠ .undetermined := by
  rw [Ne, typing_undetermined, ← certain_iff_possible hs]
  exact fun h => h.1 h.2

-- @tg: implements:: [[openspec:shacl-core#Agreement with the tree semantics]]
/-- On a stratified schema, the conforming pairs are the greatest assignment closed under the
components, with negative references read from the typing: they are closed themselves, and
every closed assignment conforms. Stratum by stratum, this is the greatest fixpoint (the
"maximal typing" of ShEx). -/
theorem typing_stratified_greatest (hs : σ.Stratified) :
    (∀ x i, Typing G σ x i = .conforms →
      ¬ violOp G σ (fun v j => Typing G σ v j ≠ .conforms) (fun v j => Typing G σ v j = .violates) x i) ∧
    ∀ Y : Assign,
      (∀ x i, Y x i → ¬ violOp G σ (fun v j => ¬ Y v j) (fun v j => Typing G σ v j = .violates) x i) →
      ∀ x i, Y x i → Typing G σ x i = .conforms := by
  have hnc : ∀ v j, Typing G σ v j ≠ .conforms ↔ certain G σ v j := fun v j => by
    rw [Ne, typing_conforms, ← certain_iff_possible hs]; simp
  refine ⟨fun x i hc hv => ?_, fun Y hY x i hy => ?_⟩
  · rw [typing_conforms] at hc
    refine hc.1 (certain_iff.2 ?_)
    exact (violOp_congr hnc (fun v j => typing_violates.trans (certain_iff_possible hs v j))).1 hv
  · have hp : ¬ possible G σ x i := fun hp => by
      refine hY x i hy ?_
      have := lfp_le (f := fun V => violOp G σ V (certain G σ)) (V := fun v j => ¬ Y v j)
        (fun v j hv hyv => hY v j hyv
          ((violOp_congr (fun _ _ => Iff.rfl) (fun _ _ => typing_violates.symm)).1 hv)) hp
      exact absurd hy this
    rw [typing_conforms]
    exact ⟨fun hc => hp (certain_le_possible hc), hp⟩

/-- An assignment is a supported model (Corman, Reutter and Savković, ISWC 2018): a node
conforms to a shape exactly when the shape is deactivated or every component holds, with every
reference read from the assignment. -/
def IsSupported (G : Graph) (σ : Schema) (C : Assign) : Prop :=
  ∀ x i, C x i ↔ ((σ.get i).deactivated = true ∨ ∀ c ∈ (σ.get i).comps, CompHoldsR G C C (σ.get i).path c x)

-- @tg: implements:: [[openspec:shacl-core#Agreement with the tree semantics]]
/-- A total typing is a supported model. -/
theorem typing_supported (htot : ∀ x i, Typing G σ x i ≠ .undetermined) :
    IsSupported G σ (fun x i => Typing G σ x i = .conforms) := by
  have hcp : ∀ x i, certain G σ x i ↔ possible G σ x i := fun x i =>
    ⟨certain_le_possible, fun hp => Classical.byContradiction fun hc =>
      htot x i (typing_undetermined.2 ⟨hc, hp⟩)⟩
  have hC : ∀ x i, Typing G σ x i = .conforms ↔ ¬ certain G σ x i := fun x i => by
    rw [typing_conforms, hcp]; simp
  intro x i
  show Typing G σ x i = .conforms ↔ _
  rw [hC, certain_iff]
  have e : ∀ c, CompHoldsR G (fun v j => ¬ certain G σ v j) (fun v j => ¬ possible G σ v j)
      (σ.get i).path c x ↔
      CompHoldsR G (fun x i => Typing G σ x i = .conforms) (fun x i => Typing G σ x i = .conforms)
        (σ.get i).path c x := fun c =>
    ⟨CompHoldsR.mono_on (fun v _ j _ h => (hC v j).2 h)
      (fun v _ j _ h hp => (hC v j).1 h ((hcp v j).2 hp)),
     CompHoldsR.mono_on (fun v _ j _ h => (hC v j).1 h)
      (fun v _ j _ h => (hC v j).2 (fun hc => h ((hcp v j).1 hc)))⟩
  simp only [violOp, e]
  cases (σ.get i).deactivated <;> simp

end Strat

end LeanRDF.Shacl
