module
public import LeanRDF.Model.Check
public import LeanRDF.Entailment.DomainRules

@[expose] public section

/-!
# Countermodels under domain rules

A countermodel to `g ∪ R ⊨ q` must satisfy the domain rules `R` as well as the regime. The
presented interpretation of a presentation reads truth off its sort tables, so a rule holds in it
when it holds over the sorts: for every assignment of sorts to the rule's variables, when every
body pattern holds over the sorts, the head does (`Presentation.ruleOK`). Guards are not read:
a guard only narrows the instances of a rule, so a rule that holds over the sorts without its
guards holds with them. A rule with a guard that the countermodel needs is rejected, never
accepted wrongly.

`ruleOK_sound` turns the check into `SimpleInterp.SatisfiesRule`, and
`checkCountermodelUnder_sound_*` an accepted countermodel into non-entailment under `R`. The
check enumerates `n ^ v` assignments for `n` sorts and a rule of `v` variables, within a budget.
-/

namespace LeanRDF

/-- A term without blank nodes, at any depth. -/
def Term.noBNode : Term → Bool
  | .bnode _ => false
  | .triple s p o => s.noBNode && p.noBNode && o.noBNode
  | _ => true

/-- A pattern without blank-node constants, at any depth. -/
def Pat.noBNode : Pat → Bool
  | .var _ => true
  | .const t => t.noBNode
  | .triple s p o => s.noBNode && p.noBNode && o.noBNode

/-- A triple pattern without blank-node constants. -/
def TPat.noBNode (b : TPat) : Bool := b.s.noBNode && b.p.noBNode && b.o.noBNode

/-- A rule without blank-node constants in its body and head. -/
def Rule.noBNode (r : Rule) : Bool := r.body.all TPat.noBNode && r.head.noBNode

end LeanRDF

namespace LeanRDF.Model

namespace Presentation

/-- The sort of a pattern's instance under a sort assignment of its variables, or `none` when a
triple-term pattern does not denote. Constants are read with `sden`; they have no blank nodes. -/
def pden (P : Presentation) (τ : String → Nat) : Pat → Option Nat
  | .var n => some (τ n)
  | .const t => P.sden (fun _ => 0) t
  | .triple s p o =>
    match P.pden τ s, P.pden τ p, P.pden τ o with
    | some a, some b, some c =>
      if P.irB a && P.ipB b && P.irB c then some (P.ttSort a b c) else none
    | _, _, _ => none

/-- A triple pattern holds over the sorts. -/
def pHolds (P : Presentation) (τ : String → Nat) (b : TPat) : Bool :=
  match P.pden τ b.s, P.pden τ b.p, P.pden τ b.o with
  | some a, some b', some c => P.ipB b' && P.ext.contains (b', a, c)
  | _, _, _ => false

/-- Every assignment of the sorts `ks` to the variables `vs`. -/
def varAssign : List String → List Nat → List (List (String × Nat))
  | [], _ => [[]]
  | v :: vs, ks => ks.flatMap fun k => (varAssign vs ks).map ((v, k) :: ·)

/-- An assignment as a function; an unassigned variable gets sort 0. -/
def lookupD (f : List (String × Nat)) (n : String) : Nat := (f.lookup n).getD 0

/-- The variables of a rule's body, each once. -/
def ruleVars (r : Rule) : List String := dedup (r.body.flatMap TPat.vars)

/-- The number of sort assignments the check of a rule enumerates. -/
def ruleSize (P : Presentation) (r : Rule) : Nat := P.n ^ (ruleVars r).length

-- @tg: implements:: [[openspec:domain-rules#Countermodels under domain rules]]
/-- A rule holds over the sorts: it is range-restricted, has no blank-node constants, and every
sort assignment of its variables that makes the body hold makes the head hold. -/
def ruleOK (P : Presentation) (r : Rule) : Bool :=
  decide r.RangeRestricted && r.noBNode &&
    (varAssign (ruleVars r) (List.range P.n)).all fun f =>
      !(r.body.all (P.pHolds (lookupD f))) || P.pHolds (lookupD f) r.head

/-- Check that a presentation satisfies domain rules, enumerating at most `budget` assignments
per rule. -/
def checkRulesModel (P : Presentation) (R : List Rule) (budget : Nat := 1000000) : Except String Unit :=
  match R.find? (fun r => budget < P.ruleSize r) with
  | some r => .error s!"the domain rule {r.name} needs {P.ruleSize r} sort assignments, over the budget of {budget}"
  | none =>
    match R.find? (fun r => !P.ruleOK r) with
    | some r => .error s!"the countermodel does not satisfy the domain rule {r.name}"
    | none => .ok ()

/-! ## Soundness -/

variable {P : Presentation}

theorem sden_noBNode {σ σ' : BlankNode → Nat} : ∀ {t : Term}, t.noBNode = true →
    P.sden σ t = P.sden σ' t
  | .iri _, _ => rfl
  | .lit _, _ => rfl
  | .bnode _, h => by simp [Term.noBNode] at h
  | .triple s p o, h => by
    simp only [Term.noBNode, Bool.and_eq_true] at h
    simp only [sden]
    rw [sden_noBNode (σ := σ) (σ' := σ') h.1.1, sden_noBNode (σ := σ) (σ' := σ') h.1.2,
      sden_noBNode (σ := σ) (σ' := σ') h.2]

/-- The sort assignment of a substitution's instances under a blank-node mapping. -/
noncomputable def sortsOf (hw : P.WellFormed) (A : BlankNode → CDom) (σ : Subst) (n : String) :
    Nat :=
  match (P.interp hw).denote A (σ n) with
  | some x => P.sortOf x
  | none => 0

theorem pden_of_denote (hw : P.WellFormed) {A : BlankNode → CDom} {σ : Subst} :
    ∀ {p : Pat} {x : CDom}, p.noBNode = true → (P.interp hw).denote A (p.apply σ) = some x →
      P.pden (sortsOf hw A σ) p = some (P.sortOf x)
  | .var n, x, _, h => by
    simp only [Pat.apply] at h
    simp only [pden, sortsOf, h]
  | .const t, x, hn, h => by
    simp only [Pat.apply] at h
    simp only [Pat.noBNode] at hn
    simp only [pden]
    rw [sden_noBNode hn]
    exact den_some hw h
  | .triple s p o, x, hn, h => by
    simp only [Pat.noBNode, Bool.and_eq_true] at hn
    simp only [Pat.apply] at h
    obtain ⟨a, b, c, hs, hp, ho, ha, hb, hc, rfl⟩ := (P.interp hw).denote_triple.mp h
    have es := pden_of_denote hw hn.1.1 hs
    have ep := pden_of_denote hw hn.1.2 hp
    have eo := pden_of_denote hw hn.2 ho
    simp only [pden, es, ep, eo]
    have ha : P.irB (P.sortOf a) = true := ha
    have hb : P.ipB (P.sortOf b) = true := hb
    have hc : P.irB (P.sortOf c) = true := hc
    simp [ha, hb, hc]; rfl

theorem vars_denote (hw : P.WellFormed) {A : BlankNode → CDom} {σ : Subst} :
    ∀ {p : Pat} {x : CDom}, (P.interp hw).denote A (p.apply σ) = some x →
      ∀ n ∈ p.vars, ∃ y, (P.interp hw).denote A (σ n) = some y
  | .var n, x, h, m, hm => by
    simp only [Pat.vars, List.mem_singleton] at hm
    subst hm; exact ⟨x, h⟩
  | .const _, _, _, m, hm => by simp [Pat.vars] at hm
  | .triple s p o, _, h, m, hm => by
    simp only [Pat.apply] at h
    obtain ⟨a, b, c, hs, hp, ho, -, -, -, -⟩ := (P.interp hw).denote_triple.mp h
    simp only [Pat.vars, List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · exact vars_denote hw hs m hm
    · exact vars_denote hw hp m hm
    · exact vars_denote hw ho m hm

theorem denote_of_pden (hw : P.WellFormed) {A : BlankNode → CDom} {σ : Subst} :
    ∀ {p : Pat} {k : Nat}, p.noBNode = true →
      (∀ n ∈ p.vars, ∃ y, (P.interp hw).denote A (σ n) = some y) →
      P.pden (sortsOf hw A σ) p = some k →
      ∃ x, (P.interp hw).denote A (p.apply σ) = some x ∧ P.sortOf x = k
  | .var n, k, _, hv, h => by
    obtain ⟨y, hy⟩ := hv n (by simp [Pat.vars])
    simp only [pden, sortsOf, hy, Option.some.injEq] at h
    exact ⟨y, hy, h⟩
  | .const t, k, hn, _, h => by
    simp only [Pat.noBNode] at hn
    simp only [pden] at h
    rw [sden_noBNode (σ' := fun b => P.sortOf (A b)) hn] at h
    exact sden_some hw h
  | .triple s p o, k, hn, hv, h => by
    simp only [Pat.noBNode, Bool.and_eq_true] at hn
    simp only [pden] at h
    split at h
    · rename_i a b c hs hp ho
      split at h
      · rename_i hf
        cases h
        simp only [Bool.and_eq_true] at hf
        obtain ⟨⟨ha, hb⟩, hc⟩ := hf
        have vs : ∀ n ∈ s.vars, _ := fun n hn' => hv n (by simp [Pat.vars, hn'])
        have vp : ∀ n ∈ p.vars, _ := fun n hn' => hv n (by simp [Pat.vars, hn'])
        have vo : ∀ n ∈ o.vars, _ := fun n hn' => hv n (by simp [Pat.vars, hn'])
        obtain ⟨x, hx, rfl⟩ := denote_of_pden hw hn.1.1 vs hs
        obtain ⟨y, hy, rfl⟩ := denote_of_pden hw hn.1.2 vp hp
        obtain ⟨z, hz, rfl⟩ := denote_of_pden hw hn.2 vo ho
        exact ⟨.tt x y z, (P.interp hw).denote_triple.mpr ⟨x, y, z, hx, hy, hz, ha, hb, hc, rfl⟩,
          rfl⟩
      · cases h
    · cases h

theorem pden_congr {τ τ' : String → Nat} : ∀ {p : Pat}, (∀ n ∈ p.vars, τ n = τ' n) →
    P.pden τ p = P.pden τ' p
  | .var n, h => by simp only [pden, h n (by simp [Pat.vars])]
  | .const _, _ => rfl
  | .triple s p o, h => by
    simp only [pden]
    rw [pden_congr (p := s) fun n hn => h n (by simp [Pat.vars, hn]),
      pden_congr (p := p) fun n hn => h n (by simp [Pat.vars, hn]),
      pden_congr (p := o) fun n hn => h n (by simp [Pat.vars, hn])]

theorem pHolds_congr {τ τ' : String → Nat} {b : TPat} (h : ∀ n ∈ b.vars, τ n = τ' n) :
    P.pHolds τ b = P.pHolds τ' b := by
  simp only [pHolds]
  rw [pden_congr (p := b.s) fun n hn => h n (by simp [TPat.vars, hn]),
    pden_congr (p := b.p) fun n hn => h n (by simp [TPat.vars, hn]),
    pden_congr (p := b.o) fun n hn => h n (by simp [TPat.vars, hn])]

theorem pHolds_of_holds (hw : P.WellFormed) {A : BlankNode → CDom} {σ : Subst} {b : TPat}
    (hn : b.noBNode = true) (h : (P.interp hw).Holds A (b.apply σ)) :
    P.pHolds (sortsOf hw A σ) b = true := by
  simp only [TPat.noBNode, Bool.and_eq_true] at hn
  obtain ⟨s, p, o, hs, hp, ho, hP, hE⟩ := h
  simp only [pHolds, pden_of_denote hw hn.1.1 hs, pden_of_denote hw hn.1.2 hp,
    pden_of_denote hw hn.2 ho, Bool.and_eq_true, List.contains_iff_mem]
  exact ⟨hP, hE⟩

theorem holds_of_pHolds (hw : P.WellFormed) {A : BlankNode → CDom} {σ : Subst} {b : TPat}
    (hn : b.noBNode = true) (hv : ∀ n ∈ b.vars, ∃ y, (P.interp hw).denote A (σ n) = some y)
    (h : P.pHolds (sortsOf hw A σ) b = true) : (P.interp hw).Holds A (b.apply σ) := by
  simp only [TPat.noBNode, Bool.and_eq_true] at hn
  unfold pHolds at h
  split at h
  · rename_i a b' c hs hp ho
    simp only [Bool.and_eq_true, List.contains_iff_mem] at h
    obtain ⟨x, hx, rfl⟩ := denote_of_pden hw hn.1.1 (fun n hm => hv n (by simp [TPat.vars, hm])) hs
    obtain ⟨y, hy, rfl⟩ := denote_of_pden hw hn.1.2 (fun n hm => hv n (by simp [TPat.vars, hm])) hp
    obtain ⟨z, hz, rfl⟩ := denote_of_pden hw hn.2 (fun n hm => hv n (by simp [TPat.vars, hm])) ho
    exact ⟨x, y, z, hx, hy, hz, h.1, h.2⟩
  · cases h

theorem mem_varAssign {m : Nat} {τ : String → Nat} : ∀ {vs : List String},
    (∀ v ∈ vs, τ v < m) → ∃ f ∈ varAssign vs (List.range m), ∀ v ∈ vs, lookupD f v = τ v
  | [], _ => ⟨[], by simp [varAssign], by simp⟩
  | v :: vs, h => by
    obtain ⟨f, hf, he⟩ := mem_varAssign (vs := vs) fun w hw => h w (List.mem_cons_of_mem _ hw)
    refine ⟨(v, τ v) :: f, ?_, fun w hw => ?_⟩
    · simp only [varAssign, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨τ v, h v (List.mem_cons_self ..), f, hf, rfl⟩
    · simp only [lookupD, List.lookup]
      by_cases hwv : w = v
      · subst hwv; simp
      · have : (w == v) = false := by simpa using hwv
        rw [this]
        exact he w ((List.mem_cons.1 hw).resolve_left hwv)

-- @tg: implements:: [[openspec:domain-rules#Countermodels under domain rules]]
/-- A rule that holds over the sorts holds in the presented interpretation. -/
theorem ruleOK_sound (hw : P.WellFormed) {r : Rule} (h : P.ruleOK r = true) :
    (P.interp hw).SatisfiesRule r := by
  simp only [ruleOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hrr, hnb⟩, hall⟩ := h
  simp only [Rule.noBNode, Bool.and_eq_true, List.all_eq_true] at hnb
  intro A σ _ hb
  let τ := sortsOf hw A σ
  have hvars : ∀ n ∈ r.body.flatMap TPat.vars, ∃ y, (P.interp hw).denote A (σ n) = some y := by
    intro n hn
    obtain ⟨b, hbm, hn⟩ := List.mem_flatMap.1 hn
    obtain ⟨s, p, o, hs, hp, ho, -, -⟩ := hb b hbm
    simp only [TPat.vars, List.mem_append] at hn
    rcases hn with (hn | hn) | hn
    · exact vars_denote hw (p := b.s) hs n hn
    · exact vars_denote hw (p := b.p) hp n hn
    · exact vars_denote hw (p := b.o) ho n hn
  have hlt : ∀ v ∈ ruleVars r, τ v < P.n := by
    intro v _
    show sortsOf hw A σ v < P.n
    unfold sortsOf
    split
    · exact sortOf_lt hw _
    · exact hw.zero.1
  obtain ⟨f, hf, he⟩ := mem_varAssign hlt
  have hinv : ∀ n ∈ r.body.flatMap TPat.vars, lookupD f n = τ n :=
    fun n hn => he n (mem_dedup.2 hn)
  have hbody : r.body.all (P.pHolds (lookupD f)) = true := by
    rw [List.all_eq_true]
    intro b hbm
    rw [pHolds_congr (τ' := τ) fun n hn => hinv n (List.mem_flatMap.2 ⟨b, hbm, hn⟩)]
    exact pHolds_of_holds hw (hnb.1 b hbm) (hb b hbm)
  have hhead := hall f hf
  rw [hbody] at hhead
  simp only [Bool.not_true, Bool.false_or] at hhead
  rw [pHolds_congr (τ' := τ) fun n hn => hinv n (hrr n hn)] at hhead
  exact holds_of_pHolds hw hnb.2 (fun n hn => hvars n (hrr n hn)) hhead

theorem checkRulesModel_ok {R : List Rule} {budget : Nat}
    (h : P.checkRulesModel R budget = .ok ()) : ∀ r ∈ R, P.ruleOK r = true := by
  unfold checkRulesModel at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hn
  intro r hr
  have := List.find?_eq_none.1 hn r hr
  simpa using this

/-- A presentation accepted by `checkRulesModel` satisfies every domain rule. -/
theorem checkRulesModel_sound (hw : P.WellFormed) {R : List Rule} {budget : Nat}
    (h : P.checkRulesModel R budget = .ok ()) : (P.interp hw).SatisfiesRules R :=
  fun r hr => ruleOK_sound hw (checkRulesModel_ok h r hr)

end Presentation

open Presentation

-- @tg: implements:: [[openspec:domain-rules#Countermodels under domain rules]]
/-- Check a countermodel to `g ∪ R ⊨ q` under a regime: the model checker, then the domain rules
over the sorts. -/
def checkCountermodelUnder (r : CRegime) (R : List Rule) (g q : Graph) (P : Presentation)
    (budget : Nat := 1000000) (ruleBudget : Nat := 1000000) : Except String Unit :=
  match checkCountermodel r g q P budget with
  | .error e => .error e
  | .ok () => P.checkRulesModel R ruleBudget

/-- The theorem an accepted countermodel under domain rules stands for. -/
def CRegime.theoremNameUnder : CRegime → String
  | .simple => "checkCountermodelUnder_sound_simple"
  | .rdf => "checkCountermodelUnder_sound_rdf"
  | .rdfs => "checkCountermodelUnder_sound_rdfs"

theorem checkCountermodelUnder_parts {r : CRegime} {R : List Rule} {g q : Graph} {P : Presentation}
    {budget rb : Nat} (h : checkCountermodelUnder r R g q P budget rb = .ok ()) :
    checkCountermodel r g q P budget = .ok () ∧ P.checkRulesModel R rb = .ok () := by
  unfold checkCountermodelUnder at h
  split at h
  · cases h
  · rename_i hc; exact ⟨hc, h⟩

/-- An accepted countermodel under `simple` and domain rules proves non-entailment under them. -/
theorem checkCountermodelUnder_sound_simple {R : List Rule} {g q : Graph} {P : Presentation}
    {budget rb : Nat} (h : checkCountermodelUnder .simple R g q P budget rb = .ok ()) :
    ¬ g.SimpleEntailsUnder R q := by
  obtain ⟨hc, hr⟩ := checkCountermodelUnder_parts h
  have a := accepted_of hc
  exact fun e => not_satisfies_q a.wf a.query
    (e _ (checkRulesModel_sound a.wf hr) (satisfies_g a.wf a.data))

/-- An accepted countermodel under `rdf` and domain rules proves non-entailment under them. -/
theorem checkCountermodelUnder_sound_rdf {R : List Rule} {g q : Graph} {P : Presentation}
    {budget rb : Nat} (h : checkCountermodelUnder .rdf R g q P budget rb = .ok ()) :
    ¬ g.RDFEntailsUnder R q := by
  obtain ⟨hc, hr⟩ := checkCountermodelUnder_parts h
  have a := accepted_of hc
  exact fun e => not_satisfies_q a.wf a.query
    (e (P.dinterp a.wf) (isRDF_of a.wf (a.rdf (by decide))) (checkRulesModel_sound a.wf hr)
      (satisfies_g a.wf a.data))

-- @tg: implements:: [[openspec:domain-rules#Countermodels under domain rules]]
/-- An accepted countermodel under `rdfs` and domain rules proves non-entailment under them. -/
theorem checkCountermodelUnder_sound_rdfs {R : List Rule} {g q : Graph} {P : Presentation}
    {budget rb : Nat} (h : checkCountermodelUnder .rdfs R g q P budget rb = .ok ()) :
    ¬ g.RDFSEntailsUnder R q := by
  obtain ⟨hc, hr⟩ := checkCountermodelUnder_parts h
  have a := accepted_of hc
  exact fun e => not_satisfies_q a.wf a.query
    (e (P.dinterp a.wf) (isRDFS_of a.wf (a.rdf (by decide)) (a.rdfs rfl))
      (checkRulesModel_sound a.wf hr) (satisfies_g a.wf a.data))

/-- An accepted countermodel under `rdfs` and domain rules gives an RDFS model of the data that
satisfies the rules. -/
theorem checkCountermodelUnder_consistent {R : List Rule} {g q : Graph} {P : Presentation}
    {budget rb : Nat} (h : checkCountermodelUnder .rdfs R g q P budget rb = .ok ()) :
    ∃ I : DInterp, I.IsRDFS ∧ I.SatisfiesRules R ∧ I.Satisfies g := by
  obtain ⟨hc, hr⟩ := checkCountermodelUnder_parts h
  have a := accepted_of hc
  exact ⟨P.dinterp a.wf, isRDFS_of a.wf (a.rdf (by decide)) (a.rdfs rfl),
    checkRulesModel_sound a.wf hr, satisfies_g a.wf a.data⟩

/-- With no domain rules, the check under them is the model checker. -/
theorem checkCountermodelUnder_nil (r : CRegime) (g q : Graph) (P : Presentation) (budget rb : Nat) :
    checkCountermodelUnder r [] g q P budget rb = checkCountermodel r g q P budget := by
  unfold checkCountermodelUnder
  split
  · rename_i e he; rw [he]
  · rename_i he; rw [he]; rfl

end LeanRDF.Model
