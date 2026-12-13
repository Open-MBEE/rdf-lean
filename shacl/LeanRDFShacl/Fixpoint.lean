module
public import LeanRDFShacl.Schema
public import LeanRDFShacl.Validate

@[expose] public section

/-!
# The semantics of recursive shapes

A schema's shapes may refer to each other in cycles, so conformance cannot be defined by
recursion on the shapes. It is the well-founded fixpoint, in approximation fixpoint theory, of
the schema's *violation* operator `violOp`: a pair `(x, i)` violates shape `i` when the shape is
active and one of its components fails at `x`, reading conformance to a referenced shape from
`V` at a positive occurrence and from `W` at a negative one. `violOp` is monotone in `V`
(`violOp_mono`) and antitone in `W` (`violOp_anti`).

`stable W` is the least fixpoint of `violOp · W`; it is antitone in `W`. The certain violations
are the least fixpoint of `stable ∘ stable`, and the possible ones are `stable certain`. A pair
`conforms` when it is not even a possible violation, `violates` when it is a certain one, and is
`undetermined` in between (`Typing`). Violations are least fixpoints, so a violation always has
a finite reason and positive cycles conform.
-/

namespace LeanRDF.Shacl

open Classical

/-- An assignment of shape indices to nodes. -/
abbrev Assign := Term → Nat → Prop

/-! ## Least fixpoints (Knaster–Tarski) -/

/-- A monotone operator on assignments. -/
def Monotone' (f : Assign → Assign) : Prop :=
  ∀ V V' : Assign, (∀ x i, V x i → V' x i) → ∀ x i, f V x i → f V' x i

/-- The least fixpoint of an operator: what every pre-fixpoint contains. -/
def lfp (f : Assign → Assign) : Assign :=
  fun x i => ∀ V : Assign, (∀ y j, f V y j → V y j) → V x i

theorem lfp_le {f : Assign → Assign} {V : Assign} (h : ∀ y j, f V y j → V y j) {x : Term} {i : Nat}
    (hx : lfp f x i) : V x i := hx V h

theorem lfp_unfold {f : Assign → Assign} (hm : Monotone' f) {x : Term} {i : Nat}
    (h : f (lfp f) x i) : lfp f x i :=
  fun V hV => hV x i (hm (lfp f) V (fun _ _ hy => hy V hV) x i h)

theorem lfp_fold {f : Assign → Assign} (hm : Monotone' f) {x : Term} {i : Nat}
    (h : lfp f x i) : f (lfp f) x i :=
  lfp_le (V := f (lfp f)) (fun y j hy => hm _ _ (fun _ _ => lfp_unfold hm) y j hy) h

theorem lfp_iff {f : Assign → Assign} (hm : Monotone' f) {x : Term} {i : Nat} :
    lfp f x i ↔ f (lfp f) x i := ⟨lfp_fold hm, lfp_unfold hm⟩

/-! ## Components with references read from assignments -/

section

variable (G : Graph)

/-- A node conforms to exactly one of the shapes (`sh:xone`): each operand is read from `P` in
its own disjunct and from `N` in the others. -/
def OneR (P N : Term → Nat → Prop) : List Nat → Term → Prop
  | [], _ => False
  | j :: js, v => (P v j ∧ ∀ k ∈ js, ¬ N v k) ∨ (¬ N v j ∧ OneR P N js v)

-- @tg: implements:: [[openspec:shacl-core#Recursive shape semantics]]
/-- `CompHolds` with each occurrence of a shape reference read from an assignment:
conformance to the referenced shape is `P` at a positive occurrence and `N` at a negative one. -/
def CompHoldsR (P N : Term → Nat → Prop) (path : Option Path) : RComponent → Term → Prop
  | .test t, x => ∀ v, VN G path x v → t.ok v = true
  | .class_ c, x => ∀ v, VN G path x v → InstanceOf G v c
  | .minCount n, x => ∃ l : List Term, l.Nodup ∧ (∀ y ∈ l, VN G path x y) ∧ n ≤ l.length
  | .maxCount n, x => ∀ l : List Term, l.Nodup → (∀ y ∈ l, VN G path x y) → l.length ≤ n
  | .uniqueLang, x => ∀ y z, VN G path x y → VN G path x z → y ≠ z →
      langOf y = none ∨ langOf y ≠ langOf z
  | .equals p, x => ∀ v, VN G path x v ↔ ⟨x, .iri p, v⟩ ∈ G
  | .disjoint p, x => ∀ v, VN G path x v → ⟨x, .iri p, v⟩ ∉ G
  | .lessThan p, x => ∀ v w, VN G path x v → ⟨x, .iri p, w⟩ ∈ G → lessB false v w = true
  | .lessThanOrEquals p, x => ∀ v w, VN G path x v → ⟨x, .iri p, w⟩ ∈ G → lessB true v w = true
  | .not j, x => ∀ v, VN G path x v → ¬ N v j
  | .and js, x => ∀ v, VN G path x v → ∀ j ∈ js, P v j
  | .or js, x => ∀ v, VN G path x v → ∃ j ∈ js, P v j
  | .xone js, x => ∀ v, VN G path x v → OneR P N js v
  | .node j, x => ∀ v, VN G path x v → P v j
  | .property j, x => ∀ v, VN G path x v → P v j
  | .qualifiedMin j n sibs, x => ∃ l : List Term, l.Nodup ∧
      (∀ y ∈ l, VN G path x y ∧ P y j ∧ ∀ k ∈ sibs, ¬ N y k) ∧ n ≤ l.length
  | .qualifiedMax j n sibs, x => ∀ l : List Term, l.Nodup →
      (∀ y ∈ l, VN G path x y ∧ N y j ∧ ∀ k ∈ sibs, ¬ P y k) → l.length ≤ n
  | .closed allowed, x => ∀ v, VN G path x v → ∀ p o, ⟨v, p, o⟩ ∈ G → ∃ q ∈ allowed, p = .iri q
  | .hasValue t, x => VN G path x t

variable {G}

theorem OneR.mono_on {P N P' N' : Term → Nat → Prop} {v : Term} :
    ∀ {js : List Nat}, (∀ j ∈ js, P v j → P' v j) → (∀ j ∈ js, N' v j → N v j) →
      OneR P N js v → OneR P' N' js v
  | [], _, _, h => h
  | j :: js, hP, hN, h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨hP j List.mem_cons_self h1, fun k hk hn =>
        h2 k hk (hN k (List.mem_cons_of_mem _ hk) hn)⟩
    · exact .inr ⟨fun hn => h1 (hN j List.mem_cons_self hn),
        OneR.mono_on (fun k hk => hP k (List.mem_cons_of_mem _ hk))
          (fun k hk => hN k (List.mem_cons_of_mem _ hk)) h2⟩

private theorem pos_of {c : RComponent} {j : Nat} (h : (j, Polarity.pos) ∈ c.refs) : j ∈ c.posRefs :=
  RComp.mem_posRefs.2 (.inl h)
private theorem pos_of' {c : RComponent} {j : Nat} (h : (j, Polarity.mixed) ∈ c.refs) : j ∈ c.posRefs :=
  RComp.mem_posRefs.2 (.inr h)
private theorem neg_of {c : RComponent} {j : Nat} (h : (j, Polarity.neg) ∈ c.refs) : j ∈ c.negRefs :=
  RComp.mem_negRefs.2 (.inl h)
private theorem neg_of' {c : RComponent} {j : Nat} (h : (j, Polarity.mixed) ∈ c.refs) : j ∈ c.negRefs :=
  RComp.mem_negRefs.2 (.inr h)

/-- A component that holds still holds when conformance grows at its positive references and
shrinks at its negative ones, at the value nodes. -/
theorem CompHoldsR.mono_on {P N P' N' : Term → Nat → Prop} {path : Option Path} {c : RComponent}
    {x : Term}
    (hP : ∀ v, VN G path x v → ∀ j ∈ c.posRefs, P v j → P' v j)
    (hN : ∀ v, VN G path x v → ∀ j ∈ c.negRefs, N' v j → N v j)
    (h : CompHoldsR G P N path c x) : CompHoldsR G P' N' path c x := by
  cases c with
  | not j =>
    exact fun v hv hn => h v hv (hN v hv j (neg_of (by simp [RComp.refs])) hn)
  | and js =>
    exact fun v hv j hj => hP v hv j (pos_of (by simp [RComp.refs, hj])) (h v hv j hj)
  | or js =>
    intro v hv
    obtain ⟨j, hj, hp⟩ := h v hv
    exact ⟨j, hj, hP v hv j (pos_of (by simp [RComp.refs, hj])) hp⟩
  | xone js =>
    exact fun v hv => OneR.mono_on (fun j hj => hP v hv j (pos_of' (by simp [RComp.refs, hj])))
      (fun j hj => hN v hv j (neg_of' (by simp [RComp.refs, hj]))) (h v hv)
  | node j => exact fun v hv => hP v hv j (pos_of (by simp [RComp.refs])) (h v hv)
  | property j => exact fun v hv => hP v hv j (pos_of (by simp [RComp.refs])) (h v hv)
  | qualifiedMin j n sibs =>
    obtain ⟨l, hl, hy, hn⟩ := h
    refine ⟨l, hl, fun y hyl => ?_, hn⟩
    obtain ⟨h1, h2, h3⟩ := hy y hyl
    exact ⟨h1, hP y h1 j (pos_of (by simp [RComp.refs])) h2, fun k hk hk' =>
      h3 k hk (hN y h1 k (neg_of (by simp [RComp.refs, hk])) hk')⟩
  | qualifiedMax j n sibs =>
    intro l hl hy
    refine h l hl fun y hyl => ?_
    obtain ⟨h1, h2, h3⟩ := hy y hyl
    exact ⟨h1, hN y h1 j (neg_of (by simp [RComp.refs])) h2, fun k hk hk' =>
      h3 k hk (hP y h1 k (pos_of (by simp [RComp.refs, hk])) hk')⟩
  | test => exact h
  | class_ => exact h
  | minCount => exact h
  | maxCount => exact h
  | uniqueLang => exact h
  | equals => exact h
  | disjoint => exact h
  | lessThan => exact h
  | lessThanOrEquals => exact h
  | closed => exact h
  | hasValue => exact h

end

/-! ## The violation operator -/

section

variable (G : Graph) (σ : Schema)

-- @tg: implements:: [[openspec:shacl-core#Recursive shape semantics]]
/-- The violation operator: `x` violates shape `i` when the shape is active and a component
fails, conformance being read as "not in `V`" at positive occurrences and "not in `W`" at
negative ones. -/
def violOp (V W : Assign) : Assign := fun x i =>
  (σ.get i).deactivated = false ∧
    ∃ c ∈ (σ.get i).comps, ¬ CompHoldsR G (fun v j => ¬ V v j) (fun v j => ¬ W v j) (σ.get i).path c x

variable {G σ}

/-- `violOp` grows with `V` at positive references and shrinks with `W` at negative ones, at
the value nodes of the components of the shape. -/
theorem violOp_le_on {V W V' W' : Assign} {x : Term} {i : Nat}
    (hV : ∀ c ∈ (σ.get i).comps, ∀ v, VN G (σ.get i).path x v → ∀ j ∈ c.posRefs, V v j → V' v j)
    (hW : ∀ c ∈ (σ.get i).comps, ∀ v, VN G (σ.get i).path x v → ∀ j ∈ c.negRefs, W' v j → W v j)
    (h : violOp G σ V W x i) : violOp G σ V' W' x i := by
  obtain ⟨hd, c, hc, hn⟩ := h
  refine ⟨hd, c, hc, fun h' => hn ?_⟩
  exact CompHoldsR.mono_on (fun v hv j hj hp hV' => hp (hV c hc v hv j hj hV'))
    (fun v hv j hj hn' hW' => hn' (hW c hc v hv j hj hW')) h'

-- @tg: implements:: [[openspec:shacl-core#Recursive shape semantics]]
/-- The violation operator is monotone in the positive references. -/
theorem violOp_mono {V V' W : Assign} (h : ∀ x i, V x i → V' x i) :
    ∀ x i, violOp G σ V W x i → violOp G σ V' W x i :=
  fun _ _ => violOp_le_on (fun _ _ v _ j _ => h v j) (fun _ _ _ _ _ _ hw => hw)

-- @tg: implements:: [[openspec:shacl-core#Recursive shape semantics]]
/-- The violation operator is antitone in the negative references. -/
theorem violOp_anti {V W W' : Assign} (h : ∀ x i, W x i → W' x i) :
    ∀ x i, violOp G σ V W' x i → violOp G σ V W x i :=
  fun _ _ => violOp_le_on (fun _ _ _ _ _ _ hv => hv) (fun _ _ v _ j _ => h v j)

theorem violOp_congr {V W V' W' : Assign} (hV : ∀ x i, V x i ↔ V' x i) (hW : ∀ x i, W x i ↔ W' x i)
    {x : Term} {i : Nat} : violOp G σ V W x i ↔ violOp G σ V' W' x i :=
  ⟨violOp_le_on (fun _ _ v _ j _ => (hV v j).1) (fun _ _ v _ j _ => (hW v j).2),
   violOp_le_on (fun _ _ v _ j _ => (hV v j).2) (fun _ _ v _ j _ => (hW v j).1)⟩

theorem violOp_monotone (W : Assign) : Monotone' (fun V => violOp G σ V W) :=
  fun _ _ h => violOp_mono h

variable (G σ)

/-- The least violations given the negative reading `W`. Antitone in `W`. -/
def stable (W : Assign) : Assign := lfp (fun V => violOp G σ V W)

variable {G σ}

theorem stable_iff {W : Assign} {x : Term} {i : Nat} :
    stable G σ W x i ↔ violOp G σ (stable G σ W) W x i := lfp_iff (violOp_monotone W)

theorem stable_anti {W W' : Assign} (h : ∀ x i, W x i → W' x i) :
    ∀ x i, stable G σ W' x i → stable G σ W x i :=
  fun _ _ => lfp_le fun y j hy => stable_iff.2 (violOp_anti h y j hy)

theorem stable_congr {W W' : Assign} (h : ∀ x i, W x i ↔ W' x i) {x : Term} {i : Nat} :
    stable G σ W x i ↔ stable G σ W' x i :=
  ⟨stable_anti (fun y j => (h y j).2) x i, stable_anti (fun y j => (h y j).1) x i⟩

theorem stable2_monotone : Monotone' (fun W => stable G σ (stable G σ W)) :=
  fun _ _ h => stable_anti (stable_anti h)

variable (G σ)

-- @tg: implements:: [[openspec:shacl-core#Recursive shape semantics]]
/-- The certain violations: the least fixpoint of `stable ∘ stable`. -/
def certain : Assign := lfp (fun W => stable G σ (stable G σ W))

/-- The possible violations: `stable certain`, the greatest fixpoint of `stable ∘ stable`. -/
def possible : Assign := stable G σ (certain G σ)

variable {G σ}

theorem certain_iff_stable {x : Term} {i : Nat} :
    certain G σ x i ↔ stable G σ (possible G σ) x i := lfp_iff stable2_monotone

/-- Certain violations are those of the operator with negative references read from the
possible ones. -/
theorem certain_iff {x : Term} {i : Nat} :
    certain G σ x i ↔ violOp G σ (certain G σ) (possible G σ) x i := by
  rw [certain_iff_stable, stable_iff]
  exact violOp_congr (fun y j => certain_iff_stable.symm) (fun _ _ => Iff.rfl)

/-- Possible violations are those of the operator with negative references read from the
certain ones. -/
theorem possible_iff {x : Term} {i : Nat} :
    possible G σ x i ↔ violOp G σ (possible G σ) (certain G σ) x i := stable_iff

/-- A certain violation is a possible one. -/
theorem certain_le_possible {x : Term} {i : Nat} (h : certain G σ x i) : possible G σ x i := by
  refine lfp_le (V := possible G σ) (fun y j hy => ?_) h
  -- `possible` is a fixpoint of `stable ∘ stable`
  have h1 : ∀ y j, stable G σ (possible G σ) y j ↔ certain G σ y j := fun _ _ => certain_iff_stable.symm
  exact (stable_congr h1).1 hy

end

/-! ## Typing -/

/-- The three outcomes of validating a node against a shape. -/
inductive Truth3 where
  | conforms
  | violates
  | undetermined
  deriving DecidableEq, Repr, Inhabited

-- @tg: implements:: [[openspec:shacl-core#Recursive shape semantics]]
/-- The typing of a schema over a data graph: `violates` for a certain violation,
`undetermined` for a possible one that is not certain, and `conforms` otherwise. -/
noncomputable def Typing (G : Graph) (σ : Schema) (x : Term) (i : Nat) : Truth3 :=
  if certain G σ x i then .violates else if possible G σ x i then .undetermined else .conforms

section

variable {G : Graph} {σ : Schema} {x : Term} {i : Nat}

theorem typing_violates : Typing G σ x i = .violates ↔ certain G σ x i := by
  unfold Typing; by_cases h1 : certain G σ x i <;> by_cases h2 : possible G σ x i <;> simp [h1, h2]

theorem typing_conforms : Typing G σ x i = .conforms ↔ ¬ certain G σ x i ∧ ¬ possible G σ x i := by
  unfold Typing; by_cases h1 : certain G σ x i <;> by_cases h2 : possible G σ x i <;> simp [h1, h2]

theorem typing_undetermined :
    Typing G σ x i = .undetermined ↔ ¬ certain G σ x i ∧ possible G σ x i := by
  unfold Typing; by_cases h1 : certain G σ x i <;> by_cases h2 : possible G σ x i <;> simp [h1, h2]

end

/-- `x` is a focus node of the schema shape. -/
def IsFocusR (G : Graph) (r : RShape) (x : Term) : Prop := ∃ tg ∈ r.targets, TargetHolds G tg x

-- @tg: implements:: [[openspec:shacl-core#Recursive shape semantics]]
/-- The data graph conforms to the schema: every focus node of every shape conforms. -/
def SchemaConforms (G : Graph) (σ : Schema) : Prop :=
  ∀ i < σ.size, ∀ x, IsFocusR G (σ.get i) x → Typing G σ x i = .conforms

/-- A result is a real violation under the typing: its source shape `i` has its component
`c`, the focus node violates `i`, and `c` fails at the focus node when references are read
from the certain violations (positive) and the possible ones (negative). -/
def ViolationR (G : Graph) (σ : Schema) (r : Result) : Prop :=
  ∃ i < σ.size, (σ.get i).id = r.source ∧ ∃ c ∈ (σ.get i).comps, c.iri = r.component ∧
    Typing G σ r.focus i = .violates ∧
    ¬ CompHoldsR G (fun v j => ¬ certain G σ v j) (fun v j => ¬ possible G σ v j) (σ.get i).path c r.focus

end LeanRDF.Shacl
