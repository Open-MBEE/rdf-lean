import LeanRDF.Cert.Check

/-!
# Saturation in Lean

The closure of a graph under a rule list, computed by naive rounds and recorded as a trace: an
array of certificate nodes, facts first, each later node a rule instance whose premises are
earlier nodes. Every node is one `checkNode` accepts, so the trace is a certificate.

- `saturate_sound`: every triple of the closure is derivable;
- `saturate_closed`: the closure is closed under every rule whose guards check;
- `saturate_fixpoint`: the fuel is always enough, so the last round adds nothing;
- `saturate_subset_universe`: every triple is over the term universe of the graph and the rules.

The rounds are bounded by the universe: every rule of the three regimes builds its head from
body terms, subterms of body terms that a body pattern names, and rule constants
(`Rule.Saturable`). So every triple of the closure is over the subterms of the graph and of the
rule constants, a finite set, and each round before the fixpoint adds a triple.
-/

namespace LeanRDF.Decide

open Cert

/-! ## The term universe -/

/-- A term and every term inside it. -/
def Term.subterms : Term → List Term
  | .triple s p o => .triple s p o :: (subterms s ++ subterms p ++ subterms o)
  | t => [t]

theorem Term.mem_subterms_self (t : Term) : t ∈ Term.subterms t := by
  cases t <;> simp [Term.subterms]

theorem Term.subterms_trans {t u w : Term} (hu : u ∈ Term.subterms t) (hw : w ∈ Term.subterms u) :
    w ∈ Term.subterms t := by
  induction t with
  | triple s p o hs hp ho =>
    simp only [Term.subterms, List.mem_cons, List.mem_append] at hu ⊢
    rcases hu with rfl | (hu | hu) | hu
    · simpa [Term.subterms, or_assoc] using hw
    · exact .inr (.inl (.inl (hs hu)))
    · exact .inr (.inl (.inr (hp hu)))
    · exact .inr (.inr (ho hu))
  | _ => simp only [Term.subterms, List.mem_singleton] at hu; subst hu; exact hw

/-- The constants of a pattern. -/
def Pat.consts : Pat → List Term
  | .var _ => []
  | .const t => [t]
  | .triple s p o => consts s ++ consts p ++ consts o

/-- The constants of a triple pattern. -/
def TPat.consts (b : TPat) : List Term := Pat.consts b.s ++ Pat.consts b.p ++ Pat.consts b.o

/-- The constants of a rule's head. -/
def _root_.LeanRDF.Rule.headConsts (r : Rule) : List Term := TPat.consts r.head

/-- The term universe of a list of triples and a rule list: the subterms of their terms and of
the rules' head constants. It may list a term twice; only its length bounds the closure. -/
def termUniverse (rules : List Rule) (ts : List Triple) : List Term :=
  ((ts.flatMap fun t => [t.s, t.p, t.o]) ++ rules.flatMap Rule.headConsts).flatMap Term.subterms

/-- A triple over the terms of `U`. -/
def Over (U : List Term) (t : Triple) : Prop := t.s ∈ U ∧ t.p ∈ U ∧ t.o ∈ U

/-- `U` holds every subterm of its terms. -/
def SubClosed (U : List Term) : Prop := ∀ t ∈ U, ∀ u ∈ Term.subterms t, u ∈ U

theorem universe_subClosed (rules : List Rule) (ts : List Triple) :
    SubClosed (termUniverse rules ts) := by
  intro t ht u hu
  simp only [termUniverse, List.mem_flatMap] at ht ⊢
  obtain ⟨a, ha, hta⟩ := ht
  exact ⟨a, ha, Term.subterms_trans hta hu⟩

theorem over_universe {rules : List Rule} {ts : List Triple} {t : Triple} (h : t ∈ ts) :
    Over (termUniverse rules ts) t := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact List.mem_flatMap.2 ⟨_, List.mem_append_left _ (List.mem_flatMap.2 ⟨t, h, by simp⟩),
      Term.mem_subterms_self _⟩

theorem headConst_mem_universe {rules : List Rule} {ts : List Triple} {r : Rule} (hr : r ∈ rules)
    {c : Term} (hc : c ∈ r.headConsts) : c ∈ termUniverse rules ts :=
  List.mem_flatMap.2 ⟨c, List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, hc⟩),
    Term.mem_subterms_self _⟩

/-- The triples over `U`, as a list of length `U.length ^ 3`. -/
def triplesOver (U : List Term) : List Triple :=
  U.flatMap fun s => U.flatMap fun p => U.map fun o => ⟨s, p, o⟩

theorem mem_triplesOver {U : List Term} {t : Triple} (h : Over U t) : t ∈ triplesOver U := by
  obtain ⟨s, p, o⟩ := t
  simp only [triplesOver, List.mem_flatMap, List.mem_map]
  exact ⟨s, h.1, p, h.2.1, o, h.2.2, rfl⟩

private theorem sum_map_const {α : Type} (L : List α) (c : Nat) :
    (L.map fun _ => c).sum = L.length * c := by
  induction L with
  | nil => simp
  | cons _ L ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem length_triplesOver (U : List Term) : (triplesOver U).length = U.length ^ 3 := by
  simp only [triplesOver, List.length_flatMap, List.length_map, sum_map_const]
  simp [Nat.pow_succ, Nat.mul_assoc]

/-! ## Rules that stay in the universe -/

/-- The subpatterns of a pattern, itself included. -/
def Pat.subpats : Pat → List Pat
  | .triple s p o => .triple s p o :: (subpats s ++ subpats p ++ subpats o)
  | q => [q]

/-- The subpatterns of a triple pattern. -/
def TPat.subpats (b : TPat) : List Pat := Pat.subpats b.s ++ Pat.subpats b.p ++ Pat.subpats b.o

/-- A head position whose instances the universe holds: a constant, a body variable, or a
triple-term pattern that the body names. -/
def PosOK (body : List TPat) : Pat → Bool
  | .const _ => true
  | .var v => (body.flatMap TPat.vars).contains v
  | .triple s p o => (body.flatMap TPat.subpats).contains (.triple s p o)

/-- A rule the saturation handles: its head positions are bounded by the universe, its guards
test body variables, it is range-restricted, and it is not named `"fact"`. -/
def _root_.LeanRDF.Rule.Saturable (r : Rule) : Bool :=
  PosOK r.body r.head.s && PosOK r.body r.head.p && PosOK r.body r.head.o &&
    r.guards.all (fun gd => gd.vars.all fun v => (r.body.flatMap TPat.vars).contains v) &&
    decide r.RangeRestricted && r.name != "fact"

/-- A rule list the saturation handles: every rule saturable, names unique. -/
def RulesOK (rules : List Rule) : Bool := rules.all Rule.Saturable && decide (Rule.UniqueNames rules)

theorem Pat.mem_subterms_of_subpat {τ : Subst} : ∀ {p q : Pat}, q ∈ Pat.subpats p →
    q.apply τ ∈ Term.subterms (p.apply τ)
  | .triple s p o, q, h => by
    simp only [Pat.subpats, List.mem_cons, List.mem_append] at h
    rcases h with rfl | (h | h) | h
    · exact Term.mem_subterms_self _
    · simp only [Pat.apply, Term.subterms, List.mem_cons, List.mem_append]
      exact .inr (.inl (.inl (Pat.mem_subterms_of_subpat h)))
    · simp only [Pat.apply, Term.subterms, List.mem_cons, List.mem_append]
      exact .inr (.inl (.inr (Pat.mem_subterms_of_subpat h)))
    · simp only [Pat.apply, Term.subterms, List.mem_cons, List.mem_append]
      exact .inr (.inr (Pat.mem_subterms_of_subpat h))
  | .var _, q, h | .const _, q, h => by
    simp only [Pat.subpats, List.mem_singleton] at h; subst h; exact Term.mem_subterms_self _

theorem Pat.mem_subterms_of_var {τ : Subst} : ∀ {p : Pat} {v : String}, v ∈ p.vars →
    τ v ∈ Term.subterms (p.apply τ)
  | .var n, v, h => by
    simp only [Pat.vars, List.mem_singleton] at h; subst h; exact Term.mem_subterms_self _
  | .const _, v, h => by simp [Pat.vars] at h
  | .triple s p o, v, h => by
    simp only [Pat.vars, List.mem_append] at h
    simp only [Pat.apply, Term.subterms, List.mem_cons, List.mem_append]
    rcases h with (h | h) | h
    · exact .inr (.inl (.inl (Pat.mem_subterms_of_var h)))
    · exact .inr (.inl (.inr (Pat.mem_subterms_of_var h)))
    · exact .inr (.inr (Pat.mem_subterms_of_var h))

theorem PosOK.mem {U : List Term} (hU : SubClosed U) {τ : Subst} {body : List TPat}
    (hb : ∀ b ∈ body, Over U (b.apply τ)) : ∀ {q : Pat}, PosOK body q = true →
    (∀ c ∈ Pat.consts q, c ∈ U) → q.apply τ ∈ U
  | .const c, _, hc => hc c (by simp [Pat.consts])
  | .var v, h, _ => by
    simp only [PosOK, List.contains_iff_mem, List.mem_flatMap] at h
    obtain ⟨b, hbm, hv⟩ := h
    obtain ⟨h1, h2, h3⟩ := hb b hbm
    simp only [TPat.vars, List.mem_append] at hv
    rcases hv with (hv | hv) | hv
    · exact hU _ h1 _ (Pat.mem_subterms_of_var hv)
    · exact hU _ h2 _ (Pat.mem_subterms_of_var hv)
    · exact hU _ h3 _ (Pat.mem_subterms_of_var hv)
  | .triple s p o, h, _ => by
    simp only [PosOK, List.contains_iff_mem, List.mem_flatMap] at h
    obtain ⟨b, hbm, hq⟩ := h
    obtain ⟨h1, h2, h3⟩ := hb b hbm
    simp only [TPat.subpats, List.mem_append] at hq
    rcases hq with (hq | hq) | hq
    · exact hU _ h1 _ (Pat.mem_subterms_of_subpat hq)
    · exact hU _ h2 _ (Pat.mem_subterms_of_subpat hq)
    · exact hU _ h3 _ (Pat.mem_subterms_of_subpat hq)

/-- The head of an instance of a saturable rule over the universe is over the universe. -/
theorem head_over {U : List Term} (hU : SubClosed U) {r : Rule} (hr : r.Saturable = true)
    (hc : ∀ c ∈ r.headConsts, c ∈ U) {τ : Subst} (hb : ∀ b ∈ r.body, Over U (b.apply τ)) :
    Over U (r.head.apply τ) := by
  simp only [Rule.Saturable, Bool.and_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨hs, hp⟩, ho⟩, -⟩, -⟩, -⟩ := hr
  refine ⟨PosOK.mem hU hb hs fun c h => hc c ?_, PosOK.mem hU hb hp fun c h => hc c ?_,
    PosOK.mem hU hb ho fun c h => hc c ?_⟩ <;>
    simp [Rule.headConsts, TPat.consts, h]

/-! ## The trace -/

/-- A saturation trace: certificate nodes, numbered from 0, and the set of their conclusions. -/
structure Trace where
  nodes : Array Node
  seen : Std.HashSet Triple

/-- The conclusions of a trace, by node id. -/
def Trace.concl (T : Trace) : Array Triple := T.nodes.map (·.conclusion)

/-- Record a triple with its rule and premises, unless it is already a conclusion. -/
def Trace.add (T : Trace) (t : Triple) (rule : String) (prem : List Nat) : Trace :=
  if T.seen.contains t then T
  else { nodes := T.nodes.push ⟨T.nodes.size, t, rule, prem⟩, seen := T.seen.insert t }

/-- The empty trace. -/
def Trace.empty : Trace := ⟨#[], {}⟩

/-- `T'` extends `T`: its nodes start with those of `T`. -/
def Trace.Le (T T' : Trace) : Prop := T.nodes.toList <+: T'.nodes.toList

theorem Trace.Le.refl (T : Trace) : T.Le T := List.prefix_refl _

theorem Trace.Le.trans {T₁ T₂ T₃ : Trace} (h₁ : T₁.Le T₂) (h₂ : T₂.Le T₃) : T₁.Le T₃ :=
  List.IsPrefix.trans h₁ h₂

theorem Trace.le_add (T : Trace) (t : Triple) (rule : String) (prem : List Nat) :
    T.Le (T.add t rule prem) := by
  unfold Trace.add Trace.Le
  split
  · exact List.prefix_refl _
  · simp only [Array.toList_push]; exact List.prefix_append _ _

theorem Trace.concl_toList (T : Trace) : T.concl.toList = T.nodes.toList.map (·.conclusion) := by
  simp [Trace.concl]

theorem Trace.Le.concl {T T' : Trace} (h : T.Le T') : T.concl.toList <+: T'.concl.toList := by
  rw [Trace.concl_toList, Trace.concl_toList]; exact h.map _

theorem Trace.Le.mem {T T' : Trace} (h : T.Le T') {t : Triple} (ht : t ∈ T.concl) : t ∈ T'.concl := by
  rw [← Array.mem_toList_iff] at ht ⊢; exact h.concl.subset ht

theorem Trace.Le.getElem? {T T' : Trace} (h : T.Le T') {i : Nat} {t : Triple}
    (hi : T.concl[i]? = some t) : T'.concl[i]? = some t := by
  rw [← Array.getElem?_toList] at hi ⊢
  obtain ⟨l, hl⟩ := h.concl
  have hlt : i < T.concl.toList.length := (List.getElem?_eq_some_iff.1 hi).1
  rw [← hl, List.getElem?_append_left hlt, hi]

theorem Trace.mem_add {T : Trace} {t : Triple} {rule : String} {prem : List Nat}
    (hs : ∀ u, T.seen.contains u = true ↔ u ∈ T.concl) : t ∈ (T.add t rule prem).concl := by
  unfold Trace.add
  split
  · rename_i h; exact (hs t).1 h
  · simp [Trace.concl]

/-- The invariant of a trace for a rule list, a graph and a universe: the seen set is the set of
conclusions, the checker accepts the nodes with exactly these conclusions, no conclusion is
repeated, and every conclusion is over the universe. -/
structure Inv (rules : List Rule) (g : Graph) (U : List Term) (T : Trace) : Prop where
  seen : ∀ u, T.seen.contains u = true ↔ u ∈ T.concl
  accepted : checkNodes rules g T.nodes.toList #[] = .ok T.concl
  nodup : T.concl.toList.Nodup
  over : ∀ u ∈ T.concl, Over U u

theorem Inv.empty (rules : List Rule) (g : Graph) (U : List Term) : Inv rules g U Trace.empty where
  seen u := by simp [Trace.empty, Trace.concl]
  accepted := by simp [Trace.empty, Trace.concl, checkNodes]
  nodup := by simp [Trace.empty, Trace.concl]
  over u h := by simp [Trace.empty, Trace.concl] at h

theorem checkNodes_append {rules : List Rule} {g : Graph} :
    ∀ (ns : List Node) (n : Node) (d : Array Triple),
    checkNodes rules g (ns ++ [n]) d =
      match checkNodes rules g ns d with
      | .error e => .error e
      | .ok done =>
        match checkNode rules g done n with
        | .error e => .error e
        | .ok t => .ok (done.push t)
  | [], n, d => by
    simp only [List.nil_append, checkNodes]
    cases checkNode rules g d n <;> rfl
  | m :: ns, n, d => by
    simp only [List.cons_append, checkNodes]
    cases checkNode rules g d m with
    | error e => rfl
    | ok t => exact checkNodes_append ns n (d.push t)

/-- Adding a triple keeps the invariant when the checker accepts the new node and the triple is
over the universe. -/
theorem Inv.add {rules : List Rule} {g : Graph} {U : List Term} {T : Trace} (hT : Inv rules g U T)
    {t : Triple} {rule : String} {prem : List Nat}
    (hok : checkNode rules g T.concl ⟨T.nodes.size, t, rule, prem⟩ = .ok t) (hU : Over U t) :
    Inv rules g U (T.add t rule prem) := by
  unfold Trace.add
  split
  · exact hT
  rename_i hn
  have hnm : t ∉ T.concl := fun h => hn ((hT.seen t).2 h)
  refine ⟨fun u => ?_, ?_, ?_, fun u hu => ?_⟩
  · simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq, hT.seen, Trace.concl,
      Array.map_push, Array.mem_push]
    exact ⟨fun h => h.elim (fun e => .inr e.symm) .inl, fun h => h.elim .inr (fun e => .inl e.symm)⟩
  · simp only [Array.toList_push, checkNodes_append, hT.accepted]
    have hok' : checkNode rules g T.concl ⟨T.concl.size, t, rule, prem⟩ = .ok t := by
      simpa [Trace.concl] using hok
    rw [show T.nodes.size = T.concl.size by simp [Trace.concl], hok']
    simp [Trace.concl]
  · simp only [Trace.concl, Array.map_push, Array.toList_push, List.nodup_append, List.nodup_cons,
      List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, List.mem_singleton, true_and]
    refine ⟨by simpa [Trace.concl] using hT.nodup, fun a ha b hb => ?_⟩
    subst hb; rintro rfl
    exact hnm (by simpa [Trace.concl] using ha)
  · simp only [Trace.concl, Array.map_push, Array.mem_push] at hu
    rcases hu with hu | rfl
    · exact hT.over u (by simpa [Trace.concl] using hu)
    · exact hU

/-! ## Accepted nodes -/

theorem find?_name {rules : List Rule} (hn : Rule.UniqueNames rules) {r : Rule} (hr : r ∈ rules) :
    rules.find? (·.name == r.name) = some r := by
  induction rules with
  | nil => exact absurd hr List.not_mem_nil
  | cons r' rs ih =>
    simp only [Rule.UniqueNames, List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 hr with rfl | hr
    · simp
    · have hne : r'.name ≠ r.name := fun e => hn.1 (e ▸ List.mem_map_of_mem hr)
      have hb : (r'.name == r.name) = false := by simpa using hne
      simp only [List.find?_cons, hb]
      exact ih hn.2 hr

theorem premiseTriples_mono {C D : Array Triple}
    (hCD : ∀ (i : Nat) (t : Triple), C[i]? = some t → D[i]? = some t) :
    ∀ {is : List Nat} {ts : List Triple}, premiseTriples C is = .ok ts → premiseTriples D is = .ok ts
  | [], ts, h => h
  | i :: is, ts, h => by
    simp only [premiseTriples] at h ⊢
    split at h
    · cases h
    rename_i t ht
    split at h
    · cases h
    rename_i ts' hts
    cases h
    rw [hCD i t ht, premiseTriples_mono hCD hts]

theorem saturable_of {rules : List Rule} (hok : RulesOK rules = true) {r : Rule} (hr : r ∈ rules) :
    r.Saturable = true := by
  simp only [RulesOK, Bool.and_eq_true, List.all_eq_true] at hok
  exact hok.1 r hr

theorem uniqueNames_of {rules : List Rule} (hok : RulesOK rules = true) : Rule.UniqueNames rules := by
  simp only [RulesOK, Bool.and_eq_true, decide_eq_true_eq] at hok
  exact hok.2

/-- The checker accepts the node of a rule instance found by matching. -/
theorem checkNode_inst {rules : List Rule} {g : Graph} (hok : RulesOK rules = true) {r : Rule}
    (hr : r ∈ rules) {D : Array Triple} {is : List Nat} {ts : List Triple} {σ : PSubst}
    (hp : premiseTriples D is = .ok ts) (hm : matchBody [] r.body ts = some σ)
    (hg : r.guards.all (·.check σ.toSubst) = true) :
    checkNode rules g D ⟨D.size, r.head.apply σ.toSubst, r.name, is⟩ = .ok (r.head.apply σ.toSubst) := by
  have hs := saturable_of hok hr
  simp only [Rule.Saturable, Bool.and_eq_true, bne_iff_ne] at hs
  have hfact : r.name ≠ "fact" := hs.2
  unfold checkNode
  simp only [ne_eq, not_true_eq_false, ite_false, hfact, find?_name (uniqueNames_of hok) hr, hp, hm,
    hg, and_true, ite_true]

/-- The checker accepts a fact node. -/
theorem checkNode_fact {rules : List Rule} {g : Graph} {D : Array Triple} {t : Triple} (ht : t ∈ g) :
    checkNode rules g D ⟨D.size, t, "fact", []⟩ = .ok t := by
  unfold checkNode
  simp [ht]

/-! ## Joining a rule body -/

/-- Every way to match a rule body against the triples of `C`, with the premise ids. -/
def joinBody (C : Array Triple) : PSubst → List TPat → List (PSubst × List Nat)
  | σ, [] => [(σ, [])]
  | σ, b :: bs => (List.range C.size).flatMap fun i =>
    match C[i]? with
    | none => []
    | some t =>
      match matchTPat σ b t with
      | none => []
      | some σ₁ => (joinBody C σ₁ bs).map fun x => (x.1, i :: x.2)

theorem joinBody_sound {C : Array Triple} : ∀ {bs : List TPat} {σ : PSubst} {x : PSubst × List Nat},
    x ∈ joinBody C σ bs → ∃ ts, premiseTriples C x.2 = .ok ts ∧ matchBody σ bs ts = some x.1
  | [], σ, x, h => by
    simp only [joinBody, List.mem_singleton] at h; subst h
    exact ⟨[], rfl, rfl⟩
  | b :: bs, σ, x, h => by
    simp only [joinBody, List.mem_flatMap] at h
    obtain ⟨i, -, hx⟩ := h
    split at hx
    · simp at hx
    rename_i t ht
    split at hx
    · simp at hx
    rename_i σ₁ hσ₁
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨ts, hts, hm⟩ := joinBody_sound hy
    refine ⟨t :: ts, ?_, ?_⟩
    · simp [premiseTriples, ht, hts]
    · simp [matchBody, hσ₁, hm]

theorem joinBody_complete {C : Array Triple} {τ : Subst} : ∀ {bs : List TPat} {σ : PSubst},
    (∀ b ∈ bs, b.apply τ ∈ C) → Agrees σ τ →
    ∃ x ∈ joinBody C σ bs, ∀ n ∈ bs.flatMap TPat.vars, x.1.find? n = some (τ n)
  | [], σ, _, _ => ⟨(σ, []), by simp [joinBody], by simp⟩
  | b :: bs, σ, hb, ha => by
    obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.1 (hb b (List.mem_cons_self ..))
    obtain ⟨σ₁, h₁, -, a₁, v₁⟩ := matchTPat_complete b ha
    obtain ⟨y, hy, vy⟩ := joinBody_complete (bs := bs) (fun b' h => hb b' (List.mem_cons_of_mem _ h)) a₁
    have hlt : i < C.size := (Array.getElem?_eq_some_iff.1 hi).1
    refine ⟨(y.1, i :: y.2), ?_, ?_⟩
    · simp only [joinBody, List.mem_flatMap, List.mem_range]
      exact ⟨i, hlt, by rw [hi]; simp only [h₁]; exact List.mem_map.2 ⟨y, hy, rfl⟩⟩
    · obtain ⟨ts, -, hm⟩ := joinBody_sound hy
      have e := (matchBody_spec hm).1
      intro n hn
      simp only [List.flatMap_cons, List.mem_append] at hn
      rcases hn with hn | hn
      · exact e _ _ (v₁ n hn)
      · exact vy n hn

/-! ## Rounds -/

/-- Record the head of a rule instance when its guards check. -/
def applyInst (r : Rule) (T : Trace) (x : PSubst × List Nat) : Trace :=
  if r.guards.all (·.check x.1.toSubst) then T.add (r.head.apply x.1.toSubst) r.name x.2 else T

/-- Every instance of one rule over `C`. -/
def roundRule (C : Array Triple) (T : Trace) (r : Rule) : Trace :=
  (joinBody C [] r.body).foldl (applyInst r) T

/-- One naive round: every instance of every rule over the conclusions at the round's start. -/
def round (rules : List Rule) (T : Trace) : Trace := rules.foldl (roundRule T.concl) T

/-- The facts of a graph. -/
def initial (g : Graph) : Trace := g.toList.foldl (fun T t => T.add t "fact" []) Trace.empty

/-- Rounds until one adds nothing, at most `k`. -/
def loop (rules : List Rule) : Nat → Trace → Trace
  | 0, T => T
  | k + 1, T =>
    let T' := round rules T
    if T'.nodes.size ≤ T.nodes.size then T else loop rules k T'

/-- The universe of a graph under a rule list. -/
def univ (rules : List Rule) (g : Graph) : List Term := termUniverse rules g.toList

-- @tg: implements:: [[openspec:entailment-decision#Lean saturation]]
/-- The closure of `g` under `rules`, as a trace. The fuel is the number of triples over the
universe plus one, which `saturate_fixpoint` proves is enough. -/
def saturate (rules : List Rule) (g : Graph) : Trace :=
  loop rules ((univ rules g).length ^ 3 + 1) (initial g)

/-! ## Folds -/

theorem foldl_induct {α β : Type} (P : α → Prop) (f : α → β → α) :
    ∀ (l : List β) (a : α), P a → (∀ a, ∀ x ∈ l, P a → P (f a x)) → P (l.foldl f a)
  | [], _, h, _ => h
  | x :: l, a, h, hf =>
    foldl_induct P f l (f a x) (hf a x (List.mem_cons_self ..) h)
      fun a y hy => hf a y (List.mem_cons_of_mem _ hy)

/-- A fold of extending steps, one of which puts `t` in the conclusions, ends with `t` in them. -/
theorem foldl_mem {β : Type} {l : List β} (P : Trace → Prop) (f : Trace → β → Trace) (t : Triple)
    (hP : ∀ T, ∀ x ∈ l, P T → P (f T x)) (hle : ∀ (T : Trace) (x : β), T.Le (f T x)) {x₀ : β} (hx₀ : x₀ ∈ l)
    (ht : ∀ T, P T → t ∈ (f T x₀).concl) : ∀ T, P T → t ∈ (l.foldl f T).concl := by
  induction l with
  | nil => exact absurd hx₀ List.not_mem_nil
  | cons y ys ih =>
    intro T hT
    simp only [List.foldl_cons]
    have hP' : ∀ T, ∀ x ∈ ys, P T → P (f T x) := fun T x hx => hP T x (List.mem_cons_of_mem _ hx)
    rcases List.mem_cons.1 hx₀ with rfl | hx
    · have hle' : (f T x₀).Le (ys.foldl f (f T x₀)) :=
        foldl_induct (fun T' => (f T x₀).Le T') f ys _ (Trace.Le.refl _)
          fun a x _ h => h.trans (hle a x)
      exact hle'.mem (ht T hT)
    · exact ih hP' hx _ (hP T y (List.mem_cons_self ..) hT)

/-! ## Rounds keep the invariant -/

/-- The conclusions at a round's start keep their ids. -/
def Keeps (C : Array Triple) (T : Trace) : Prop :=
  ∀ (i : Nat) (t : Triple), C[i]? = some t → T.concl[i]? = some t

theorem Keeps.le {C : Array Triple} {T T' : Trace} (h : Keeps C T) (hle : T.Le T') : Keeps C T' :=
  fun i t hi => hle.getElem? (h i t hi)

theorem le_applyInst (r : Rule) (T : Trace) (x : PSubst × List Nat) : T.Le (applyInst r T x) := by
  unfold applyInst; split
  · exact Trace.le_add _ _ _ _
  · exact Trace.Le.refl _

theorem le_roundRule (C : Array Triple) (T : Trace) (r : Rule) : T.Le (roundRule C T r) :=
  foldl_induct (fun T' => T.Le T') _ _ _ (Trace.Le.refl _) fun _ x _ h => h.trans (le_applyInst r _ x)

theorem le_round (rules : List Rule) (T : Trace) : T.Le (round rules T) :=
  foldl_induct (fun T' => T.Le T') _ _ _ (Trace.Le.refl _)
    fun _ r _ h => h.trans (le_roundRule _ _ r)

/-- The hypotheses on a universe: closed under subterms, and holding every head constant. -/
structure UnivOK (rules : List Rule) (U : List Term) : Prop where
  sub : SubClosed U
  consts : ∀ r ∈ rules, ∀ c ∈ r.headConsts, c ∈ U

theorem univOK (rules : List Rule) (g : Graph) : UnivOK rules (univ rules g) :=
  ⟨universe_subClosed rules _, fun _ hr _ hc => headConst_mem_universe hr hc⟩

theorem inv_applyInst {rules : List Rule} {g : Graph} {U : List Term} (hok : RulesOK rules = true)
    (hU : UnivOK rules U) {C : Array Triple} (hC : ∀ u ∈ C, Over U u) {r : Rule} (hr : r ∈ rules)
    {x : PSubst × List Nat} (hx : x ∈ joinBody C [] r.body) {T : Trace}
    (hT : Inv rules g U T ∧ Keeps C T) : Inv rules g U (applyInst r T x) ∧ Keeps C (applyInst r T x) := by
  refine ⟨?_, hT.2.le (le_applyInst r T x)⟩
  unfold applyInst
  split
  · rename_i hg
    obtain ⟨ts, hts, hm⟩ := joinBody_sound hx
    have hbody : ∀ b ∈ r.body, Over U (b.apply x.1.toSubst) := by
      intro b hb
      obtain ⟨t, ht, hfit⟩ := (matchBody_spec hm).2 b hb
      rw [hfit.apply]
      exact hC t (premiseTriples_mem hts t ht)
    have hD := premiseTriples_mono hT.2 hts
    have hacc := checkNode_inst (g := g) hok hr hD hm hg
    rw [show T.concl.size = T.nodes.size by simp [Trace.concl]] at hacc
    exact hT.1.add hacc (head_over hU.sub (saturable_of hok hr) (hU.consts r hr) hbody)
  · exact hT.1

theorem inv_round {rules : List Rule} {g : Graph} {U : List Term} (hok : RulesOK rules = true)
    (hU : UnivOK rules U) {T : Trace} (hT : Inv rules g U T) : Inv rules g U (round rules T) := by
  have hC : ∀ u ∈ T.concl, Over U u := hT.over
  have := foldl_induct (fun T' => Inv rules g U T' ∧ Keeps T.concl T') (roundRule T.concl) rules T
    ⟨hT, by intro i t h; exact h⟩ fun T' r hr h =>
      foldl_induct (fun T'' => Inv rules g U T'' ∧ Keeps T.concl T'') (applyInst r) _ T' h
        fun _ x hx h' => inv_applyInst hok hU hC hr hx h'
  exact this.1

theorem inv_initial {rules : List Rule} (g : Graph) : Inv rules g (univ rules g) (initial g) := by
  refine foldl_induct _ _ _ _ (Inv.empty rules g _) fun T t ht hT => ?_
  have hacc : checkNode rules g T.concl ⟨T.concl.size, t, "fact", []⟩ = .ok t :=
    checkNode_fact (Graph.mem_toList.1 ht)
  rw [show T.concl.size = T.nodes.size by simp [Trace.concl]] at hacc
  exact hT.add hacc (over_universe ht)

theorem le_initial_mem {g : Graph} {t : Triple} (ht : t ∈ g) : t ∈ (initial g).concl :=
  foldl_mem (l := g.toList) (Inv [] g (univ [] g)) (fun T t => T.add t "fact" []) t
    (fun T u hu hT => by
      have hacc : checkNode [] g T.concl ⟨T.concl.size, u, "fact", []⟩ = .ok u :=
        checkNode_fact (Graph.mem_toList.1 hu)
      rw [show T.concl.size = T.nodes.size by simp [Trace.concl]] at hacc
      exact hT.add hacc (over_universe hu))
    (fun T u => Trace.le_add T u _ _) (Graph.mem_toList.2 ht) (fun T hT => Trace.mem_add hT.seen)
    Trace.empty (Inv.empty [] g _)

theorem inv_loop {rules : List Rule} {g : Graph} {U : List Term} (hok : RulesOK rules = true)
    (hU : UnivOK rules U) : ∀ (k : Nat) {T : Trace}, Inv rules g U T → Inv rules g U (loop rules k T)
  | 0, _, hT => hT
  | k + 1, T, hT => by
    simp only [loop]
    split
    · exact hT
    · exact inv_loop hok hU k (inv_round hok hU hT)

theorem le_loop (rules : List Rule) : ∀ (k : Nat) (T : Trace), T.Le (loop rules k T)
  | 0, _ => Trace.Le.refl _
  | k + 1, T => by
    simp only [loop]
    split
    · exact Trace.Le.refl _
    · exact (le_round rules T).trans (le_loop rules k _)

/-! ## Termination -/

theorem size_le {rules : List Rule} {g : Graph} {U : List Term} {T : Trace} (hT : Inv rules g U T) :
    T.nodes.size ≤ U.length ^ 3 := by
  have h := List.Nodup.length_le_of_subset hT.nodup (l₂ := triplesOver U)
    fun t ht => mem_triplesOver (hT.over t (Array.mem_toList_iff.1 ht))
  rw [length_triplesOver] at h
  simpa [Trace.concl] using h

/-- The last round of the loop adds nothing, when the fuel covers the universe. -/
theorem loop_fixpoint {rules : List Rule} {g : Graph} {U : List Term} (hok : RulesOK rules = true)
    (hU : UnivOK rules U) : ∀ (k : Nat) {T : Trace}, Inv rules g U T → U.length ^ 3 < T.nodes.size + k →
    (round rules (loop rules k T)).nodes.size ≤ (loop rules k T).nodes.size
  | 0, T, hT, hk => absurd (size_le hT) (by omega)
  | k + 1, T, hT, hk => by
    simp only [loop]
    split
    · rename_i h; exact h
    · rename_i h
      exact loop_fixpoint hok hU k (inv_round hok hU hT) (by omega)

/-! ## The theorems -/

theorem inv_saturate {rules : List Rule} (hok : RulesOK rules = true) (g : Graph) :
    Inv rules g (univ rules g) (saturate rules g) :=
  inv_loop hok (univOK rules g) _ (inv_initial g)

/-- Every triple of the closure is derivable from `g` under `rules`. -/
theorem saturate_sound {rules : List Rule} (hok : RulesOK rules = true) {g : Graph} {t : Triple}
    (h : t ∈ (saturate rules g).concl) : Derives rules g t :=
  checkNodes_sound (fun u hu => absurd hu (by simp)) (inv_saturate hok g).accepted t h

/-- The graph is in its closure. -/
theorem mem_saturate {rules : List Rule} {g : Graph} {t : Triple} (h : t ∈ g) :
    t ∈ (saturate rules g).concl :=
  (le_loop rules _ _).mem (le_initial_mem h)

/-- Every triple of the closure is over the universe of the graph and the rules. -/
theorem saturate_subset_universe {rules : List Rule} (hok : RulesOK rules = true) {g : Graph}
    {t : Triple} (h : t ∈ (saturate rules g).concl) : Over (univ rules g) t :=
  (inv_saturate hok g).over t h

/-- The fuel is enough: one more round adds no node. -/
theorem saturate_fixpoint {rules : List Rule} (hok : RulesOK rules = true) (g : Graph) :
    (round rules (saturate rules g)).nodes = (saturate rules g).nodes := by
  have h := loop_fixpoint hok (univOK rules g) ((univ rules g).length ^ 3 + 1) (inv_initial g)
    (by omega)
  have hle := le_round rules (saturate rules g)
  have hlen : (saturate rules g).nodes.toList.length =
      (round rules (saturate rules g)).nodes.toList.length := by
    simp only [Array.length_toList]
    exact Nat.le_antisymm (by simpa using hle.length_le) h
  exact (Array.toList_inj.1 (hle.eq_of_length hlen)).symm

/-! ## Closure -/

/-- A round puts the head of every rule instance over the round's start into the trace. -/
theorem round_complete {rules : List Rule} {g : Graph} {U : List Term} (hok : RulesOK rules = true)
    (hU : UnivOK rules U) {T : Trace} (hT : Inv rules g U T) {r : Rule} (hr : r ∈ rules)
    {τ : Subst} (hg : ∀ gd ∈ r.guards, gd.check τ = true) (hb : ∀ b ∈ r.body, b.apply τ ∈ T.concl) :
    r.head.apply τ ∈ (round rules T).concl := by
  obtain ⟨x, hx, hv⟩ := joinBody_complete (C := T.concl) (σ := []) hb (Agrees.nil τ)
  have hs := saturable_of hok hr
  simp only [Rule.Saturable, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    decide_eq_true_eq] at hs
  obtain ⟨⟨⟨-, hgv⟩, hrr⟩, -⟩ := hs
  have hsub := PSubst.toSubst_apply_eq hv
  have hguard : r.guards.all (·.check x.1.toSubst) = true :=
    List.all_eq_true.2 fun gd hgd => by
      rw [Guard.check_congr fun v hv => hsub _ (hgv gd hgd v hv)]; exact hg gd hgd
  have hhead : r.head.apply x.1.toSubst = r.head.apply τ :=
    TPat.apply_congr fun n hn => hsub n (hrr n hn)
  have hC : ∀ u ∈ T.concl, Over U u := hT.over
  let P : Trace → Prop := fun T' => Inv rules g U T' ∧ Keeps T.concl T'
  have inner : ∀ T', P T' → r.head.apply τ ∈ (roundRule T.concl T' r).concl :=
    foldl_mem P (applyInst r) _ (fun _ y hy h => inv_applyInst hok hU hC hr hy h)
      (le_applyInst r) hx fun T'' hT'' => by
        unfold applyInst
        rw [ite_eq_left hguard, ← hhead]
        exact Trace.mem_add hT''.1.seen
  exact foldl_mem P (roundRule T.concl) _
    (fun T' r' hr' h => foldl_induct P (applyInst r') _ T' h
      fun _ y hy h' => inv_applyInst hok hU hC hr' hy h')
    (le_roundRule T.concl) hr inner T ⟨hT, by intro i t h; exact h⟩

/-- The closure is closed under every rule of the list whose guards check. -/
theorem saturate_closed {rules : List Rule} (hok : RulesOK rules = true) {g : Graph} {r : Rule}
    (hr : r ∈ rules) {σ : Subst} (hg : ∀ gd ∈ r.guards, gd.check σ = true)
    (hb : ∀ b ∈ r.body, b.apply σ ∈ (saturate rules g).concl) :
    r.head.apply σ ∈ (saturate rules g).concl := by
  have h := round_complete hok (univOK rules g) (inv_saturate hok g) hr hg hb
  have e := saturate_fixpoint hok g
  simpa [Trace.concl, e] using h

end LeanRDF.Decide
