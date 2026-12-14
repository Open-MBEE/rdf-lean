module
public import LeanRDF.Model.Index
public import LeanRDF.Parse.NTriples.Serializer

@[expose] public section

/-!
# The model checker

`checkCountermodel r g q P` accepts a presentation as a countermodel to `g ⊨ q` under the
regime `r` when:
- `P` is well-formed;
- the regime's sort-level conditions hold;
- the blank-node assignment of `P` makes every triple of `g` true;
- no assignment of resource sorts to the blank nodes of `q` makes every triple of `q` true,
  decided by enumerating every such assignment within a step budget. The enumeration drops a
  partial assignment as soon as a query triple it fully assigns is false (`firstAssignmentP_eq`).

Since truth depends only on sorts (`holds_iff`), the last check covers every assignment
`A : BlankNode → CDom` into IR (`not_satisfies_q`). Acceptance gives `¬ g.SimpleEntails q`,
`¬ g.RDFEntails q` or `¬ g.RDFSEntails q`.

The checker decides the conditions through hash indexes of the presentation
(`LeanRDF.Model.Index`); `countermodelFailure_eq_spec` proves it equal to
`countermodelFailureSpec`, which decides them over the lists as they are defined.
-/

namespace LeanRDF.Model

open Vocab

/-- The regimes a countermodel refutes in. -/
inductive CRegime where
  | simple | rdf | rdfs
  deriving DecidableEq, Repr, Inhabited

def CRegime.name : CRegime → String
  | .simple => "simple" | .rdf => "rdf" | .rdfs => "rdfs"

def CRegime.ofName? (s : String) : Option CRegime :=
  [CRegime.simple, .rdf, .rdfs].find? (·.name == s)

/-- The theorem an accepted countermodel stands for. -/
def CRegime.theoremName : CRegime → String
  | .simple => "checkCountermodel_sound_simple"
  | .rdf => "checkCountermodel_sound_rdf"
  | .rdfs => "checkCountermodel_sound_rdfs"

/-- The theorem an accepted countermodel over recognized datatypes stands for. -/
def CRegime.theoremNameOver : CRegime → String
  | .simple => "checkCountermodelOver_sound_simple"
  | .rdf => "checkCountermodelOver_sound_rdf"
  | .rdfs => "checkCountermodelOver_sound_rdfs"

namespace Presentation

variable (P : Presentation)

/-- The sort of a blank node of the data. -/
def assignSort (b : BlankNode) : Nat := (P.assign.lookup b).getD 0

/-- The resource sorts. -/
def irSorts : List Nat := (List.range P.n).filter (P.irB · = true)

/-- Every assignment of the sorts `ks` to the blank nodes `bs`. -/
def assignments : List BlankNode → List Nat → List (List (BlankNode × Nat))
  | [], _ => [[]]
  | b :: bs, ks => (assignments bs ks).flatMap fun f => ks.map fun k => (b, k) :: f

/-- An assignment list as a function; unlisted blank nodes get sort 0. -/
def asFun (f : List (BlankNode × Nat)) (b : BlankNode) : Nat := (f.lookup b).getD 0

/-- The blank nodes of a graph, each once. -/
def graphBNodes (g : Graph) : List BlankNode := dedup (g.toList.flatMap tripleBNodes)

/-- The data holds under the assignment of the presentation. -/
def DataHolds (g : Graph) : Prop := ∀ t ∈ g.toList, P.sHolds P.assignSort t = true

/-- No assignment of resource sorts satisfies the query. -/
def QueryFails (q : Graph) : Prop :=
  ∀ f ∈ assignments (graphBNodes q) P.irSorts, ∃ t ∈ q.toList, P.sHolds (asFun f) t = false

instance (g : Graph) : Decidable (P.DataHolds g) := by unfold DataHolds; infer_instance
instance (q : Graph) : Decidable (P.QueryFails q) := by unfold QueryFails; infer_instance

/-- The number of query assignments to try. -/
def searchSize (q : Graph) : Nat := P.irSorts.length ^ (graphBNodes q).length

/-- The first assignment of `assignments bs ks` for which `k` gives a value, enumerated in the
same order without building the list of assignments (`firstAssignment_eq`). -/
def firstAssignment {α : Type} (ks : List Nat) :
    List BlankNode → (List (BlankNode × Nat) → Option α) → Option α
  | [], k => k []
  | b :: bs, k => firstAssignment ks bs fun f => ks.findSome? fun c => k ((b, c) :: f)

theorem findSome?_flatMap {α β γ : Type} (l : List α) (g : α → List β) (k : β → Option γ) :
    (l.flatMap g).findSome? k = l.findSome? fun a => (g a).findSome? k := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.findSome?_append, ih, List.findSome?_cons]
    cases (g a).findSome? k <;> rfl

theorem firstAssignment_eq {α : Type} (ks : List Nat) :
    ∀ (bs : List BlankNode) (k : List (BlankNode × Nat) → Option α),
      firstAssignment ks bs k = (assignments bs ks).findSome? k
  | [], k => by simp only [firstAssignment, assignments, List.findSome?_cons, List.findSome?_nil]; cases k [] <;> rfl
  | b :: bs, k => by
    rw [firstAssignment, firstAssignment_eq ks bs, assignments, findSome?_flatMap]
    congr 1
    funext f
    rw [List.findSome?_map]
    rfl

/-- `firstAssignment` that drops a partial assignment as soon as `ok` rejects it. The blank nodes
are assigned in the order of `firstAssignment`, last first, so it returns the same first
assignment when `ok` rejects only partial assignments that no full one extending them passes
(`firstAssignmentP_eq`). -/
def firstAssignmentP {α : Type} (ks : List Nat) (ok : List (BlankNode × Nat) → Bool) :
    List BlankNode → (List (BlankNode × Nat) → Option α) → Option α
  | [], k => k []
  | b :: bs, k => firstAssignmentP ks ok bs fun f =>
      ks.findSome? fun c => if ok ((b, c) :: f) then k ((b, c) :: f) else none

theorem assignments_fst {ks : List Nat} :
    ∀ {bs : List BlankNode} {f : List (BlankNode × Nat)}, f ∈ assignments bs ks → f.map Prod.fst = bs
  | [], f, h => by
    simp only [assignments, List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; rfl
  | b :: bs, f, h => by
    simp only [assignments, List.mem_flatMap, List.mem_map] at h
    obtain ⟨g, hg, k, _, rfl⟩ := h
    simp only [List.map_cons, assignments_fst hg]

theorem findSome?_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.findSome? f = l.findSome? g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.findSome?_cons, List.findSome?_cons, h a (List.mem_cons_self ..),
      findSome?_congr_mem (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- The pruned search gives the result of the full one, when `ok` rejects a partial assignment
`s` only if `k` gives nothing on every full assignment `e ++ s` of the blank nodes. -/
theorem firstAssignmentP_eq {α : Type} (ks : List Nat) (ok : List (BlankNode × Nat) → Bool) :
    ∀ (bs : List BlankNode) (k : List (BlankNode × Nat) → Option α),
      (∀ e s, ok s = false → (e ++ s).map Prod.fst = bs → k (e ++ s) = none) →
      firstAssignmentP ks ok bs k = firstAssignment ks bs k
  | [], _, _ => rfl
  | b :: bs, k, hk => by
    rw [firstAssignmentP, firstAssignment, firstAssignmentP_eq ks ok bs _ ?_]
    · rw [firstAssignment_eq, firstAssignment_eq]
      refine findSome?_congr_mem fun f hf => findSome?_congr_mem fun c _ => ?_
      cases hc : ok ((b, c) :: f)
      · have := hk [] ((b, c) :: f) hc (by simp only [List.nil_append, List.map_cons, assignments_fst hf])
        simpa only [List.nil_append, Bool.false_eq_true, ite_false] using this.symm
      · rfl
    · intro e s hs he
      refine List.findSome?_eq_none_iff.2 fun c _ => ?_
      split
      · exact hk ((b, c) :: e) s hs (by simp only [List.cons_append, List.map_cons, he])
      · rfl

theorem lookup_append_of_not_mem {β : Type} {a : BlankNode} :
    ∀ {e : List (BlankNode × β)} {s : List (BlankNode × β)}, a ∉ e.map Prod.fst →
      (e ++ s).lookup a = s.lookup a
  | [], _, _ => rfl
  | (k, v) :: e, s, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have hne : (a == k) = false := beq_false_of_ne h.1
    simp only [List.cons_append, List.lookup, hne]
    exact lookup_append_of_not_mem h.2

theorem mem_fst_of_lookup {β : Type} {b : BlankNode} {v : β} :
    ∀ {s : List (BlankNode × β)}, s.lookup b = some v → b ∈ s.map Prod.fst
  | [], h => by cases h
  | (k, w) :: s, h => by
    simp only [List.lookup] at h
    by_cases hb : b = k
    · exact List.mem_map.2 ⟨(k, w), List.mem_cons_self .., hb.symm⟩
    · rw [beq_false_of_ne hb] at h
      exact List.mem_cons_of_mem _ (mem_fst_of_lookup h)

theorem nodup_dedup {α : Type} [DecidableEq α] : ∀ l : List α, (dedup l).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
    unfold dedup
    split
    · exact nodup_dedup xs
    · rename_i h; exact List.nodup_cons.2 ⟨h, nodup_dedup xs⟩

/-- A partial assignment survives when every query triple whose blank nodes it all assigns holds
under it. -/
def queryOK (x : Idx) (q : Graph) (s : List (BlankNode × Nat)) : Bool :=
  q.toList.all fun t => !(tripleBNodes t).all (fun b => (s.lookup b).isSome) || P.sHoldsX x (asFun s) t

/-- A full assignment under which every query triple holds. -/
def queryHit (x : Idx) (q : Graph) (f : List (BlankNode × Nat)) : Option (List (BlankNode × Nat)) :=
  if q.toList.all (P.sHoldsX x (asFun f)) then some f else none

theorem queryHit_def (x : Idx) (q : Graph) :
    P.queryHit x q = fun f => if q.toList.all (P.sHoldsX x (asFun f)) then some f else none := rfl

/-- Pruning the query search with `queryOK` keeps its result. -/
theorem firstAssignmentP_query (q : Graph) :
    firstAssignmentP P.irSorts (P.queryOK P.index q) (graphBNodes q) (P.queryHit P.index q) =
      firstAssignment P.irSorts (graphBNodes q) (P.queryHit P.index q) := by
  refine firstAssignmentP_eq _ _ _ _ fun e s hs he => ?_
  obtain ⟨t, ht, hft⟩ := List.all_eq_false.1 hs
  have hdom : (tripleBNodes t).all (fun b => (s.lookup b).isSome) = true := by
    cases h1 : (tripleBNodes t).all (fun b => (s.lookup b).isSome)
    · exact absurd (by rw [h1]; rfl) hft
    · rfl
  have hf : P.sHoldsX P.index (asFun s) t = false := by
    cases h2 : P.sHoldsX P.index (asFun s) t
    · rfl
    · exact absurd (by rw [h2, Bool.or_true]) hft
  have hnd : ((e ++ s).map Prod.fst).Nodup := he ▸ nodup_dedup _
  rw [List.map_append] at hnd
  have hagree : ∀ b ∈ tripleBNodes t, asFun (e ++ s) b = asFun s b := by
    intro b hb
    have hsome := List.all_eq_true.1 hdom b hb
    have hbs : b ∈ s.map Prod.fst := by
      cases hl : s.lookup b with
      | none => rw [hl] at hsome; cases hsome
      | some v => exact mem_fst_of_lookup hl
    have hne : b ∉ e.map Prod.fst := fun hbe => (List.nodup_append.1 hnd).2.2 b hbe b hbs rfl
    simp only [asFun, lookup_append_of_not_mem hne]
  have hfalse : P.sHoldsX P.index (asFun (e ++ s)) t = false := by
    rw [sHoldsX_eq] at hf ⊢
    rw [sHolds_congr P hagree]; exact hf
  have hn : q.toList.all (P.sHoldsX P.index (asFun (e ++ s))) = false :=
    List.all_eq_false.2 ⟨t, ht, by rw [hfalse]; exact Bool.false_ne_true⟩
  rw [queryHit_def]
  simp only [hn, Bool.false_eq_true, ite_false]

/-- `graphBNodes` through `dedupX`. -/
def graphBNodesX (g : Graph) : List BlankNode := dedupX (g.toList.flatMap tripleBNodes)

theorem graphBNodesX_eq (g : Graph) : graphBNodesX g = graphBNodes g := dedupX_eq _

/-- `assignSort` through the index. -/
def Idx.assignSort (x : Idx) (b : BlankNode) : Nat := (x.assign[b]?).getD 0

theorem assignSortX_eq : (P.index).assignSort = P.assignSort := by
  funext b
  simp only [Idx.assignSort, assignSort, index, Index.getElem?_assocMap]

end Presentation

open Presentation

/-- A term nests triple terms at most `n` deep. -/
def termDepthLE : Nat → Term → Bool
  | n, .triple s p o => n != 0 && termDepthLE (n - 1) s && termDepthLE (n - 1) p &&
      termDepthLE (n - 1) o
  | _, _ => true

/-- A term of the data as a failure message shows it: in N-Triples, cut after 1000 characters,
and elided when it nests triple terms more than 64 deep, so a rejection does not echo unbounded
input. -/
def showTerm (t : Term) : String :=
  if termDepthLE 64 t then
    let s := t.toNTriples
    if s.length ≤ 1000 then s else (s.take 1000).toString ++ "…"
  else "<<( … )>>"

/-- The number of assignments `k ^ m` as a message shows it: in decimal below `10 ^ 100`, and
as the power above, which spares printing a number of a hundred thousand digits. -/
def showCount (k m : Nat) : String :=
  let n := k ^ m
  if n < 10 ^ 100 then toString n else s!"{k}^{m}"

/-- Why a presentation is not a countermodel, if it is not: the conditions decided over the
lists of the presentation, as they are defined. -/
def countermodelFailureSpec (r : CRegime) (g q : Graph) (P : Presentation) (budget : Nat) :
    Option String :=
  match failed? P.wfChecks with
  | some e => some s!"not well-formed: {e}"
  | none =>
    match (if r = .simple then none else failed? P.rdfChecks) with
    | some e => some s!"condition failed: {e}"
    | none =>
      match (if r = .rdfs then failed? P.rdfsChecks else none) with
      | some e => some s!"condition failed: {e}"
      | none =>
        match g.toList.find? (fun t => !P.sHolds P.assignSort t) with
        | some t => some s!"a data triple does not hold: {showTerm t.s} {showTerm t.p} {showTerm t.o}"
        | none =>
          if P.searchSize q > budget then
            some s!"the query search needs {showCount P.irSorts.length (graphBNodes q).length} assignments, over the budget of {budget}"
          else
            match (assignments (graphBNodes q) P.irSorts).find?
                (fun f => q.toList.all (P.sHolds (asFun f))) with
            | some f => some s!"the query holds under the assignment {f.map fun (b, k) => s!"_:{b.label}↦{k}"}"
            | none => none

/-- Why a presentation is not a countermodel, if it is not. The conditions are decided through
hash indexes built once (`Presentation.index`); the result, messages included, is the one of
`countermodelFailureSpec` (`countermodelFailure_eq_spec`). -/
def countermodelFailure (r : CRegime) (g q : Graph) (P : Presentation) (budget : Nat) :
    Option String :=
  let x := P.index
  match failed? (P.wfChecksX x) with
  | some e => some s!"not well-formed: {e}"
  | none =>
    match (if r = .simple then none else failed? (P.rdfChecksX x)) with
    | some e => some s!"condition failed: {e}"
    | none =>
      match (if r = .rdfs then failed? (P.rdfsChecksX x) else none) with
      | some e => some s!"condition failed: {e}"
      | none =>
        match g.toList.find? (fun t => !P.sHoldsX x x.assignSort t) with
        | some t => some s!"a data triple does not hold: {showTerm t.s} {showTerm t.p} {showTerm t.o}"
        | none =>
          let bs := graphBNodesX q
          let ks := P.irSorts
          let size := ks.length ^ bs.length
          if size > budget then
            some s!"the query search needs {showCount ks.length bs.length} assignments, over the budget of {budget}"
          else
            match firstAssignmentP ks (P.queryOK x q) bs (P.queryHit x q) with
            | some f => some s!"the query holds under the assignment {f.map fun (b, k) => s!"_:{b.label}↦{k}"}"
            | none => none

/-- The indexed checker gives the result of the list definitions. -/
theorem countermodelFailure_eq_spec (r : CRegime) (g q : Graph) (P : Presentation)
    (budget : Nat) : countermodelFailure r g q P budget = countermodelFailureSpec r g q P budget := by
  simp only [countermodelFailure, graphBNodesX_eq, firstAssignmentP_query]
  simp only [countermodelFailureSpec, queryHit_def, wfChecksX_eq, rdfChecksX_eq,
    rdfsChecksX_eq, sHoldsX_eq, assignSortX_eq, firstAssignment_eq,
    List.find?_eq_findSome?_guard]
  rfl

-- @tg: implements:: [[openspec:countermodels#Model checker]]
/-- Check a countermodel to `g ⊨ q` under a regime, with a step budget for the query search. -/
def checkCountermodel (r : CRegime) (g q : Graph) (P : Presentation) (budget : Nat := 1000000) :
    Except String Unit :=
  match countermodelFailure r g q P budget with
  | some e => .error e
  | none => .ok ()

/-! ## Checking over recognized datatypes -/

/-- Why a presentation is not a countermodel over the recognized datatypes `ds`, if it is not:
the checks of `countermodelFailureSpec` with well-formedness over `ds`, the class conditions of
`ds` under RDF and RDFS, and `rdfs:Datatype` for `ds` under RDFS; truth is read over `ds`. -/
def countermodelFailureOverSpec (ds : List Xsd.DType) (r : CRegime) (g q : Graph)
    (P : Presentation) (budget : Nat) : Option String :=
  match failed? (P.wfChecksOver ds) with
  | some e => some s!"not well-formed: {e}"
  | none =>
    match (if r = .simple then none else failed? (P.rdfChecks ++ P.xsdChecks ds)) with
    | some e => some s!"condition failed: {e}"
    | none =>
      match (if r = .rdfs then failed? (P.rdfsChecks ++ P.xsdRdfsChecks ds) else none) with
      | some e => some s!"condition failed: {e}"
      | none =>
        match g.toList.find? (fun t => !P.sHoldsOver ds P.assignSort t) with
        | some t => some s!"a data triple does not hold: {showTerm t.s} {showTerm t.p} {showTerm t.o}"
        | none =>
          if P.searchSize q > budget then
            some s!"the query search needs {showCount P.irSorts.length (graphBNodes q).length} assignments, over the budget of {budget}"
          else
            match (assignments (graphBNodes q) P.irSorts).find?
                (fun f => q.toList.all (P.sHoldsOver ds (asFun f))) with
            | some f => some s!"the query holds under the assignment {f.map fun (b, k) => s!"_:{b.label}↦{k}"}"
            | none => none

/-- Why a presentation is not a countermodel over `ds`, decided through the hash indexes; the
result is the one of `countermodelFailureOverSpec` (`countermodelFailureOver_eq_spec`). -/
def countermodelFailureOver (ds : List Xsd.DType) (r : CRegime) (g q : Graph) (P : Presentation)
    (budget : Nat) : Option String :=
  let x := P.index
  match failed? (P.wfChecksOverX x ds) with
  | some e => some s!"not well-formed: {e}"
  | none =>
    match (if r = .simple then none else failed? (P.rdfChecksX x ++ P.xsdChecksX x ds)) with
    | some e => some s!"condition failed: {e}"
    | none =>
      match (if r = .rdfs then failed? (P.rdfsChecksX x ++ P.xsdRdfsChecksX x ds) else none) with
      | some e => some s!"condition failed: {e}"
      | none =>
        match g.toList.find? (fun t => !P.sHoldsOverX x ds x.assignSort t) with
        | some t => some s!"a data triple does not hold: {showTerm t.s} {showTerm t.p} {showTerm t.o}"
        | none =>
          let bs := graphBNodesX q
          let ks := P.irSorts
          let size := ks.length ^ bs.length
          if size > budget then
            some s!"the query search needs {showCount ks.length bs.length} assignments, over the budget of {budget}"
          else
            match firstAssignment ks bs
                (fun f => if q.toList.all (P.sHoldsOverX x ds (asFun f)) then some f else none) with
            | some f => some s!"the query holds under the assignment {f.map fun (b, k) => s!"_:{b.label}↦{k}"}"
            | none => none

/-- The indexed checker over `ds` gives the result of the list definitions. -/
theorem countermodelFailureOver_eq_spec (ds : List Xsd.DType) (r : CRegime) (g q : Graph)
    (P : Presentation) (budget : Nat) :
    countermodelFailureOver ds r g q P budget = countermodelFailureOverSpec ds r g q P budget := by
  simp only [countermodelFailureOver, countermodelFailureOverSpec, wfChecksOverX_eq, rdfChecksX_eq,
    rdfsChecksX_eq, xsdChecksX_eq, xsdRdfsChecksX_eq, sHoldsOverX_eq, assignSortX_eq,
    graphBNodesX_eq, firstAssignment_eq, List.find?_eq_findSome?_guard]
  rfl

-- @tg: implements:: [[openspec:countermodels#Countermodels over recognized datatypes]]
/-- Check a countermodel to `g ⊨ q` under a regime over the recognized datatypes `ds`: the checks
of `checkCountermodel` with `WellFormedOver ds`, the class condition of each `d ∈ ds` and, under
RDFS, `rdfs:Datatype` for each `d ∈ ds`. -/
def checkCountermodelOver (ds : List Xsd.DType) (r : CRegime) (g q : Graph) (P : Presentation)
    (budget : Nat := 1000000) : Except String Unit :=
  match countermodelFailureOver ds r g q P budget with
  | some e => .error e
  | none => .ok ()

/-! ## Soundness -/

namespace Presentation

variable {P : Presentation}

theorem mem_assignments {bs : List BlankNode} {ks : List Nat} {σ : BlankNode → Nat}
    (h : ∀ b ∈ bs, σ b ∈ ks) : bs.map (fun b => (b, σ b)) ∈ assignments bs ks := by
  induction bs with
  | nil => exact .head _
  | cons b bs ih =>
    simp only [List.map_cons, assignments, List.mem_flatMap, List.mem_map]
    exact ⟨_, ih (fun c hc => h c (.tail _ hc)), σ b, h b (.head _), rfl⟩

theorem asFun_map {bs : List BlankNode} {σ : BlankNode → Nat} {b : BlankNode} (h : b ∈ bs) :
    asFun (bs.map fun c => (c, σ c)) b = σ b := by
  induction bs with
  | nil => cases h
  | cons c cs ih =>
    unfold asFun
    simp only [List.map_cons, List.lookup]
    by_cases e : b = c
    · subst e; simp
    · have hb : b ∈ cs := (List.mem_cons.1 h).resolve_left e
      have : (b == c) = false := by simpa using e
      rw [this]; exact ih hb

theorem sortOf_assign {ds : List Xsd.DType} (hw : P.WellFormedOver ds) (b : BlankNode) :
    P.sortOf (.base (P.assignSort b)) = P.assignSort b ∧ P.irB (P.assignSort b) = true := by
  unfold assignSort
  cases h : P.assign.lookup b with
  | some k =>
    obtain ⟨h1, h2, h3⟩ := hw.assign _ (lookup_mem h)
    exact ⟨sortOf_base_of h1 h2, h3⟩
  | none => exact ⟨sortOf_base_of hw.zero.1 hw.zero.2.1, hw.zero.2.2⟩

/-- The presented interpretation satisfies the data. -/
theorem satisfies_g (hw : P.WellFormed) {g : Graph} (h : P.DataHolds g) :
    (P.interp hw).Satisfies g := by
  refine ⟨fun b => .base (P.assignSort b), fun b => ?_, fun t ht => ?_⟩
  · show P.irB (P.sortOf (.base (P.assignSort b))) = true
    rw [(sortOf_assign hw b).1]; exact (sortOf_assign hw b).2
  rw [holds_iff hw]
  have e : (fun b => P.sortOf (CDom.base (P.assignSort b))) = P.assignSort :=
    funext fun b => (sortOf_assign hw b).1
  rw [e]
  exact h t (Graph.mem_toList.2 ht)

-- @tg: implements:: [[openspec:countermodels#Countermodel soundness]] {note: "query-search completeness"}
/-- Query-search completeness: if no enumerated sort assignment satisfies `q`, no blank-node
mapping into IR does. -/
theorem not_satisfies_q (hw : P.WellFormed) {q : Graph} (h : P.QueryFails q) :
    ¬ (P.interp hw).Satisfies q := by
  rintro ⟨A, hA, hq⟩
  let σ := fun b => P.sortOf (A b)
  have hirs : ∀ b ∈ graphBNodes q, σ b ∈ P.irSorts := fun b _ => by
    simp only [irSorts, List.mem_filter, List.mem_range]
    exact ⟨sortOf_lt hw (A b), hA b⟩
  obtain ⟨t, ht, hf⟩ := h _ (mem_assignments hirs)
  have hagree : ∀ b ∈ tripleBNodes t, σ b = asFun ((graphBNodes q).map fun c => (c, σ c)) b :=
    fun b hb => (asFun_map (mem_dedup.2 (List.mem_flatMap.2 ⟨t, ht, hb⟩))).symm
  have := (holds_iff hw A t).1 (hq t (Graph.mem_toList.1 ht))
  rw [sHolds_congr P hagree] at this
  rw [this] at hf
  cases hf

/-- What an accepted countermodel gives. -/
structure Accepted (r : CRegime) (g q : Graph) (P : Presentation) : Prop where
  wf : P.WellFormed
  rdf : r ≠ .simple → P.RDFSorts
  rdfs : r = .rdfs → P.RDFSSorts
  data : P.DataHolds g
  query : P.QueryFails q

theorem accepted_of_none {r : CRegime} {g q : Graph} {P : Presentation} {budget : Nat}
    (hf : countermodelFailure r g q P budget = none) : Accepted r g q P := by
  rw [countermodelFailure_eq_spec] at hf
  unfold countermodelFailureSpec at hf
  split at hf
  · cases hf
  rename_i hwf
  have wf := wellFormed_of hwf
  split at hf
  · cases hf
  rename_i hrdf
  split at hf
  · cases hf
  rename_i hrdfs
  split at hf
  · cases hf
  rename_i hdata
  split at hf
  · cases hf
  split at hf
  · cases hf
  rename_i hq
  refine ⟨wf, fun hr => ?_, fun hr => ?_, ?_, ?_⟩
  · simp only [hr, ite_false] at hrdf; exact rdfSorts_of hrdf
  · simp only [hr, ite_true] at hrdfs; exact rdfsSorts_of hrdfs
  · intro t ht
    rw [List.find?_eq_none] at hdata
    simpa using hdata t ht
  · intro f hf'
    rw [List.find?_eq_none] at hq
    have h2 : q.toList.all (P.sHolds (asFun f)) = false := by simpa using hq f hf'
    rw [List.all_eq_false] at h2
    obtain ⟨t, ht, e⟩ := h2
    exact ⟨t, ht, by simpa using e⟩

theorem accepted_of {r : CRegime} {g q : Graph} {P : Presentation} {budget : Nat}
    (h : checkCountermodel r g q P budget = .ok ()) : Accepted r g q P := by
  unfold checkCountermodel at h
  split at h
  · cases h
  · rename_i hf; exact accepted_of_none hf

end Presentation

open Presentation

/-- An accepted countermodel's interpretation satisfies the data and not the query. -/
theorem checkCountermodel_interp {r : CRegime} {g q : Graph} {P : Presentation} {budget : Nat}
    (h : checkCountermodel r g q P budget = .ok ()) :
    ∃ hw : P.WellFormed, (P.interp hw).Satisfies g ∧ ¬ (P.interp hw).Satisfies q := by
  have a := accepted_of h
  exact ⟨a.wf, satisfies_g a.wf a.data, not_satisfies_q a.wf a.query⟩

/-- An accepted countermodel under `simple` proves non-entailment. -/
theorem checkCountermodel_sound_simple {g q : Graph} {P : Presentation} {budget : Nat}
    (h : checkCountermodel .simple g q P budget = .ok ()) : ¬ g.SimpleEntails q := by
  obtain ⟨hw, hg, hq⟩ := checkCountermodel_interp h
  exact fun e => hq (e _ hg)

/-- An accepted countermodel under `rdf` proves non-entailment. -/
theorem checkCountermodel_sound_rdf {g q : Graph} {P : Presentation} {budget : Nat}
    (h : checkCountermodel .rdf g q P budget = .ok ()) : ¬ g.RDFEntails q := by
  have a := accepted_of h
  exact fun e => not_satisfies_q a.wf a.query
    (e (P.dinterp a.wf) (isRDF_of a.wf (a.rdf (by decide))) (satisfies_g a.wf a.data))

/-- An accepted countermodel under `rdfs` proves non-entailment. -/
theorem checkCountermodel_sound_rdfs {g q : Graph} {P : Presentation} {budget : Nat}
    (h : checkCountermodel .rdfs g q P budget = .ok ()) : ¬ g.RDFSEntails q := by
  have a := accepted_of h
  exact fun e => not_satisfies_q a.wf a.query
    (e (P.dinterp a.wf) (isRDFS_of a.wf (a.rdf (by decide)) (a.rdfs rfl)) (satisfies_g a.wf a.data))

/-- An accepted countermodel under `rdfs` also gives an RDFS model of the data: the data is
consistent, so no clash certificate for it can be accepted. -/
theorem checkCountermodel_consistent {g q : Graph} {P : Presentation} {budget : Nat}
    (h : checkCountermodel .rdfs g q P budget = .ok ()) :
    ∃ I : DInterp, I.IsRDFS ∧ I.Satisfies g := by
  have a := accepted_of h
  exact ⟨P.dinterp a.wf, isRDFS_of a.wf (a.rdf (by decide)) (a.rdfs rfl), satisfies_g a.wf a.data⟩

/-- `checkCountermodel` as a Boolean, for `native_decide` in tests. -/
def checkCountermodelB (r : CRegime) (g q : Graph) (P : Presentation) (budget : Nat := 1000000) : Bool :=
  (checkCountermodel r g q P budget).toBool

theorem checkCountermodelB_ok {r : CRegime} {g q : Graph} {P : Presentation} {budget : Nat}
    (h : checkCountermodelB r g q P budget = true) : checkCountermodel r g q P budget = .ok () := by
  unfold checkCountermodelB at h
  cases e : checkCountermodel r g q P budget with
  | ok u => rfl
  | error m => rw [e] at h; simp [Except.toBool] at h


/-! ## Soundness over recognized datatypes -/

namespace Presentation

variable {P : Presentation} {ds : List Xsd.DType}

/-- The presented interpretation over `ds` satisfies the data. -/
theorem satisfies_gOver (hw : P.WellFormedOver ds) {g : Graph}
    (h : ∀ t ∈ g.toList, P.sHoldsOver ds P.assignSort t = true) :
    (P.interpOver ds hw).Satisfies g := by
  refine ⟨fun b => .base (P.assignSort b), fun b => ?_, fun t ht => ?_⟩
  · show P.irB (P.sortOf (.base (P.assignSort b))) = true
    rw [(sortOf_assign hw b).1]; exact (sortOf_assign hw b).2
  rw [holds_iffOver hw]
  have e : (fun b => P.sortOfOver ds (CDom.base (P.assignSort b))) = P.assignSort :=
    funext fun b => (sortOf_assign hw b).1
  rw [e]
  exact h t (Graph.mem_toList.2 ht)

theorem sdenOver_congr (P : Presentation) {σ σ' : BlankNode → Nat} :
    ∀ {t : Term}, (∀ b ∈ termBNodes t, σ b = σ' b) → P.sdenOver ds σ t = P.sdenOver ds σ' t
  | .iri _, _ => rfl
  | .lit _, _ => rfl
  | .bnode b, h => by simp [sdenOver, h b (by simp [termBNodes])]
  | .triple s p o, h => by
    simp only [termBNodes, List.mem_append] at h
    simp only [sdenOver, sdenOver_congr P (fun b hb => h b (.inl (.inl hb))),
      sdenOver_congr P (fun b hb => h b (.inl (.inr hb))), sdenOver_congr P (fun b hb => h b (.inr hb))]

theorem sHoldsOver_congr (P : Presentation) {σ σ' : BlankNode → Nat} {t : Triple}
    (h : ∀ b ∈ tripleBNodes t, σ b = σ' b) : P.sHoldsOver ds σ t = P.sHoldsOver ds σ' t := by
  simp only [tripleBNodes, List.mem_append] at h
  simp only [sHoldsOver, sdenOver_congr P (fun b hb => h b (.inl (.inl hb))),
    sdenOver_congr P (fun b hb => h b (.inl (.inr hb))), sdenOver_congr P (fun b hb => h b (.inr hb))]

/-- Query-search completeness over `ds`. -/
theorem not_satisfies_qOver (hw : P.WellFormedOver ds) {q : Graph}
    (h : ∀ f ∈ assignments (graphBNodes q) P.irSorts, ∃ t ∈ q.toList,
      P.sHoldsOver ds (asFun f) t = false) :
    ¬ (P.interpOver ds hw).Satisfies q := by
  rintro ⟨A, hA, hq⟩
  let σ := fun b => P.sortOfOver ds (A b)
  have hirs : ∀ b ∈ graphBNodes q, σ b ∈ P.irSorts := fun b _ => by
    simp only [irSorts, List.mem_filter, List.mem_range]
    exact ⟨sortOfOver_lt hw (A b), hA b⟩
  obtain ⟨t, ht, hf⟩ := h _ (mem_assignments hirs)
  have hagree : ∀ b ∈ tripleBNodes t, σ b = asFun ((graphBNodes q).map fun c => (c, σ c)) b :=
    fun b hb => (asFun_map (mem_dedup.2 (List.mem_flatMap.2 ⟨t, ht, hb⟩))).symm
  have := (holds_iffOver hw A t).1 (hq t (Graph.mem_toList.1 ht))
  rw [sHoldsOver_congr P hagree] at this
  rw [this] at hf
  cases hf

/-- What an accepted countermodel over `ds` gives. -/
structure AcceptedOver (ds : List Xsd.DType) (r : CRegime) (g q : Graph) (P : Presentation) :
    Prop where
  wf : P.WellFormedOver ds
  rdf : r ≠ .simple → P.RDFSorts ∧ P.XsdSorts ds
  rdfs : r = .rdfs → P.RDFSSorts ∧ P.XsdRDFSSorts ds
  data : ∀ t ∈ g.toList, P.sHoldsOver ds P.assignSort t = true
  query : ∀ f ∈ assignments (graphBNodes q) P.irSorts, ∃ t ∈ q.toList,
    P.sHoldsOver ds (asFun f) t = false

theorem failed?_append_none {a b : List (String × Bool)} (h : failed? (a ++ b) = none) :
    failed? a = none ∧ failed? b = none := by
  unfold failed? at *
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  refine ⟨?_, ?_⟩ <;> rw [Option.map_eq_none_iff, List.find?_eq_none] <;> intro c hc
  · exact h c (List.mem_append_left _ hc)
  · exact h c (List.mem_append_right _ hc)

theorem acceptedOver_of {r : CRegime} {g q : Graph} {budget : Nat}
    (h : checkCountermodelOver ds r g q P budget = .ok ()) : AcceptedOver ds r g q P := by
  unfold checkCountermodelOver at h
  split at h
  · cases h
  rename_i hf
  rw [countermodelFailureOver_eq_spec] at hf
  unfold countermodelFailureOverSpec at hf
  split at hf
  · cases hf
  rename_i hwf
  have wf := wellFormedOver_of hwf
  split at hf
  · cases hf
  rename_i hrdf
  split at hf
  · cases hf
  rename_i hrdfs
  split at hf
  · cases hf
  rename_i hdata
  split at hf
  · cases hf
  split at hf
  · cases hf
  rename_i hq
  refine ⟨wf, fun hr => ?_, fun hr => ?_, ?_, ?_⟩
  · simp only [hr, ite_false] at hrdf
    obtain ⟨a, b⟩ := failed?_append_none hrdf
    exact ⟨rdfSorts_of a, xsdSorts_of b⟩
  · simp only [hr, ite_true] at hrdfs
    obtain ⟨a, b⟩ := failed?_append_none hrdfs
    exact ⟨rdfsSorts_of a, xsdRdfsSorts_of b⟩
  · intro t ht
    rw [List.find?_eq_none] at hdata
    simpa using hdata t ht
  · intro f hf'
    rw [List.find?_eq_none] at hq
    have h2 : q.toList.all (P.sHoldsOver ds (asFun f)) = false := by simpa using hq f hf'
    rw [List.all_eq_false] at h2
    obtain ⟨t, ht, e⟩ := h2
    exact ⟨t, ht, by simpa using e⟩

end Presentation

open Presentation

-- @tg: implements:: [[openspec:countermodels#Countermodels over recognized datatypes]] {note: "soundness, simple"}
/-- An accepted countermodel over `ds` under `simple` proves D-non-entailment over `ds`. -/
theorem checkCountermodelOver_sound_simple {ds : List Xsd.DType} {g q : Graph} {P : Presentation}
    {budget : Nat} (h : checkCountermodelOver ds .simple g q P budget = .ok ()) :
    ¬ g.DEntailsOver ds q := by
  have a := acceptedOver_of h
  exact fun e => not_satisfies_qOver a.wf a.query
    (e (P.dinterpOver ds a.wf) (satisfies_gOver a.wf a.data))

-- @tg: implements:: [[openspec:countermodels#Countermodels over recognized datatypes]] {note: "soundness, rdf"}
/-- An accepted countermodel over `ds` under `rdf` proves RDF non-entailment over `ds`. -/
theorem checkCountermodelOver_sound_rdf {ds : List Xsd.DType} {g q : Graph} {P : Presentation}
    {budget : Nat} (h : checkCountermodelOver ds .rdf g q P budget = .ok ()) :
    ¬ g.RDFEntailsOver ds q := by
  have a := acceptedOver_of h
  have hr := a.rdf (by decide)
  exact fun e => not_satisfies_qOver a.wf a.query
    (e (P.dinterpOver ds a.wf) (isXsdRDF_of a.wf hr.1 hr.2) (satisfies_gOver a.wf a.data))

-- @tg: implements:: [[openspec:countermodels#Countermodels over recognized datatypes]] {note: "soundness, rdfs"}
/-- An accepted countermodel over `ds` under `rdfs` proves RDFS non-entailment over `ds`. -/
theorem checkCountermodelOver_sound_rdfs {ds : List Xsd.DType} {g q : Graph} {P : Presentation}
    {budget : Nat} (h : checkCountermodelOver ds .rdfs g q P budget = .ok ()) :
    ¬ g.RDFSEntailsOver ds q := by
  have a := acceptedOver_of h
  have hr := a.rdf (by decide)
  have hs := a.rdfs rfl
  exact fun e => not_satisfies_qOver a.wf a.query
    (e (P.dinterpOver ds a.wf) (isXsdRDFS_of a.wf hr.1 hs.1 hr.2 hs.2) (satisfies_gOver a.wf a.data))

/-- An accepted countermodel over `ds` under `rdfs` gives an RDFS model of the data recognizing
`ds`: the data is consistent over `ds`. -/
theorem checkCountermodelOver_consistent {ds : List Xsd.DType} {g q : Graph} {P : Presentation}
    {budget : Nat} (h : checkCountermodelOver ds .rdfs g q P budget = .ok ()) :
    ∃ I : XsdInterp ds, I.IsRDFS ∧ I.Satisfies g := by
  have a := acceptedOver_of h
  have hr := a.rdf (by decide)
  have hs := a.rdfs rfl
  exact ⟨P.dinterpOver ds a.wf, isXsdRDFS_of a.wf hr.1 hs.1 hr.2 hs.2, satisfies_gOver a.wf a.data⟩

/-- A refutation over `ds` is also one over D₀: RDF non-entailment over `ds` gives base RDF
non-entailment (`RDFEntails.over`). -/
theorem checkCountermodelOver_not_rdf {ds : List Xsd.DType} {g q : Graph} {P : Presentation}
    {budget : Nat} (h : checkCountermodelOver ds .rdf g q P budget = .ok ()) : ¬ g.RDFEntails q :=
  fun e => checkCountermodelOver_sound_rdf h (Graph.RDFEntails.over e)

/-- `checkCountermodelOver` as a Boolean. -/
def checkCountermodelOverB (ds : List Xsd.DType) (r : CRegime) (g q : Graph) (P : Presentation)
    (budget : Nat := 1000000) : Bool :=
  (checkCountermodelOver ds r g q P budget).toBool

theorem checkCountermodelOverB_ok {ds : List Xsd.DType} {r : CRegime} {g q : Graph}
    {P : Presentation} {budget : Nat} (h : checkCountermodelOverB ds r g q P budget = true) :
    checkCountermodelOver ds r g q P budget = .ok () := by
  unfold checkCountermodelOverB at h
  cases e : checkCountermodelOver ds r g q P budget with
  | ok u => rfl
  | error m => rw [e] at h; simp [Except.toBool] at h

end LeanRDF.Model
