import LeanRDF.Model.Check

/-!
# When the countermodel checker accepts

The converse of the checker's soundness: a presentation that is well formed, satisfies the
regime's conditions and the data, falsifies the query and has a search within the budget is
accepted by `checkCountermodel`.
-/

namespace LeanRDF.Decide

open Model Model.Presentation

theorem failed?_none_of {checks : List (String × Bool)} (h : ∀ c ∈ checks, c.2 = true) :
    failed? checks = none := by
  unfold failed?
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro c hc
  simp [h c hc]

variable {P : Presentation}

theorem wfChecks_none (h : P.WellFormed) : failed? P.wfChecks = none := by
  apply failed?_none_of
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  simp only [wfChecks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, decide_eq_true_eq]
  exact ⟨a1, a2, a3.1, a4, a5, a6, a7, a8, a9⟩

theorem rdfChecks_none (h : P.RDFSorts) : failed? P.rdfChecks = none := by
  apply failed?_none_of
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  simp only [rdfChecks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, decide_eq_true_eq]
  exact ⟨a1, a2, a3, a4, a5, a6⟩

theorem rdfsChecks_none (h : P.RDFSSorts) : failed? P.rdfsChecks = none := by
  apply failed?_none_of
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := h
  simp only [rdfsChecks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, decide_eq_true_eq]
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩

-- @tg: implements:: [[openspec:entailment-decision#Decision completeness]] {note: "the checker accepts a countermodel"}
/-- The checker accepts a presentation that meets every condition it checks. -/
theorem checkCountermodel_ok {r : CRegime} {g q : Graph} {budget : Nat} (hw : P.WellFormed)
    (hr : r ≠ .simple → P.RDFSorts) (hs : r = .rdfs → P.RDFSSorts) (hd : P.DataHolds g)
    (hq : P.QueryFails q) (hb : P.searchSize q ≤ budget) :
    checkCountermodel r g q P budget = .ok () := by
  unfold checkCountermodel
  rw [countermodelFailure_eq_spec]
  unfold countermodelFailureSpec
  have e1 : (if r = .simple then none else failed? P.rdfChecks) = none := by
    split
    · rfl
    · exact rdfChecks_none (hr ‹_›)
  have e2 : (if r = .rdfs then failed? P.rdfsChecks else none) = none := by
    split
    · exact rdfsChecks_none (hs ‹_›)
    · rfl
  have e3 : g.toList.find? (fun t => !P.sHolds P.assignSort t) = none := by
    rw [List.find?_eq_none]
    intro t ht
    simp [hd t ht]
  have e4 : (assignments (graphBNodes q) P.irSorts).find?
      (fun f => q.toList.all (P.sHolds (asFun f))) = none := by
    rw [List.find?_eq_none]
    intro f hf
    obtain ⟨t, ht, h⟩ := hq f hf
    simp only [List.all_eq_true, Bool.not_eq_true']
    intro hall
    rw [hall t ht] at h
    cases h
  rw [wfChecks_none hw]
  simp only [e1, e2, e3, e4, show ¬ P.searchSize q > budget from Nat.not_lt.2 hb, if_false]

end LeanRDF.Decide
