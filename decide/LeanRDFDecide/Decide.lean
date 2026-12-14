import LeanRDFDecide.Certify
import LeanRDFDecide.Candidate

/-!
# The decision function

`decideEntailment r g q` decides `g ⊨ q` under simple, RDF or RDFS entailment. It only returns
evidence the trusted checkers accept:
1. the closure `C_g` of `g` under the regime's rules, in Lean (`saturate`);
2. for `rdf` and `rdfs`, a closure triple with an ill-typed `xsd:string` object gives
   INCONSISTENT with a clash certificate;
3. an instance of `q` in `C_g` gives PROVEN with a query certificate;
4. the canonical presentation of the closure of `g` and the seeds gives REFUTED;
5. otherwise UNKNOWN, with the checkers' reasons.

Each piece of evidence is run through its checker before it is returned, so the soundness
theorems below are corollaries of the checkers' theorems, and a bug in the search can only give
UNKNOWN.
-/

namespace LeanRDF.Decide

open Cert Model

/-- The outcome of a decision, with its evidence. -/
inductive Outcome where
  | inconsistent (c : Certificate)
  | proven (c : Certificate)
  | refuted (P : Presentation)
  /-- No decision: `limit` when a resource limit stopped the procedure. -/
  | unknown (reason : String) (limit : Bool := false)

/-- The presentation of a refutation. -/
def Outcome.refuted? : Outcome → Option Presentation
  | .refuted P => some P
  | _ => none

/-- Resource limits of a decision: the most closure triples, and the most query assignments the
model check may enumerate. `none` is no limit. -/
structure Limits where
  maxTriples : Option Nat := none
  maxAssignments : Option Nat := none
  deriving Repr, Inhabited

/-- `n` is over the limit. -/
def Limits.over (l : Option Nat) (n : Nat) : Bool := match l with | some m => m < n | none => false

/-- The rule list of a regime. -/
def rulesOf : CRegime → List Rule
  | .simple => RDFS.simpleRules
  | .rdf => RDFS.rdfRules
  | .rdfs => RDFS.rdfsRules

/-- Entailment under a regime. -/
def Entails : CRegime → Graph → Graph → Prop
  | .simple, g, q => g.SimpleEntails q
  | .rdf, g, q => g.RDFEntails q
  | .rdfs, g, q => g.RDFSEntails q

/-- The interpretations of a regime that has a clash rule. -/
def IsRegimeInterp : CRegime → DInterp → Prop
  | .simple, _ => False
  | .rdf, I => I.IsRDF
  | .rdfs, I => I.IsRDFS

theorem rulesOK_rulesOf : ∀ r, RulesOK (rulesOf r) = true
  | .simple => by decide
  | .rdf => by decide
  | .rdfs => by decide

/-- Every query triple is well-formed (a condition of simple-entailment certificates). -/
def queryWellFormed (q : Graph) : Bool := q.toList.all fun t => decide t.WellFormed

/-- The clash step, for the regimes with a clash rule. -/
def clashStep (r : CRegime) (g : Graph) (T : Trace) : Except String Certificate :=
  if r = .simple then .error "no clash rule" else
  match findClash T.concl with
  | none => .error "no clash"
  | some i =>
    let c := certifyClashP (rulesOf r) g T i
    match checkClash (rulesOf r) rdfsClashRules g c with
    | .ok () => .ok c
    | .error e => .error s!"the clash certificate was rejected: {e}"

/-- The query step. -/
def queryStep (r : CRegime) (g q : Graph) (T : Trace) : Except String Certificate :=
  match findInstance T.concl q with
  | none => .error "the query has no instance in the closure"
  | some σ =>
    let c := certifyQueryP (rulesOf r) g T q σ
    if r = .simple ∧ queryWellFormed q = false then
      .error "a query triple is not well-formed"
    else
      match checkQuery (rulesOf r) g q c with
      | .ok () => .ok c
      | .error e => .error s!"the query certificate was rejected: {e}"

/-- The closure of the data and the seeds. -/
def modelClosure (r : CRegime) (g q : Graph) : List Triple :=
  (saturate (rulesOf r) (g ∪ Graph.ofList (seeds r q))).concl.toList

/-- The candidate countermodel: `cand` of the closure of the data and the seeds. -/
def candidate (r : CRegime) (g q : Graph) : Presentation := cand (modelClosure r g q)

/-- The second candidate, outside the fragment: `Canonical.build` of the same closure, whose
triple-sort table tells triple terms apart. -/
def candidate' (r : CRegime) (g q : Graph) : Presentation :=
  Canonical.build (modelClosure r g q)

/-- The model step: the first candidate the model checker accepts, with a budget that covers its
query search; the second is tried only within the assignment limit. -/
def modelStep (lim : Option Nat) (r : CRegime) (g q : Graph) (P P' : Presentation) :
    Except String Presentation :=
  match checkCountermodel r g q P (P.searchSize q) with
  | .ok () => .ok P
  | .error e =>
    if Limits.over lim (P'.searchSize q) then
      .error s!"the candidate countermodel was rejected: {e}"
    else
    match checkCountermodel r g q P' (P'.searchSize q) with
    | .ok () => .ok P'
    | .error _ => .error s!"the candidate countermodel was rejected: {e}"

/-- Decide `g ⊨ q` under a regime within resource limits, with checked evidence. A limit can
only turn a decision into UNKNOWN. -/
def decideWithin (lim : Limits) (r : CRegime) (g q : Graph) : Outcome :=
  let T := saturate (rulesOf r) g
  if Limits.over lim.maxTriples T.concl.size then
    .unknown s!"the closure has {T.concl.size} triples" true
  else
  match clashStep r g T with
  | .ok c => .inconsistent c
  | .error _ =>
    match queryStep r g q T with
    | .ok c => .proven c
    | .error e₁ =>
      let P := candidate r g q
      if Limits.over lim.maxAssignments (P.searchSize q) then
        .unknown s!"{e₁}, and the model check needs {P.searchSize q} assignments" true
      else
      match modelStep lim.maxAssignments r g q P (candidate' r g q) with
      | .ok P => .refuted P
      | .error e₂ => .unknown s!"{e₁}; {e₂}"

-- @tg: implements:: [[openspec:entailment-decision#Decision function]]
/-- Decide `g ⊨ q` under a regime, with checked evidence. -/
def decideEntailment (r : CRegime) (g q : Graph) : Outcome := decideWithin {} r g q

/-- RDFS entailment. -/
def decideRDFS (g q : Graph) : Outcome := decideEntailment .rdfs g q

/-! ## Soundness -/

theorem clashStep_ok {r : CRegime} {g : Graph} {T : Trace} {c : Certificate}
    (h : clashStep r g T = .ok c) :
    r ≠ .simple ∧ checkClash (rulesOf r) rdfsClashRules g c = .ok () := by
  unfold clashStep at h
  split at h
  · cases h
  rename_i hr
  split at h
  · cases h
  simp only at h
  split at h
  · rename_i hc; cases h; exact ⟨hr, hc⟩
  · cases h

theorem queryStep_ok {r : CRegime} {g q : Graph} {T : Trace} {c : Certificate}
    (h : queryStep r g q T = .ok c) :
    (r = .simple → queryWellFormed q = true) ∧ checkQuery (rulesOf r) g q c = .ok () := by
  unfold queryStep at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hwf
  simp only at h
  split at h
  · rename_i hc; cases h
    exact ⟨fun hs => by simpa [hs] using hwf, hc⟩
  · cases h

theorem modelStep_ok {lim : Option Nat} {r : CRegime} {g q : Graph} {P P₁ P₂ : Presentation}
    (h : modelStep lim r g q P₁ P₂ = .ok P) :
    ∃ budget, checkCountermodel r g q P budget = .ok () := by
  unfold modelStep at h
  split at h
  · rename_i hc; cases h; exact ⟨_, hc⟩
  · split at h
    · cases h
    · split at h
      · rename_i hc; cases h; exact ⟨_, hc⟩
      · cases h

theorem queryWellFormed_iff {q : Graph} : queryWellFormed q = true → ∀ t ∈ q, t.WellFormed := by
  intro h t ht
  simpa using List.all_eq_true.1 h t (Graph.mem_toList.2 ht)

-- @tg: implements:: [[openspec:entailment-decision#Decision soundness]]
/-- PROVEN means entailment, under any limits. -/
theorem decideWithin_proven {lim : Limits} {r : CRegime} {g q : Graph} {c : Certificate}
    (h : decideWithin lim r g q = .proven c) : Entails r g q := by
  unfold decideWithin at h
  simp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i hq
    cases h
    obtain ⟨hwf, hc⟩ := queryStep_ok hq
    cases r with
    | simple => exact checkQuery_sound_simple (queryWellFormed_iff (hwf rfl)) hc
    | rdf => exact checkQuery_sound_rdf hc
    | rdfs => exact checkQuery_sound hc
  · split at h
    · cases h
    · split at h <;> cases h

/-- REFUTED means non-entailment, under any limits. -/
theorem decideWithin_refuted {lim : Limits} {r : CRegime} {g q : Graph} {P : Presentation}
    (h : decideWithin lim r g q = .refuted P) : ¬ Entails r g q := by
  unfold decideWithin at h
  simp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i hm
    cases h
    obtain ⟨b, hc⟩ := modelStep_ok hm
    cases r with
    | simple => exact checkCountermodel_sound_simple hc
    | rdf => exact checkCountermodel_sound_rdf hc
    | rdfs => exact checkCountermodel_sound_rdfs hc
  · cases h

/-- INCONSISTENT means the regime has no model of the data, under any limits. -/
theorem decideWithin_inconsistent {lim : Limits} {r : CRegime} {g q : Graph} {c : Certificate}
    (h : decideWithin lim r g q = .inconsistent c) :
    r ≠ .simple ∧ ¬ ∃ I : DInterp, IsRegimeInterp r I ∧ I.Satisfies g := by
  unfold decideWithin at h
  simp only at h
  split at h
  · cases h
  split at h
  · rename_i hc
    cases h
    obtain ⟨hr, hcc⟩ := clashStep_ok hc
    refine ⟨hr, ?_⟩
    cases r with
    | simple => exact absurd rfl hr
    | rdf => exact checkClash_sound_rdf hcc
    | rdfs => exact checkClash_sound_rdfs hcc
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h

/-- PROVEN means entailment. -/
theorem decideEntailment_proven {r : CRegime} {g q : Graph} {c : Certificate}
    (h : decideEntailment r g q = .proven c) : Entails r g q := decideWithin_proven h

/-- REFUTED means non-entailment. -/
theorem decideEntailment_refuted {r : CRegime} {g q : Graph} {P : Presentation}
    (h : decideEntailment r g q = .refuted P) : ¬ Entails r g q := decideWithin_refuted h

/-- INCONSISTENT means the regime has no model of the data. -/
theorem decideEntailment_inconsistent {r : CRegime} {g q : Graph} {c : Certificate}
    (h : decideEntailment r g q = .inconsistent c) :
    r ≠ .simple ∧ ¬ ∃ I : DInterp, IsRegimeInterp r I ∧ I.Satisfies g :=
  decideWithin_inconsistent h

/-- An inconsistent graph entails every query. -/
theorem decideEntailment_inconsistent_entails {r : CRegime} {g q : Graph} {c : Certificate}
    (h : decideEntailment r g q = .inconsistent c) : Entails r g q := by
  obtain ⟨hr, hn⟩ := decideEntailment_inconsistent h
  cases r with
  | simple => exact absurd rfl hr
  | rdf => exact fun I hI hg => absurd ⟨I, hI, hg⟩ hn
  | rdfs => exact fun I hI hg => absurd ⟨I, hI, hg⟩ hn

end LeanRDF.Decide
