import LeanRDFDecide
import LeanRDFPolicy.Decide

/-!
# Decisions within the fragment

`findEvidence G R` asks the decision procedure of `leanrdf-decide` (`decideEntailment .rdfs`)
about the prohibition pattern and, when it is refuted, about the permission pattern, and keeps
the evidence it returns; `decideAuto G R` is `decideOn` on that evidence, so its outcomes have
the theorems of `decideOn`. When both patterns are in V1's fragment, `decideAuto_total` says
that a request is never left undecided for lack of evidence, and `allowed_iff_permit` that it is
allowed exactly when it is permitted.
-/

namespace LeanRDF.Policy

open Cert Model Decide

/-! ## The evidence V1 returns is the evidence its checkers accept -/

theorem modelStep_ok_size {lim : Option Nat} {r : CRegime} {g q : Graph} {P P₁ P₂ : Presentation}
    (h : modelStep lim r g q P₁ P₂ = .ok P) : checkCountermodel r g q P (P.searchSize q) = .ok () := by
  unfold modelStep at h
  split at h
  · rename_i hc; cases h; exact hc
  · split at h
    · cases h
    · split at h
      · rename_i hc; cases h; exact hc
      · cases h

theorem decideEntailment_proven_ok {r : CRegime} {g q : Graph} {c : Certificate}
    (h : decideEntailment r g q = .proven c) : checkQuery (rulesOf r) g q c = .ok () := by
  unfold decideEntailment decideWithin at h
  simp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i hq; cases h; exact (queryStep_ok hq).2
  · split at h
    · cases h
    · split at h <;> cases h

theorem decideEntailment_refuted_ok {r : CRegime} {g q : Graph} {P : Presentation}
    (h : decideEntailment r g q = .refuted P) : checkCountermodel r g q P (P.searchSize q) = .ok () := by
  unfold decideEntailment decideWithin at h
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
  · rename_i hm; cases h; exact modelStep_ok_size hm
  · cases h

theorem decideEntailment_inconsistent_ok {r : CRegime} {g q : Graph} {c : Certificate}
    (h : decideEntailment r g q = .inconsistent c) :
    checkClash (rulesOf r) rdfsClashRules g c = .ok () := by
  unfold decideEntailment decideWithin at h
  simp only at h
  split at h
  · cases h
  split at h
  · rename_i hc; cases h; exact (clashStep_ok hc).2
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h

/-- The checkers do not read the envelope. -/
theorem checkQuery_unenveloped (rules : List Rule) (g q : Graph) (c : Certificate) :
    checkQuery rules g q { c with envelope := none } = checkQuery rules g q c := rfl

theorem checkClash_unenveloped (rules : List Rule) (cs : List ClashRule) (g : Graph) (c : Certificate) :
    checkClash rules cs g { c with envelope := none } = checkClash rules cs g c := rfl

/-! ## The evidence and the decision -/

-- @tg: implements:: [[openspec:policy-decisions#Evidence from the decision procedure]]
/-- The evidence the decision procedure finds for a request, without envelopes. -/
def findEvidence (G : Graph) (R : Request) : Evidence :=
  match decideEntailment .rdfs G (pattern .prohibition R) with
  | .inconsistent c => { clash := some { c with envelope := none } }
  | .proven c => { deny := some { c with envelope := none } }
  | .unknown _ _ => {}
  | .refuted P =>
    let ev : Evidence := { absence := some ⟨.rdfs, P, none, []⟩ }
    match decideEntailment .rdfs G (pattern .permission R) with
    | .proven c => { ev with permit := some { c with envelope := none } }
    | _ => ev

/-- Decide a request with the evidence the decision procedure finds. -/
def decideAuto (G : Graph) (R : Request) : Decision := decideOn G R (findEvidence G R)

/-- Decide a request over its decision graph with the evidence the decision procedure finds. -/
def decideAutoFor (policies data : Graph) (R : Request) : Decision :=
  decideAuto (decisionGraph policies data R) R

theorem acceptCert_of_proven {G : Graph} {K : Kind} {R : Request} {c : Certificate}
    (h : decideEntailment .rdfs G (pattern K R) = .proven c) :
    acceptCert G (pattern K R) { c with envelope := none } = .ok () := by
  have := decideEntailment_proven_ok h
  simp only [acceptCert, checkQuery_unenveloped]
  rw [show rulesOf .rdfs = RDFS.rdfsRules from rfl] at this
  rw [this]; rfl

theorem acceptClash_of_inconsistent {G q : Graph} {c : Certificate}
    (h : decideEntailment .rdfs G q = .inconsistent c) :
    acceptClash G { c with envelope := none } = .ok () := by
  have := decideEntailment_inconsistent_ok h
  simp only [acceptClash, checkClash_unenveloped]
  rw [show rulesOf .rdfs = RDFS.rdfsRules from rfl] at this
  rw [this]; rfl

theorem acceptAbsence_of_refuted {G q : Graph} {P : Presentation}
    (h : decideEntailment .rdfs G q = .refuted P) :
    acceptAbsence G q none ⟨.rdfs, P, none, []⟩ = .ok () := by
  have := decideEntailment_refuted_ok h
  simp only [acceptAbsence, bne_self_eq_false, Bool.false_eq_true, ite_false, Option.getD_none]
  rw [this]; rfl

/-- The decision graph entails every query when it has no RDFS model. -/
theorem entails_of_inconsistent {G q : Graph} {c : Certificate}
    (h : decideEntailment .rdfs G q = .inconsistent c) (q' : Graph) : G.RDFSEntails q' := by
  obtain ⟨_, hn⟩ := decideEntailment_inconsistent h
  exact fun I hI hg => absurd ⟨I, hI, hg⟩ hn

-- @tg: implements:: [[openspec:policy-decisions#Decisions within the fragment]]
/-- In the fragment of both patterns, the decision is PERMIT, DENY or INCONSISTENT, or NOT
DECIDED because no rule applies. -/
theorem decideAuto_total {G : Graph} {R : Request}
    (hp : Fragment .rdfs G (pattern .permission R)) (hn : Fragment .rdfs G (pattern .prohibition R)) :
    decideAuto G R = .permit ∨ decideAuto G R = .deny ∨ decideAuto G R = .inconsistent ∨
      ∃ rs, decideAuto G R = .notDecided rs ∧ ¬ Applies G .permission R ∧
        ¬ Applies G .prohibition R := by
  unfold decideAuto findEvidence
  cases h1 : decideEntailment .rdfs G (pattern .prohibition R) with
  | inconsistent c =>
    right; right; left
    simp only [decideOn, Option.map_some, acceptClash_of_inconsistent h1, accepted, ite_true]
  | proven c =>
    right; left
    simp only [decideOn, Option.map_some, Option.map_none, acceptCert_of_proven h1, accepted,
      ite_true, Bool.false_eq_true, ite_false]
  | unknown s b => exact absurd h1 (decideEntailment_complete hn s b)
  | refuted P =>
    have habs := acceptAbsence_of_refuted h1
    simp only
    cases h2 : decideEntailment .rdfs G (pattern .permission R) with
    | proven c =>
      left
      simp only [decideOn, Option.map_some, Option.map_none, acceptCert_of_proven h2, habs,
        accepted, Bool.and_self, ite_true, Bool.false_eq_true, ite_false]
    | refuted P' =>
      right; right; right
      exact ⟨_, rfl, decideEntailment_refuted h2, decideEntailment_refuted h1⟩
    | inconsistent c =>
      exact absurd (entails_of_inconsistent h2 _) (decideEntailment_refuted h1)
    | unknown s b => exact absurd h2 (decideEntailment_complete hp s b)

-- @tg: implements:: [[openspec:policy-decisions#Decisions within the fragment]]
/-- In the fragment of both patterns, a request is allowed exactly when it is permitted. -/
theorem allowed_iff_permit {G : Graph} {R : Request}
    (hp : Fragment .rdfs G (pattern .permission R)) (hn : Fragment .rdfs G (pattern .prohibition R)) :
    Allowed G R ↔ decideAuto G R = .permit := by
  refine ⟨fun ha => ?_, decideOn_permit_sound⟩
  rcases decideAuto_total hp hn with h | h | h | ⟨rs, _, hnp, _⟩
  · exact h
  · exact absurd (decideOn_deny_sound h) ha.2
  · exact absurd (fun I hI hg => absurd ⟨I, hI, hg⟩ (decideOn_inconsistent_sound h)) ha.2
  · exact absurd ha.1 hnp

end LeanRDF.Policy
