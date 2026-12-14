import LeanRDF
import LeanRDFCheck.DomainRules
import LeanRDFPolicy.Decide

/-!
# Decisions under domain rules

With domain rules `Ax` (`leanrdf-policy decide --axioms FILE`), a pattern applies when the
decision graph and the rules RDFS-entail it (`AppliesUnder`): a rule such as "a contractor with
an active NDA is an NDA holder" makes a permission whose assignee is `ex:NDAHolder` apply. The
decision function `decideOnUnder` is `decideOn` with every checker run under `rdfsRules ++ Ax`,
and a countermodel accepted only when it satisfies every rule of `Ax`
(`checkCountermodelUnder`). An envelope must bind the same rules (`Envelope.verifyUnder`).

PERMIT, DENY and INCONSISTENT are theorems relative to `Ax` (`decideUnder_permit_sound` and the
rest), and the rules are trusted input: the decision rests on them.
-/

namespace LeanRDF.Policy

open Cert Model

/-- A rule of kind `K` applies under domain rules `Ax`: the decision graph and `Ax` RDFS-entail
its pattern. -/
def AppliesUnder (Ax : List Rule) (G : Graph) (K : Kind) (R : Request) : Prop :=
  G.RDFSEntailsUnder Ax (pattern K R)

/-- The request is allowed under domain rules: a permission applies and no prohibition does. -/
def AllowedUnder (Ax : List Rule) (G : Graph) (R : Request) : Prop :=
  AppliesUnder Ax G .permission R ∧ ¬ AppliesUnder Ax G .prohibition R

/-- With no domain rules, a rule applies under them exactly when it applies. -/
theorem appliesUnder_nil {G : Graph} {K : Kind} {R : Request} :
    AppliesUnder [] G K R ↔ Applies G K R := Graph.rdfsEntailsUnder_nil

/-- The digest an envelope under domain rules binds: `rdfsRules` followed by them. -/
def digestUnder (Ax : List Rule) : String := Check.Regime.rdfs.digestUnder Ax

/-- Check an envelope, when there is one, against the decision graph, a query and the domain
rules. -/
def checkEnvelopeUnder (Ax : List Rule) (G q : Graph) : Option Envelope → Except String Unit
  | none => .ok ()
  | some e => e.verifyUnder G q (digestUnder Ax) "rdfs" Ax

/-- Accept a certificate for a pattern under `rdfsRules ++ Ax`, then its envelope. -/
def acceptCertUnder (Ax : List Rule) (G q : Graph) (c : Certificate) : Except String Unit := do
  checkQuery (RDFS.rdfsRules ++ Ax) G q c
  checkEnvelopeUnder Ax G q c.envelope

/-- Accept a clash certificate under `rdfsRules ++ Ax` and `rdfsClashRules`. -/
def acceptClashUnder (Ax : List Rule) (G : Graph) (c : Certificate) : Except String Unit := do
  checkClash (RDFS.rdfsRules ++ Ax) rdfsClashRules G c
  checkEnvelopeUnder Ax G (Graph.ofList []) c.envelope

/-- Accept a countermodel for a pattern: an `rdfs` countermodel that satisfies every domain rule,
then its envelope. -/
def acceptAbsenceUnder (Ax : List Rule) (G q : Graph) (budget : Option Nat) (m : Countermodel) :
    Except String Unit :=
  if m.regime != .rdfs then .error s!"the countermodel is for {m.regime.name}, not rdfs" else do
    checkCountermodelUnder .rdfs Ax G q m.model (budget.getD (m.model.searchSize q))
    checkEnvelopeUnder Ax G q m.envelope

-- @tg: implements:: [[openspec:domain-rules#Policy decisions under domain rules]]
/-- Decide a request over a decision graph `G` under domain rules `Ax`, with the supplied
evidence. -/
def decideOnUnder (Ax : List Rule) (G : Graph) (R : Request) (ev : Evidence) : Decision :=
  let pp := pattern .permission R
  let pn := pattern .prohibition R
  let clashR := ev.clash.map (acceptClashUnder Ax G)
  let denyR := ev.deny.map (acceptCertUnder Ax G pn)
  let permitR := ev.permit.map (acceptCertUnder Ax G pp)
  let absR := ev.absence.map (acceptAbsenceUnder Ax G pn ev.budget)
  if accepted clashR then .inconsistent
  else if accepted denyR then .deny
  else if accepted permitR && accepted absR then .permit
  else .notDecided ([reasonOf clashWhat false clashR, reasonOf denyWhat false denyR,
    reasonOf permitWhat true permitR, reasonOf absenceWhat true absR].filterMap id)

/-- Decide a request over its decision graph under domain rules. -/
def decideUnder (policies data : Graph) (Ax : List Rule) (R : Request) (ev : Evidence) : Decision :=
  decideOnUnder Ax (decisionGraph policies data R) R ev

/-! ## Soundness -/

theorem acceptCertUnder_ok {Ax : List Rule} {G q : Graph} {c : Certificate}
    (h : acceptCertUnder Ax G q c = .ok ()) : checkQuery (RDFS.rdfsRules ++ Ax) G q c = .ok () := by
  unfold acceptCertUnder at h
  obtain ⟨u, hu⟩ := ok_of_bind h
  cases u; exact hu

theorem acceptClashUnder_ok {Ax : List Rule} {G : Graph} {c : Certificate}
    (h : acceptClashUnder Ax G c = .ok ()) :
    checkClash (RDFS.rdfsRules ++ Ax) rdfsClashRules G c = .ok () := by
  unfold acceptClashUnder at h
  obtain ⟨u, hu⟩ := ok_of_bind h
  cases u; exact hu

theorem acceptAbsenceUnder_ok {Ax : List Rule} {G q : Graph} {b : Option Nat} {m : Countermodel}
    (h : acceptAbsenceUnder Ax G q b m = .ok ()) :
    ∃ budget rb, checkCountermodelUnder .rdfs Ax G q m.model budget rb = .ok () := by
  unfold acceptAbsenceUnder at h
  split at h
  · cases h
  obtain ⟨v, hv⟩ := ok_of_bind h
  cases v; exact ⟨_, _, hv⟩

theorem decideOnUnder_permit {Ax : List Rule} {G : Graph} {R : Request} {ev : Evidence}
    (h : decideOnUnder Ax G R ev = .permit) :
    (∃ c, ev.permit = some c ∧ acceptCertUnder Ax G (pattern .permission R) c = .ok ()) ∧
    (∃ m, ev.absence = some m ∧
      acceptAbsenceUnder Ax G (pattern .prohibition R) ev.budget m = .ok ()) := by
  unfold decideOnUnder at h
  simp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i hp
    rw [Bool.and_eq_true] at hp
    exact ⟨accepted_map hp.1, accepted_map hp.2⟩
  · cases h

theorem decideOnUnder_deny {Ax : List Rule} {G : Graph} {R : Request} {ev : Evidence}
    (h : decideOnUnder Ax G R ev = .deny) :
    ∃ c, ev.deny = some c ∧ acceptCertUnder Ax G (pattern .prohibition R) c = .ok () := by
  unfold decideOnUnder at h
  simp only at h
  split at h
  · cases h
  split at h
  · rename_i hd; exact accepted_map hd
  split at h <;> cases h

theorem decideOnUnder_inconsistent {Ax : List Rule} {G : Graph} {R : Request} {ev : Evidence}
    (h : decideOnUnder Ax G R ev = .inconsistent) :
    ∃ c, ev.clash = some c ∧ acceptClashUnder Ax G c = .ok () := by
  unfold decideOnUnder at h
  simp only at h
  split at h
  · rename_i hc; exact accepted_map hc
  split at h
  · cases h
  split at h <;> cases h

-- @tg: implements:: [[openspec:domain-rules#Policy decisions under domain rules]]
/-- PERMIT under domain rules: the decision graph and the rules RDFS-entail the permission
pattern and not the prohibition pattern. -/
theorem decideOnUnder_permit_sound {Ax : List Rule} {G : Graph} {R : Request} {ev : Evidence}
    (h : decideOnUnder Ax G R ev = .permit) : AllowedUnder Ax G R := by
  obtain ⟨⟨c, _, hc⟩, ⟨m, _, hm⟩⟩ := decideOnUnder_permit h
  obtain ⟨b, rb, hb⟩ := acceptAbsenceUnder_ok hm
  exact ⟨checkQuery_sound_under (acceptCertUnder_ok hc), checkCountermodelUnder_sound_rdfs hb⟩

/-- DENY under domain rules: the decision graph and the rules RDFS-entail the prohibition
pattern. -/
theorem decideOnUnder_deny_sound {Ax : List Rule} {G : Graph} {R : Request} {ev : Evidence}
    (h : decideOnUnder Ax G R ev = .deny) : AppliesUnder Ax G .prohibition R := by
  obtain ⟨c, _, hc⟩ := decideOnUnder_deny h
  exact checkQuery_sound_under (acceptCertUnder_ok hc)

/-- A PERMIT under domain rules is never vacuous: the decision graph has an RDFS model that
satisfies the rules. -/
theorem decideOnUnder_permit_consistent {Ax : List Rule} {G : Graph} {R : Request} {ev : Evidence}
    (h : decideOnUnder Ax G R ev = .permit) :
    ∃ I : DInterp, I.IsRDFS ∧ I.SatisfiesRules Ax ∧ I.Satisfies G := by
  obtain ⟨_, ⟨m, _, hm⟩⟩ := decideOnUnder_permit h
  obtain ⟨b, rb, hb⟩ := acceptAbsenceUnder_ok hm
  exact checkCountermodelUnder_consistent hb

/-- INCONSISTENT under domain rules: no RDFS model of the decision graph satisfies the rules. -/
theorem decideOnUnder_inconsistent_sound {Ax : List Rule} {G : Graph} {R : Request}
    {ev : Evidence} (h : decideOnUnder Ax G R ev = .inconsistent) :
    ¬ ∃ I : DInterp, I.IsRDFS ∧ I.SatisfiesRules Ax ∧ I.Satisfies G := by
  obtain ⟨c, _, hc⟩ := decideOnUnder_inconsistent h
  exact checkClash_sound_rdfs_under (acceptClashUnder_ok hc)

-- @tg: implements:: [[openspec:domain-rules#Policy decisions under domain rules]]
/-- PERMIT under domain rules means the request is allowed over its decision graph and them. -/
theorem decide_permit_sound_under {policies data : Graph} {Ax : List Rule} {R : Request}
    {ev : Evidence} (h : decideUnder policies data Ax R ev = .permit) :
    AllowedUnder Ax (decisionGraph policies data R) R :=
  decideOnUnder_permit_sound h

/-- DENY under domain rules means a prohibition applies over the decision graph and them. -/
theorem decide_deny_sound_under {policies data : Graph} {Ax : List Rule} {R : Request}
    {ev : Evidence} (h : decideUnder policies data Ax R ev = .deny) :
    AppliesUnder Ax (decisionGraph policies data R) .prohibition R :=
  decideOnUnder_deny_sound h

/-- A PERMIT under domain rules is never vacuous. -/
theorem permit_consistent_under {policies data : Graph} {Ax : List Rule} {R : Request}
    {ev : Evidence} (h : decideUnder policies data Ax R ev = .permit) :
    ∃ I : DInterp, I.IsRDFS ∧ I.SatisfiesRules Ax ∧ I.Satisfies (decisionGraph policies data R) :=
  decideOnUnder_permit_consistent h

/-- INCONSISTENT under domain rules means no RDFS model of the decision graph satisfies them. -/
theorem decide_inconsistent_sound_under {policies data : Graph} {Ax : List Rule} {R : Request}
    {ev : Evidence} (h : decideUnder policies data Ax R ev = .inconsistent) :
    ¬ ∃ I : DInterp, I.IsRDFS ∧ I.SatisfiesRules Ax ∧
      I.Satisfies (decisionGraph policies data R) :=
  decideOnUnder_inconsistent_sound h

/-- The theorem a decision under domain rules stands for. -/
def theoremOfUnder : Decision → Option String
  | .permit => some "decide_permit_sound_under"
  | .deny => some "decide_deny_sound_under"
  | .inconsistent => some "decide_inconsistent_sound_under"
  | .notDecided _ => none

end LeanRDF.Policy
