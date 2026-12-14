import LeanRDF
import LeanRDFPolicy.Pattern

/-!
# The decision function

`decide policies data R ev` decides a request over its decision graph `G` with the supplied
evidence, running only the verified checkers:
- `inconsistent` when a clash certificate is accepted on `G` (`checkClash`);
- otherwise `deny` when a certificate for the prohibition pattern is accepted (`checkQuery`);
- otherwise `permit` when a certificate for the permission pattern and a countermodel for the
  prohibition pattern are accepted (`checkQuery`, `checkCountermodel`);
- otherwise `notDecided`, with the reason for every missing or rejected piece of evidence.

Prohibition overrides permission. A piece of evidence with an envelope is accepted only when the
envelope names `G`, the pattern, `rdfsRules` and `rdfs`. The theorems: `decide_permit_sound`,
`decide_deny_sound`, `permit_consistent` and `decide_inconsistent_sound`.
-/

namespace LeanRDF.Policy

open Cert Model

/-- The evidence of a decision, as finders supply it. -/
structure Evidence where
  permit : Option Certificate := none
  absence : Option Countermodel := none
  deny : Option Certificate := none
  clash : Option Certificate := none
  /-- The step budget of the countermodel's query search; by default the number of its
  assignments, which the pruned search rarely visits. -/
  budget : Option Nat := none
  deriving Inhabited

/-- Why a request is not decided. -/
inductive Reason where
  | missing (what : String)
  | rejected (what : String) (why : String)
  deriving DecidableEq, Repr, Inhabited

def Reason.text : Reason → String
  | .missing w => s!"no {w}"
  | .rejected w e => s!"the {w} was rejected: {e}"

def Reason.isRejected : Reason → Bool
  | .rejected _ _ => true
  | .missing _ => false

/-- The outcome of a decision. -/
inductive Decision where
  | permit
  | deny
  | inconsistent
  | notDecided (reasons : List Reason)
  deriving DecidableEq, Repr, Inhabited

def Decision.name : Decision → String
  | .permit => "permit" | .deny => "deny" | .inconsistent => "inconsistent"
  | .notDecided _ => "notDecided"

/-- Check an envelope, when there is one, against the decision graph and a query. -/
def checkEnvelope (G q : Graph) : Option Envelope → Except String Unit
  | none => .ok ()
  | some e => e.verify G q RDFS.rdfsRules "rdfs"

/-- Accept a certificate for a pattern: the checker under `rdfsRules`, then its envelope. -/
def acceptCert (G q : Graph) (c : Certificate) : Except String Unit := do
  checkQuery RDFS.rdfsRules G q c
  checkEnvelope G q c.envelope

/-- Accept a clash certificate: the clash checker under `rdfsRules` and `rdfsClashRules`. -/
def acceptClash (G : Graph) (c : Certificate) : Except String Unit := do
  checkClash RDFS.rdfsRules rdfsClashRules G c
  checkEnvelope G (Graph.ofList []) c.envelope

/-- Accept a countermodel for a pattern: an `rdfs` countermodel, the model checker, then its
envelope. -/
def acceptAbsence (G q : Graph) (budget : Option Nat) (m : Countermodel) : Except String Unit :=
  if m.regime != .rdfs then .error s!"the countermodel is for {m.regime.name}, not rdfs" else do
    checkCountermodel .rdfs G q m.model (budget.getD (m.model.searchSize q))
    checkEnvelope G q m.envelope

/-- A supplied piece of evidence was accepted. -/
def accepted : Option (Except String Unit) → Bool
  | some (.ok ()) => true
  | _ => false

/-- The reason a piece of evidence gives, if it is missing or rejected. -/
def reasonOf (what : String) (needed : Bool) : Option (Except String Unit) → Option Reason
  | none => if needed then some (.missing what) else none
  | some (.ok ()) => none
  | some (.error e) => some (.rejected what e)

def permitWhat : String := "certificate for the permission pattern"
def absenceWhat : String := "countermodel for the prohibition pattern"
def denyWhat : String := "certificate for the prohibition pattern"
def clashWhat : String := "clash certificate"

-- @tg: implements:: [[openspec:policy-decisions#Decision function]]
-- @tg: implements:: [[openspec:policy-decisions#Evidence envelopes]]
/-- Decide a request over a decision graph `G` with the supplied evidence. -/
def decideOn (G : Graph) (R : Request) (ev : Evidence) : Decision :=
  let pp := pattern .permission R
  let pn := pattern .prohibition R
  let clashR := ev.clash.map (acceptClash G)
  let denyR := ev.deny.map (acceptCert G pn)
  let permitR := ev.permit.map (acceptCert G pp)
  let absR := ev.absence.map (acceptAbsence G pn ev.budget)
  if accepted clashR then .inconsistent
  else if accepted denyR then .deny
  else if accepted permitR && accepted absR then .permit
  else .notDecided ([reasonOf clashWhat false clashR, reasonOf denyWhat false denyR,
    reasonOf permitWhat true permitR, reasonOf absenceWhat true absR].filterMap id)

/-- Decide a request over its decision graph. -/
def decide (policies data : Graph) (R : Request) (ev : Evidence) : Decision :=
  decideOn (decisionGraph policies data R) R ev

/-! ## Soundness -/

theorem ok_of_bind {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a := by
  cases x with
  | error e => simp only [bind, Except.bind] at h; cases h
  | ok a => exact ⟨a, rfl⟩

theorem acceptCert_ok {G q : Graph} {c : Certificate} (h : acceptCert G q c = .ok ()) :
    checkQuery RDFS.rdfsRules G q c = .ok () := by
  unfold acceptCert at h
  obtain ⟨u, hu⟩ := ok_of_bind h
  cases u; exact hu

theorem acceptClash_ok {G : Graph} {c : Certificate} (h : acceptClash G c = .ok ()) :
    checkClash RDFS.rdfsRules rdfsClashRules G c = .ok () := by
  unfold acceptClash at h
  obtain ⟨u, hu⟩ := ok_of_bind h
  cases u; exact hu

theorem acceptAbsence_ok {G q : Graph} {b : Option Nat} {m : Countermodel}
    (h : acceptAbsence G q b m = .ok ()) :
    ∃ budget, checkCountermodel .rdfs G q m.model budget = .ok () := by
  unfold acceptAbsence at h
  split at h
  · cases h
  obtain ⟨v, hv⟩ := ok_of_bind h
  cases v; exact ⟨_, hv⟩

theorem accepted_map {α : Type} {o : Option α} {f : α → Except String Unit}
    (h : accepted (o.map f) = true) : ∃ a, o = some a ∧ f a = .ok () := by
  cases o with
  | none => cases h
  | some a =>
    refine ⟨a, rfl, ?_⟩
    cases hf : f a with
    | error e => simp only [Option.map_some, hf, accepted] at h; cases h
    | ok u => cases u; rfl

/-- The parts of a permit: an accepted permission certificate and an accepted countermodel. -/
theorem decideOn_permit {G : Graph} {R : Request} {ev : Evidence} (h : decideOn G R ev = .permit) :
    (∃ c, ev.permit = some c ∧ acceptCert G (pattern .permission R) c = .ok ()) ∧
    (∃ m, ev.absence = some m ∧ acceptAbsence G (pattern .prohibition R) ev.budget m = .ok ()) := by
  unfold decideOn at h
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

theorem decideOn_deny {G : Graph} {R : Request} {ev : Evidence} (h : decideOn G R ev = .deny) :
    ∃ c, ev.deny = some c ∧ acceptCert G (pattern .prohibition R) c = .ok () := by
  unfold decideOn at h
  simp only at h
  split at h
  · cases h
  split at h
  · rename_i hd; exact accepted_map hd
  split at h <;> cases h

theorem decideOn_inconsistent {G : Graph} {R : Request} {ev : Evidence}
    (h : decideOn G R ev = .inconsistent) :
    ∃ c, ev.clash = some c ∧ acceptClash G c = .ok () := by
  unfold decideOn at h
  simp only at h
  split at h
  · rename_i hc; exact accepted_map hc
  split at h
  · cases h
  split at h <;> cases h

-- @tg: implements:: [[openspec:policy-decisions#Decision soundness]]
/-- PERMIT: the decision graph RDFS-entails the permission pattern and not the prohibition
pattern. -/
theorem decideOn_permit_sound {G : Graph} {R : Request} {ev : Evidence}
    (h : decideOn G R ev = .permit) : Allowed G R := by
  obtain ⟨⟨c, _, hc⟩, ⟨m, _, hm⟩⟩ := decideOn_permit h
  obtain ⟨b, hb⟩ := acceptAbsence_ok hm
  exact ⟨checkQuery_sound (acceptCert_ok hc), checkCountermodel_sound_rdfs hb⟩

/-- DENY: the decision graph RDFS-entails the prohibition pattern. -/
theorem decideOn_deny_sound {G : Graph} {R : Request} {ev : Evidence}
    (h : decideOn G R ev = .deny) : Applies G .prohibition R := by
  obtain ⟨c, _, hc⟩ := decideOn_deny h
  exact checkQuery_sound (acceptCert_ok hc)

/-- A PERMIT is never vacuous: the decision graph has an RDFS model. -/
theorem decideOn_permit_consistent {G : Graph} {R : Request} {ev : Evidence}
    (h : decideOn G R ev = .permit) : ∃ I : DInterp, I.IsRDFS ∧ I.Satisfies G := by
  obtain ⟨_, ⟨m, _, hm⟩⟩ := decideOn_permit h
  obtain ⟨b, hb⟩ := acceptAbsence_ok hm
  exact checkCountermodel_consistent hb

/-- INCONSISTENT: the decision graph has no RDFS model. -/
theorem decideOn_inconsistent_sound {G : Graph} {R : Request} {ev : Evidence}
    (h : decideOn G R ev = .inconsistent) : ¬ ∃ I : DInterp, I.IsRDFS ∧ I.Satisfies G := by
  obtain ⟨c, _, hc⟩ := decideOn_inconsistent h
  exact checkClash_sound_rdfs (acceptClash_ok hc)

-- @tg: implements:: [[openspec:policy-decisions#Decision soundness]]
/-- PERMIT means the request is allowed over its decision graph. -/
theorem decide_permit_sound {policies data : Graph} {R : Request} {ev : Evidence}
    (h : decide policies data R ev = .permit) : Allowed (decisionGraph policies data R) R :=
  decideOn_permit_sound h

/-- DENY means a prohibition applies over the decision graph. -/
theorem decide_deny_sound {policies data : Graph} {R : Request} {ev : Evidence}
    (h : decide policies data R ev = .deny) :
    Applies (decisionGraph policies data R) .prohibition R :=
  decideOn_deny_sound h

/-- A PERMIT is never vacuous: the decision graph has an RDFS model. -/
theorem permit_consistent {policies data : Graph} {R : Request} {ev : Evidence}
    (h : decide policies data R ev = .permit) :
    ∃ I : DInterp, I.IsRDFS ∧ I.Satisfies (decisionGraph policies data R) :=
  decideOn_permit_consistent h

/-- INCONSISTENT means the decision graph has no RDFS model. -/
theorem decide_inconsistent_sound {policies data : Graph} {R : Request} {ev : Evidence}
    (h : decide policies data R ev = .inconsistent) :
    ¬ ∃ I : DInterp, I.IsRDFS ∧ I.Satisfies (decisionGraph policies data R) :=
  decideOn_inconsistent_sound h

end LeanRDF.Policy
