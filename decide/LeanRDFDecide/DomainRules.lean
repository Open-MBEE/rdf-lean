import LeanRDFDecide.Decide
import LeanRDF.Model.DomainRules
import LeanRDF.Cert.DomainRules

/-!
# Deciding under domain rules

`decideUnderWithin lim r R g q` decides `g ∪ R ⊨ q` for domain rules `R`: the saturation of
`saturate` is generic in its rule list, so it runs over the regime's rules followed by `R`, and
the certificate it builds names rules of both. Every piece of evidence goes through its checker
before it is returned, as in `decideWithin`:
- PROVEN: `checkQuery (rulesOf r ++ R)`, so `checkQuery_sound_under` and its variants;
- INCONSISTENT: `checkClash (rulesOf r ++ R) rdfsClashRules`;
- REFUTED: the canonical presentation of the closure under the regime and `R`, accepted by
  `checkCountermodelUnder`, which checks the regime and every rule of `R` over the sorts.

There is no completeness theorem under domain rules: a rule `R` the countermodel check cannot
confirm (it ignores guards) gives UNKNOWN, never a wrong REFUTED.
-/

namespace LeanRDF.Decide

open Cert Model

/-- The rule list of a regime extended by domain rules. -/
def rulesUnder (r : CRegime) (R : List Rule) : List Rule := rulesOf r ++ R

/-- Entailment under a regime and domain rules. -/
def EntailsUnder : CRegime → List Rule → Graph → Graph → Prop
  | .simple, R, g, q => g.SimpleEntailsUnder R q
  | .rdf, R, g, q => g.RDFEntailsUnder R q
  | .rdfs, R, g, q => g.RDFSEntailsUnder R q

/-- No interpretation of the regime that satisfies the domain rules satisfies the data. -/
def InconsistentUnder : CRegime → List Rule → Graph → Prop
  | .simple, _, _ => False
  | .rdf, R, g => ¬ ∃ I : DInterp, I.IsRDF ∧ I.SatisfiesRules R ∧ I.Satisfies g
  | .rdfs, R, g => ¬ ∃ I : DInterp, I.IsRDFS ∧ I.SatisfiesRules R ∧ I.Satisfies g

/-- The RDF regime under domain rules: an accepted clash certificate proves that no RDF
interpretation satisfying the rules satisfies the graph. -/
theorem checkClash_sound_rdf_under {R : List Rule} {g : Graph} {c : Certificate}
    (h : checkClash (RDFS.rdfRules ++ R) rdfsClashRules g c = .ok ()) :
    ¬ ∃ I : DInterp, I.IsRDF ∧ I.SatisfiesRules R ∧ I.Satisfies g := by
  rintro ⟨I, hI, hR, hg⟩
  exact checkClash_unsat (C := fun I => RDFClashCore I ∧ I.SatisfiesRules R)
    (rulesUnder_sound fun r hr => (rdfRules_sound r hr).mono fun _ h => h.1)
    (fun r hr => (rdfClashRules_sound r hr).mono fun _ h => h.1) h
    ⟨⟨hI.toRDFCore, I.isWellTyped⟩, hR⟩ hg

/-- The clash step under domain rules. -/
def clashStepUnder (r : CRegime) (R : List Rule) (g : Graph) (T : Trace) :
    Except String Certificate :=
  if r = .simple then .error "no clash rule" else
  match findClash T.concl with
  | none => .error "no clash"
  | some i =>
    let c := certifyClashP (rulesUnder r R) g T i
    match checkClash (rulesUnder r R) rdfsClashRules g c with
    | .ok () => .ok c
    | .error e => .error s!"the clash certificate was rejected: {e}"

/-- The query step under domain rules. -/
def queryStepUnder (r : CRegime) (R : List Rule) (g q : Graph) (T : Trace) :
    Except String Certificate :=
  match findInstance T.concl q with
  | none => .error "the query has no instance in the closure"
  | some σ =>
    let c := certifyQueryP (rulesUnder r R) g T q σ
    if r = .simple ∧ queryWellFormed q = false then
      .error "a query triple is not well-formed"
    else
      match checkQuery (rulesUnder r R) g q c with
      | .ok () => .ok c
      | .error e => .error s!"the query certificate was rejected: {e}"

/-- The closure of the data and the seeds under the regime and the domain rules. -/
def modelClosureUnder (r : CRegime) (R : List Rule) (g q : Graph) : List Triple :=
  (saturate (rulesUnder r R) (g ∪ Graph.ofList (seeds r q))).concl.toList

/-- The model step under domain rules: the first candidate that `checkCountermodelUnder`
accepts. -/
def modelStepUnder (lim : Option Nat) (r : CRegime) (R : List Rule) (g q : Graph)
    (P P' : Presentation) : Except String Presentation :=
  let rb := lim.getD 1000000
  match checkCountermodelUnder r R g q P (P.searchSize q) rb with
  | .ok () => .ok P
  | .error e =>
    if Limits.over lim (P'.searchSize q) then
      .error s!"the candidate countermodel was rejected: {e}"
    else
    match checkCountermodelUnder r R g q P' (P'.searchSize q) rb with
    | .ok () => .ok P'
    | .error _ => .error s!"the candidate countermodel was rejected: {e}"

-- @tg: implements:: [[openspec:domain-rules#Deciding under domain rules]]
/-- Decide `g ∪ R ⊨ q` under a regime within resource limits, with checked evidence. -/
def decideUnderWithin (lim : Limits) (r : CRegime) (R : List Rule) (g q : Graph) : Outcome :=
  let T := saturate (rulesUnder r R) g
  if Limits.over lim.maxTriples T.concl.size then
    .unknown s!"the closure has {T.concl.size} triples" true
  else
  match clashStepUnder r R g T with
  | .ok c => .inconsistent c
  | .error _ =>
    match queryStepUnder r R g q T with
    | .ok c => .proven c
    | .error e₁ =>
      let C := modelClosureUnder r R g q
      let P := cand C
      if Limits.over lim.maxAssignments (P.searchSize q) then
        .unknown s!"{e₁}, and the model check needs {P.searchSize q} assignments" true
      else
      match modelStepUnder lim.maxAssignments r R g q P (Canonical.build C) with
      | .ok P => .refuted P
      | .error e₂ => .unknown s!"{e₁}; {e₂}"

/-! ## Soundness -/

theorem clashStepUnder_ok {r : CRegime} {R : List Rule} {g : Graph} {T : Trace} {c : Certificate}
    (h : clashStepUnder r R g T = .ok c) :
    r ≠ .simple ∧ checkClash (rulesUnder r R) rdfsClashRules g c = .ok () := by
  unfold clashStepUnder at h
  split at h
  · cases h
  rename_i hr
  split at h
  · cases h
  simp only at h
  split at h
  · rename_i hc; cases h; exact ⟨hr, hc⟩
  · cases h

theorem queryStepUnder_ok {r : CRegime} {R : List Rule} {g q : Graph} {T : Trace} {c : Certificate}
    (h : queryStepUnder r R g q T = .ok c) :
    (r = .simple → queryWellFormed q = true) ∧ checkQuery (rulesUnder r R) g q c = .ok () := by
  unfold queryStepUnder at h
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

theorem modelStepUnder_ok {lim : Option Nat} {r : CRegime} {R : List Rule} {g q : Graph}
    {P P₁ P₂ : Presentation} (h : modelStepUnder lim r R g q P₁ P₂ = .ok P) :
    ∃ budget rb, checkCountermodelUnder r R g q P budget rb = .ok () := by
  unfold modelStepUnder at h
  simp only at h
  split at h
  · rename_i hc; cases h; exact ⟨_, _, hc⟩
  · split at h
    · cases h
    · split at h
      · rename_i hc; cases h; exact ⟨_, _, hc⟩
      · cases h

-- @tg: implements:: [[openspec:domain-rules#Deciding under domain rules]]
/-- PROVEN under domain rules means entailment under them. -/
theorem decideUnderWithin_proven {lim : Limits} {r : CRegime} {R : List Rule} {g q : Graph}
    {c : Certificate} (h : decideUnderWithin lim r R g q = .proven c) : EntailsUnder r R g q := by
  unfold decideUnderWithin at h
  simp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i hq
    cases h
    obtain ⟨hwf, hc⟩ := queryStepUnder_ok hq
    cases r with
    | simple => exact checkQuery_sound_simple_under (queryWellFormed_iff (hwf rfl)) hc
    | rdf => exact checkQuery_sound_rdf_under hc
    | rdfs => exact checkQuery_sound_under hc
  · split at h
    · cases h
    · split at h <;> cases h

/-- REFUTED under domain rules means non-entailment under them. -/
theorem decideUnderWithin_refuted {lim : Limits} {r : CRegime} {R : List Rule} {g q : Graph}
    {P : Presentation} (h : decideUnderWithin lim r R g q = .refuted P) :
    ¬ EntailsUnder r R g q := by
  unfold decideUnderWithin at h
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
    obtain ⟨b, rb, hc⟩ := modelStepUnder_ok hm
    cases r with
    | simple => exact checkCountermodelUnder_sound_simple hc
    | rdf => exact checkCountermodelUnder_sound_rdf hc
    | rdfs => exact checkCountermodelUnder_sound_rdfs hc
  · cases h

/-- INCONSISTENT under domain rules means the regime has no model of the data that satisfies
them. -/
theorem decideUnderWithin_inconsistent {lim : Limits} {r : CRegime} {R : List Rule} {g q : Graph}
    {c : Certificate} (h : decideUnderWithin lim r R g q = .inconsistent c) :
    InconsistentUnder r R g := by
  unfold decideUnderWithin at h
  simp only at h
  split at h
  · cases h
  split at h
  · rename_i hc
    cases h
    obtain ⟨hr, hcc⟩ := clashStepUnder_ok hc
    cases r with
    | simple => exact absurd rfl hr
    | rdf => exact checkClash_sound_rdf_under hcc
    | rdfs => exact checkClash_sound_rdfs_under hcc
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h <;> cases h

/-- Decide `g ∪ R ⊨ q` with no resource limits. -/
def decideUnder (r : CRegime) (R : List Rule) (g q : Graph) : Outcome :=
  decideUnderWithin {} r R g q

end LeanRDF.Decide
