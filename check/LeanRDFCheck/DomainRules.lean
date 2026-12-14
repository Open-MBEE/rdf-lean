import LeanRDFCheck.Regime

/-!
# Regimes under domain rules

`leanrdf-check --axioms FILE` checks a certificate under a regime extended by domain rules `R`:
`checkRegimeUnder r R` runs the unchanged checker against the regime's rule list followed by `R`,
and `checkRegimeUnder_sound` proves `r.EntailsUnder R g q`: every interpretation of the regime that
satisfies every rule of `R` and the data satisfies the query, `g ∪ R ⊨ q`. The rules of `R` are
trusted input. With `R = []` the check is `checkRegime` (`checkRegimeUnder_nil`) and the
entailment the regime's (`Regime.entailsUnder_nil`).
-/

namespace LeanRDF.Graph

/-- OWL entailment under domain rules `R`. -/
def OWLEntailsUnder (R : List Rule) (g h : Graph) : Prop :=
  ∀ I : DInterp, I.IsOWL → I.SatisfiesRules R → I.Satisfies g → I.Satisfies h

end LeanRDF.Graph

namespace LeanRDF

open Owl

/-- Soundness for graph queries under the OWL rule list of the data and domain rules. -/
theorem Derives.owlFor_sound_graph_under {R : List Rule} {g q : Graph} (μ : BlankNode → Term)
    (h : ∀ t ∈ q, Derives (owlRulesFor g ++ R) g (t.instantiate μ)) : g.OWLEntailsUnder R q :=
  fun I hI hR hg => Derives.satisfies_graph (rulesUnder_sound (owlRulesFor_sound g)) μ h
    I.toSimpleInterp ⟨hI.toCore, hR⟩ (fun _ hx => hI.1.1.IP_IR hx) hg

/-- Soundness for graph queries under the EL rule list of the data and domain rules. -/
theorem Derives.elFor_sound_graph_under {R : List Rule} {g q : Graph} (μ : BlankNode → Term)
    (h : ∀ t ∈ q, Derives (owlELRulesFor g ++ R) g (t.instantiate μ)) : g.OWLEntailsUnder R q :=
  fun I hI hR hg => Derives.satisfies_graph (rulesUnder_sound (owlELRulesFor_sound g)) μ h
    I.toSimpleInterp ⟨hI.toCore, hR⟩ (fun _ hx => hI.1.1.IP_IR hx) hg

/-- An accepted clash certificate under the OWL rule lists of the data and domain rules proves
that no OWL interpretation satisfying the rules satisfies the data. -/
theorem Cert.checkClash_sound_owlFor_under {R : List Rule} {g : Graph} {c : Cert.Certificate}
    (h : Cert.checkClash (owlRulesFor g ++ R) (owlClashRulesFor g) g c = .ok ()) :
    ¬ ∃ I : DInterp, I.IsOWL ∧ I.SatisfiesRules R ∧ I.Satisfies g := by
  rintro ⟨I, hI, hR, hg⟩
  exact Cert.checkClash_unsat (C := fun I => OWLCore I ∧ I.SatisfiesRules R)
    (rulesUnder_sound (owlRulesFor_sound g))
    (fun r hr => (owlClashRulesFor_sound g r hr).mono fun _ h => h.1) h ⟨hI.toCore, hR⟩ hg

/-- An accepted clash certificate under the EL rule lists of the data and domain rules proves
that no OWL interpretation satisfying the rules satisfies the data. -/
theorem Cert.checkClash_sound_elFor_under {R : List Rule} {g : Graph} {c : Cert.Certificate}
    (h : Cert.checkClash (owlELRulesFor g ++ R) (owlClashRulesFor g) g c = .ok ()) :
    ¬ ∃ I : DInterp, I.IsOWL ∧ I.SatisfiesRules R ∧ I.Satisfies g := by
  rintro ⟨I, hI, hR, hg⟩
  exact Cert.checkClash_unsat (C := fun I => OWLCore I ∧ I.SatisfiesRules R)
    (rulesUnder_sound (owlELRulesFor_sound g))
    (fun r hr => (owlClashRulesFor_sound g r hr).mono fun _ h => h.1) h ⟨hI.toCore, hR⟩ hg

end LeanRDF

namespace LeanRDF.Check

open Cert

namespace Regime

-- @tg: implements:: [[openspec:domain-rules#Entailment under domain rules]]
/-- The entailment an accepted certificate under domain rules `R` proves. -/
def EntailsUnder : Regime → List Rule → Graph → Graph → Prop
  | .simple, R, g, q => g.SimpleEntailsUnder R q
  | .rdf, R, g, q => g.RDFEntailsUnder R q
  | .rdfs, R, g, q => g.RDFSEntailsUnder R q
  | .owl, R, g, q => g.OWLEntailsUnder R q
  | .el, R, g, q => g.OWLEntailsUnder R q

-- @tg: implements:: [[openspec:domain-rules#No axioms is the regime]]
/-- With no domain rules, entailment under them is the regime's entailment. -/
theorem entailsUnder_nil {r : Regime} {g q : Graph} : r.EntailsUnder [] g q ↔ r.Entails g q := by
  cases r with
  | simple => exact Graph.simpleEntailsUnder_nil
  | rdf => exact Graph.rdfEntailsUnder_nil
  | rdfs => exact Graph.rdfsEntailsUnder_nil
  | owl | el =>
    exact ⟨fun e I hI => e I hI I.satisfiesRules_nil, fun e I hI _ => e I hI⟩

-- @tg: implements:: [[openspec:domain-rules#Axioms in the envelope]]
/-- The digest of a regime's rule system extended by domain rules `R`: its static rules, then
`R`, then its templates and caps. With `R = []` it is `Regime.digest`. -/
def digestUnder (r : Regime) (R : List Rule) : String :=
  rulesDigestUnder r.rules r.templates r.caps R

theorem digestUnder_nil (r : Regime) : r.digestUnder [] = r.digest := rulesDigestUnder_nil _ _ _

/-- The theorem an accepted certificate under domain rules stands for. -/
def theoremNameUnder : Regime → String
  | .simple => "checkQuery_sound_simple_under"
  | .rdf => "checkQuery_sound_rdf_under"
  | .rdfs => "checkQuery_sound_under"
  | .owl => "Derives.owlFor_sound_graph_under"
  | .el => "Derives.elFor_sound_graph_under"

/-- The theorem an accepted clash certificate under domain rules stands for. -/
def clashTheoremNameUnder : Regime → String
  | .rdfs => "checkClash_sound_rdfs_under"
  | .owl => "checkClash_sound_owlFor_under"
  | .el => "checkClash_sound_elFor_under"
  | .simple | .rdf => ""

/-- What an accepted clash certificate under domain rules proves. -/
def InconsistentUnder : Regime → List Rule → Graph → Prop
  | .rdfs, R, g => ¬ ∃ I : DInterp, I.IsRDFS ∧ I.SatisfiesRules R ∧ I.Satisfies g
  | .owl, R, g | .el, R, g => ¬ ∃ I : DInterp, I.IsOWL ∧ I.SatisfiesRules R ∧ I.Satisfies g
  | .simple, _, _ | .rdf, _, _ => True

end Regime

-- @tg: implements:: [[openspec:domain-rules#Checking under domain rules]]
/-- Check a certificate for `q` over `g` under a regime extended by domain rules `R`. -/
def checkRegimeUnder (r : Regime) (R : List Rule) (g q : Graph) (c : Certificate) :
    Except String Unit :=
  match r with
  | .simple =>
    if queryWellFormed q then checkQuery (r.rules ++ R) g q c
    else .error "the query is not well-formed RDF, which simple entailment requires"
  | _ => checkQuery (r.rulesFor g ++ R) g q c

-- @tg: implements:: [[openspec:domain-rules#Checking under domain rules]]
/-- Soundness under domain rules: an accepted certificate proves the regime's entailment of the
query under `R`. -/
theorem checkRegimeUnder_sound {r : Regime} {R : List Rule} {g q : Graph} {c : Certificate}
    (h : checkRegimeUnder r R g q c = .ok ()) : r.EntailsUnder R g q := by
  cases r with
  | simple =>
    simp only [checkRegimeUnder] at h
    split at h
    · rename_i hwf
      exact checkQuery_sound_simple_under (queryWellFormed_spec hwf) h
    · cases h
  | rdf => exact checkQuery_sound_rdf_under h
  | rdfs => exact checkQuery_sound_under h
  | owl => exact Derives.owlFor_sound_graph_under c.mu (checkQuery_derives h)
  | el => exact Derives.elFor_sound_graph_under c.mu (checkQuery_derives h)

-- @tg: implements:: [[openspec:domain-rules#No axioms is the regime]]
/-- With no domain rules, the check under them is `checkRegime`. -/
theorem checkRegimeUnder_nil (r : Regime) (g q : Graph) (c : Certificate) :
    checkRegimeUnder r [] g q c = checkRegime r g q c := by
  cases r <;> simp [checkRegimeUnder, checkRegime, Regime.rulesFor]

/-- Check a clash certificate under a regime extended by domain rules `R`. -/
def checkRegimeClashUnder (r : Regime) (R : List Rule) (g : Graph) (c : Certificate) :
    Except String Unit :=
  match r with
  | .rdfs => checkClash (RDFS.rdfsRules ++ R) rdfsClashRules g c
  | .owl => checkClash (Owl.owlRulesFor g ++ R) (Owl.owlClashRulesFor g) g c
  | .el => checkClash (Owl.owlELRulesFor g ++ R) (Owl.owlClashRulesFor g) g c
  | .simple | .rdf => .error s!"clash certificates are checked under rdfs, owl or el, not {r.name}"

-- @tg: implements:: [[openspec:domain-rules#Clash certificates under domain rules]]
/-- Soundness: an accepted clash certificate under domain rules proves that the data has no
model of the regime that satisfies them. -/
theorem checkRegimeClashUnder_sound {r : Regime} {R : List Rule} {g : Graph} {c : Certificate}
    (h : checkRegimeClashUnder r R g c = .ok ()) : r.InconsistentUnder R g := by
  cases r with
  | rdfs => exact checkClash_sound_rdfs_under h
  | owl => exact checkClash_sound_owlFor_under h
  | el => exact checkClash_sound_elFor_under h
  | simple => trivial
  | rdf => trivial

/-- `checkRegimeUnder` as a Boolean, for `native_decide` in tests. -/
def checkRegimeUnderB (r : Regime) (R : List Rule) (g q : Graph) (c : Certificate) : Bool :=
  (checkRegimeUnder r R g q c).toBool

theorem checkRegimeUnderB_sound {r : Regime} {R : List Rule} {g q : Graph} {c : Certificate}
    (h : checkRegimeUnderB r R g q c = true) : r.EntailsUnder R g q := by
  apply checkRegimeUnder_sound
  unfold checkRegimeUnderB at h
  cases hc : checkRegimeUnder r R g q c with
  | ok u => rfl
  | error e => rw [hc] at h; simp [Except.toBool] at h

/-- The theorem an accepted countermodel under domain rules stands for. -/
def Regime.countermodelTheoremNameUnder (r : Regime) : Option String :=
  r.countermodel?.map (·.theoremNameUnder)

end LeanRDF.Check
