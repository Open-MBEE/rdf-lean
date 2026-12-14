module
public import LeanRDF.Cert.Clash
public import LeanRDF.Entailment.DomainRules

@[expose] public section

/-!
# Checking certificates under domain rules

A certificate under domain rules `R` is checked by the unchanged checker against the rule list
of the regime followed by `R`; a node may name a rule of `R`. Its acceptance proves entailment
under `R` (`checkQuery_sound_under` and the regime variants), and an accepted clash certificate
proves that no interpretation of the regime satisfying `R` satisfies the data
(`checkClash_sound_rdfs_under`). The rules of `R` are sound by assumption: that is the meaning
of entailment under them. With `R = []` the checks are the checks of the regimes
(`checkQuery_under_nil`), and the theorems their theorems.
-/

namespace LeanRDF.Cert

-- @tg: implements:: [[openspec:domain-rules#Checking under domain rules]]
/-- Soundness under domain rules, RDFS: a certificate accepted for `q` under `rdfsRules ++ R`
proves that `g` RDFS-entails `q` under `R`. -/
theorem checkQuery_sound_under {R : List Rule} {g q : Graph} {c : Certificate}
    (h : checkQuery (RDFS.rdfsRules ++ R) g q c = .ok ()) : g.RDFSEntailsUnder R q :=
  fun I hI hR hg => Derives.satisfies_graph (rulesUnder_sound rdfsRules_sound) c.mu
    (checkQuery_derives h) I.toSimpleInterp ⟨hI.toCore, hR⟩ (fun _ hx => hI.1.IP_IR hx) hg

-- @tg: implements:: [[openspec:domain-rules#Checking under domain rules]]
/-- Soundness under domain rules, RDF: a certificate accepted for `q` under `rdfRules ++ R`
proves that `g` RDF-entails `q` under `R`. -/
theorem checkQuery_sound_rdf_under {R : List Rule} {g q : Graph} {c : Certificate}
    (h : checkQuery (RDFS.rdfRules ++ R) g q c = .ok ()) : g.RDFEntailsUnder R q :=
  fun I hI hR hg => Derives.satisfies_graph (rulesUnder_sound rdfRules_sound) c.mu
    (checkQuery_derives h) I.toSimpleInterp ⟨hI.toRDFCore, hR⟩
    (fun _ hx => RDFConditions.IP_IR hI hx) hg

-- @tg: implements:: [[openspec:domain-rules#Checking under domain rules]]
/-- Soundness under domain rules, simple: a certificate accepted for a well-formed `q` under
`simpleRules ++ R` proves that `g` simply entails `q` under `R`. Its nodes are facts of `g` and
instances of rules of `R`. -/
theorem checkQuery_sound_simple_under {R : List Rule} {g q : Graph} {c : Certificate}
    (hq : ∀ t ∈ q, t.WellFormed) (h : checkQuery (RDFS.simpleRules ++ R) g q c = .ok ()) :
    g.SimpleEntailsUnder R q :=
  fun I hR hg => Derives.satisfies_graph_wf
    (rulesUnder_sound (C := fun _ => True) (fun _ hr => absurd hr List.not_mem_nil)) c.mu hq
    (checkQuery_derives h) I ⟨trivial, hR⟩ hg

-- @tg: implements:: [[openspec:domain-rules#Clash certificates under domain rules]]
/-- An accepted clash certificate under `rdfsRules ++ R` and `rdfsClashRules` proves that no
RDFS interpretation that satisfies `R` satisfies the graph. -/
theorem checkClash_sound_rdfs_under {R : List Rule} {g : Graph} {c : Certificate}
    (h : checkClash (RDFS.rdfsRules ++ R) rdfsClashRules g c = .ok ()) :
    ¬ ∃ I : DInterp, I.IsRDFS ∧ I.SatisfiesRules R ∧ I.Satisfies g := by
  rintro ⟨I, hI, hR, hg⟩
  exact checkClash_unsat (C := fun I => RDFSClashCore I ∧ I.SatisfiesRules R)
    (rulesUnder_sound fun r hr => (rdfsRules_sound r hr).mono fun _ h => h.1)
    (fun r hr => (rdfsClashRules_sound r hr).mono fun _ h => h.1) h ⟨hI.toClashCore, hR⟩ hg

-- @tg: implements:: [[openspec:domain-rules#No axioms is the regime]]
/-- With no domain rules, the check under them is the check of the regime. -/
theorem checkQuery_under_nil (rules : List Rule) (g q : Graph) (c : Certificate) :
    checkQuery (rules ++ []) g q c = checkQuery rules g q c := by
  rw [List.append_nil]

/-- With no domain rules, the clash check under them is the clash check of the regime. -/
theorem checkClash_under_nil (rules : List Rule) (cs : List ClashRule) (g : Graph)
    (c : Certificate) : checkClash (rules ++ []) cs g c = checkClash rules cs g c := by
  rw [List.append_nil]

end LeanRDF.Cert
