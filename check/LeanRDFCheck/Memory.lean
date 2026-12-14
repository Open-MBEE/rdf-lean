import LeanRDFCheck.Regime
import LeanRDFStatements

/-!
# Memory checks under a regime

`checkMemRegime` is `checkMem` of `leanrdf-statements` under one of the five regimes: the
citations are checked against the statement graph and the view, then the certificate against the
view's export. Simple entailment also needs a well-formed query, as in `checkRegime`.
-/

namespace LeanRDF.Check

open Cert LeanRDF.Statements

-- @tg: implements:: [[openspec:certified-memory#Memory command line]]
/-- The memory check under a regime. -/
def checkMemRegime (r : Regime) (sg : StatementGraph) (v : View) (q : Graph) (mc : MemCert) :
    Except String Unit :=
  if r = .simple ∧ queryWellFormed q = false then
    .error "the query is not well-formed RDF, which simple entailment requires"
  else checkMem r.rules sg v q mc

/-- Under RDFS the memory check of a regime is `checkMem rdfsRules`, the check of
`checkMem_sound`. -/
theorem checkMemRegime_rdfs {sg : StatementGraph} {v : View} {q : Graph} {mc : MemCert} :
    checkMemRegime .rdfs sg v q mc = checkMem RDFS.rdfsRules sg v q mc := by
  simp [checkMemRegime, Regime.rules]

/-- Soundness: an accepted memory check proves the regime's entailment of the query by the
view's export, and every citation is accepted. -/
theorem checkMemRegime_sound {r : Regime} {sg : StatementGraph} {v : View} {q : Graph}
    {mc : MemCert} (h : checkMemRegime r sg v q mc = .ok ()) :
    r.Entails (sg.toRDF v) q ∧ ∀ ct ∈ mc.citations, ct.Accepted sg v mc.cert := by
  unfold checkMemRegime at h
  split at h
  · cases h
  rename_i hwf
  obtain ⟨hc, hq⟩ := checkMem_ok.1 h
  refine ⟨?_, hc⟩
  cases r with
  | simple =>
    have : queryWellFormed q = true := by simpa using hwf
    exact checkQuery_sound_simple (queryWellFormed_spec this) hq
  | rdf => exact checkQuery_sound_rdf hq
  | rdfs => exact checkQuery_sound hq
  | owl => exact Derives.owl_sound_graph mc.cert.mu (checkQuery_derives hq)
  | el => exact Derives.el_sound_graph mc.cert.mu (checkQuery_derives hq)

/-- `unimpacted_checks` under a regime: what `leanrdf-check impact` reports as `holds`. -/
theorem unimpacted_checks_regime {r : Regime} {sg : StatementGraph} {v₁ v₂ : View} {q : Graph}
    {mc : MemCert} (hs : isStrict sg v₁ mc = true) (h₁ : checkMemRegime r sg v₁ q mc = .ok ())
    (hn : mc ∉ impact sg v₁ v₂ [mc]) : checkMemRegime r sg v₂ q mc = .ok () := by
  unfold checkMemRegime at *
  split at h₁
  · cases h₁
  rename_i hwf
  split
  · contradiction
  · exact unimpacted_checks hs h₁ hn

end LeanRDF.Check
