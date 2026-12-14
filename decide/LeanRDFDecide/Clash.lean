import LeanRDF.Cert.Clash

/-!
# The clash step of the RDF regime

The library proves the datatype clash sound under `RDFSClashCore` only. The RDF regime needs the
same theorem for RDF interpretations: an ill-typed `xsd:string` has no RDF model either. The
proof of `dClashString_sound` reads only the well-typed-strings conjunct, so it carries over.
-/

namespace LeanRDF.Decide

open Cert

/-- The interpretations of the RDF clash rules: the core RDF conditions and well-typed strings. -/
def RDFClashCore (I : SimpleInterp) : Prop := RDFCore I ∧ I.WellTypedStrings

/-- The datatype clash is sound in every RDF interpretation. -/
theorem dClashString_sound_rdf : dClashString.SoundIn RDFClashCore := by
  intro I hI A σ hg hb
  obtain ⟨s, hs, hlex⟩ := hg (.illTypedString "o") (.head _)
  obtain ⟨_, _, o, _, _, ho, _⟩ := hb _ (.head _)
  simp only [TPat.apply, Pat.apply, hs, SimpleInterp.denote] at ho
  rw [hI.2 s hlex] at ho
  cases ho

theorem rdfClashRules_sound : ∀ r ∈ rdfsClashRules, r.SoundIn RDFClashCore := by
  intro r hr
  simp only [rdfsClashRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr; exact dClashString_sound_rdf

-- @tg: implements:: [[openspec:entailment-decision#Decision soundness]]
/-- The RDF regime: an accepted clash certificate under `rdfRules` and `rdfsClashRules` proves
that no RDF interpretation satisfies the graph. -/
theorem checkClash_sound_rdf {g : Graph} {c : Certificate}
    (h : checkClash RDFS.rdfRules rdfsClashRules g c = .ok ()) :
    ¬ ∃ I : DInterp, I.IsRDF ∧ I.Satisfies g := by
  rintro ⟨I, hI, hg⟩
  exact checkClash_unsat (C := RDFClashCore) (fun r hr => (rdfRules_sound r hr).mono fun _ h => h.1)
    rdfClashRules_sound h ⟨hI.toRDFCore, I.isWellTyped⟩ hg

end LeanRDF.Decide
