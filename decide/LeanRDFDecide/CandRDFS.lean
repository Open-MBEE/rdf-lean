import LeanRDFDecide.CandRDF

/-!
# The RDFS conditions of the candidate

`cand C` satisfies `RDFSSorts` when `C` is closed under `rdfsRules` and holds the seeds of the
representatives: each condition is one rule (rdfs2 for `domain`, rdfs9 for `subClass_ext`, …)
read through `ext_iff`.
-/

namespace LeanRDF.Decide

open Vocab Model Canonical RDFS Semantics

/-- What the RDFS conditions need of the model closure, beyond `RDFFacts`. -/
structure RDFSFacts (C : List Triple) : Prop extends RDFFacts rdfsRules C where
  /-- The seeds of `repCmp` under RDFS. -/
  cmpCMP : ⟨.iri Canonical.repCmp, .iri rdf.type, .iri rdfs.ContainerMembershipProperty⟩ ∈ C
  cmpDomain : ⟨.iri Canonical.repCmp, .iri rdfs.domain, .iri rdfs.Resource⟩ ∈ C
  cmpRange : ⟨.iri Canonical.repCmp, .iri rdfs.range, .iri rdfs.Resource⟩ ∈ C
  /-- `repTriple` is at a position of `C` as an object. -/
  repTriple : ∃ x y, ⟨x, y, repTriple⟩ ∈ C
  /-- Every other `rdf:_n` of `C` is some `rdf:_(n+1)` used as a predicate. -/
  memberPred : ∀ i, isMemberIri i = true → i ≠ Canonical.repCmp → Term.iri i ∈ termsAt C →
    ∃ n x y, i = rdf.member (n + 1) ∧ ⟨x, .iri i, y⟩ ∈ C

section
variable {C : List Triple} (hf : RDFSFacts C) (hw : (cand C).WellFormed)
include hf

local notation "D" => sortTerms C
local notation "τ" => sortIn (sortTerms C)

omit hf in
theorem mem_rdfsRules_of {r : Rule} (h : r ∈ rdfsBasicRules ∨ r ∈ rdfsExtraRules) : r ∈ rdfsRules := by
  unfold rdfsRules
  rcases h with h | h
  · exact List.mem_append_left _ (List.mem_append_left _ h)
  · exact List.mem_append_left _ (List.mem_append_right _ h)

theorem RDFSFacts.ax {a : IRI × IRI × IRI} (ha : a ∈ rdfsAxioms ∨ a ∈ datatypeAxioms ∨ a ∈ rdfAxioms) :
    ⟨.iri a.1, .iri a.2.1, .iri a.2.2⟩ ∈ C := by
  refine axiom_mem hf.closed ?_
  unfold rdfsRules axiomRules
  refine List.mem_append_right _ (List.mem_map_of_mem ?_)
  rcases ha with h | h | h <;> simp [h]

/-- An IRI of an axiomatic triple is a sort term. -/
theorem RDFSFacts.iri_D {i : IRI}
    (h : ∃ a ∈ rdfsAxioms ++ datatypeAxioms, i = a.1 ∨ i = a.2.1 ∨ i = a.2.2) : Term.iri i ∈ D := by
  obtain ⟨a, ha, hi⟩ := h
  have hm := hf.ax (a := a) (by rcases List.mem_append.1 ha with h | h <;> simp [h])
  rcases hi with rfl | rfl | rfl
  · exact iri_mem_D (t := ⟨_, _, _⟩) hm (.inr (.inl rfl))
  · exact iri_mem_D (t := ⟨_, _, _⟩) hm (.inl rfl)
  · exact iri_mem_D (t := ⟨_, _, _⟩) hm (.inr (.inr rfl))

/-- An `IEXT` entry whose property is the sort of a sort term comes from a triple with that
predicate. -/
theorem ext_pred {e : Nat × Nat × Nat} (he : e ∈ (cand C).ext) {x : Term} (hx : x ∈ D)
    (h1 : e.1 = τ x) : ∃ t ∈ C, t.p = x ∧ e = (τ t.p, τ t.s, τ t.o) := by
  obtain ⟨t, ht, rfl⟩ := mem_ext he
  exact ⟨t, ht, sortIn_inj (mem_D_p ht) hx h1, rfl⟩

/-- The same, matching the object too. -/
theorem ext_pred_obj {e : Nat × Nat × Nat} (he : e ∈ (cand C).ext) {x y : Term} (hx : x ∈ D)
    (hy : y ∈ D) (h1 : e.1 = τ x) (h3 : e.2.2 = τ y) :
    ∃ t ∈ C, t.p = x ∧ t.o = y ∧ e = (τ t.p, τ t.s, τ t.o) := by
  obtain ⟨t, ht, hp, rfl⟩ := ext_pred hf he hx h1
  exact ⟨t, ht, hp, sortIn_inj (mem_D_o ht) hy h3, rfl⟩

theorem RDFSFacts.E_of {a b d : Term} (h : ⟨a, b, d⟩ ∈ C) : (cand C).E (τ b) (τ a) (τ d) :=
  (cand_E_iff (mem_D_s (t := ⟨_, _, _⟩) h) (mem_D_p (t := ⟨_, _, _⟩) h)
    (mem_D_o (t := ⟨_, _, _⟩) h)).2 h

/-- Every sort term is typed `rdfs:Resource`. -/
theorem RDFSFacts.resource_of {x : Term} (hx : x ∈ D) :
    ⟨x, .iri rdf.type, .iri rdfs.Resource⟩ ∈ C := by
  have cl := hf.toRDFFacts.closed
  have h4a : rdfs4a ∈ rdfsRules := mem_rdfsRules_of (.inr (by simp [rdfsExtraRules]))
  have h4b : rdfs4b ∈ rdfsRules := mem_rdfsRules_of (.inr (by simp [rdfsExtraRules]))
  have pos : ∀ t ∈ C, x = t.s ∨ x = t.p ∨ x = t.o → ⟨x, .iri rdf.type, .iri rdfs.Resource⟩ ∈ C := by
    rintro t ht (rfl | rfl | rfl)
    · exact rdfs4a_mem cl h4a ht
    · exact rdfs4a_mem cl h4a (t := ⟨_, _, _⟩) (rdfD2_mem cl hf.toRDFFacts.rdfD2 ht)
    · exact rdfs4b_mem cl h4b ht
  have hin : x ∈ termsAt C := by
    rcases mem_sortTerms.1 hx with h | h
    · exact hf.fixedIn x h
    · exact h
  unfold termsAt at hin
  obtain ⟨t, ht, hm⟩ := List.mem_flatMap.1 hin
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  exact pos t ht hm

theorem RDFSFacts.axD {a : IRI × IRI × IRI}
    (ha : a ∈ rdfsAxioms ∨ a ∈ datatypeAxioms ∨ a ∈ rdfAxioms) :
    Term.iri a.1 ∈ D ∧ Term.iri a.2.1 ∈ D ∧ Term.iri a.2.2 ∈ D := by
  have hm := hf.ax ha
  exact ⟨iri_mem_D (t := ⟨_, _, _⟩) hm (.inr (.inl rfl)), iri_mem_D (t := ⟨_, _, _⟩) hm (.inl rfl),
    iri_mem_D (t := ⟨_, _, _⟩) hm (.inr (.inr rfl))⟩

/-- An `IEXT` entry for the property of a sort-term IRI comes from a triple with that predicate. -/
theorem ext_at (hw : (cand C).WellFormed) {K : IRI} (hK : Term.iri K ∈ D) {e : Nat × Nat × Nat}
    (he : e ∈ (cand C).ext) (h1 : e.1 = (cand C).sI K) :
    ∃ s o, ⟨s, .iri K, o⟩ ∈ C ∧ e = (τ (.iri K), τ s, τ o) := by
  rw [cand_sI hw hK] at h1
  obtain ⟨⟨s, p, o⟩, ht, hp, rfl⟩ := ext_pred hf he hK h1
  simp only at hp
  subst hp
  exact ⟨s, o, ht, rfl⟩

/-- The sort of a sort term is below the number of sorts. -/
theorem lt_n {x : Term} (hx : x ∈ D) : τ x < (cand C).n := by
  rw [cand_n]; exact sortIn_lt hx

/-- The `IEXT` sorts of `rdf:_n` other than `repCmp` are those of predicates of `C`. -/
theorem memberSorts_cases {k : Nat} (hk : k ∈ (cand C).memberSorts) :
    k = τ (.iri Canonical.repCmp) ∨ ∃ i, k = τ (.iri i) ∧ isMemberIri i = true ∧
      i ≠ Canonical.repCmp ∧ Term.iri i ∈ termsAt C := by
  simp only [Presentation.memberSorts, List.mem_cons, List.mem_map, List.mem_filter] at hk
  rcases hk with rfl | ⟨e, ⟨he, hm⟩, rfl⟩
  · exact .inl (sortIn_repCmp hf.toRDFFacts).symm
  · obtain ⟨hk, hfe⟩ := mem_indexed he
    have hx : D[e.2] = .iri e.1 := by revert hfe; cases D[e.2] <;> simp [iriOf]
    have hxD : Term.iri e.1 ∈ D := hx ▸ List.getElem_mem hk
    have he2 : e.2 = τ (.iri e.1) := by
      rw [← hx]; exact (sortIn_getElem (sortTerms_nodup C) hk).symm
    by_cases hc : e.1 = Canonical.repCmp
    · exact .inl (by rw [he2, hc])
    · refine .inr ⟨e.1, he2, hm, hc, ?_⟩
      rcases mem_sortTerms.1 hxD with h | h
      · exfalso
        simp only [fixedTerms, List.mem_cons, List.not_mem_nil, or_false, Term.iri.injEq,
          reduceCtorEq] at h
        rcases h with h | h | h | h | h | h | h
        · rw [h] at hm; revert hm; decide
        · exact hc h
        all_goals simp_all [repTriple]
      · exact h

-- @tg: implements:: [[openspec:entailment-decision#Decision completeness]] {note: "build_accepted_conditions, RDFS"}
/-- The candidate satisfies the RDFS conditions. -/
theorem RDFSFacts.rdfsSorts (hw : (cand C).WellFormed) : (cand C).RDFSSorts := by
  have cl := hf.toRDFFacts.closed
  have inB : ∀ {r}, r ∈ rdfsBasicRules → r ∈ rdfsRules := fun h => mem_rdfsRules_of (.inl h)
  have inX : ∀ {r}, r ∈ rdfsExtraRules → r ∈ rdfsRules := fun h => mem_rdfsRules_of (.inr h)
  have axR : ∀ {a}, a ∈ rdfsAxioms → _ := fun {a} (h : a ∈ rdfsAxioms) => hf.axD (.inl h)
  have tyD := (axR (a := (rdf.type, rdfs.domain, rdfs.Resource)) (by simp [rdfsAxioms]))
  have tyR := (axR (a := (rdf.type, rdfs.range, rdfs.Class)) (by simp [rdfsAxioms]))
  have spD := (axR (a := (rdfs.subPropertyOf, rdfs.domain, rdf.Property)) (by simp [rdfsAxioms]))
  have scD := (axR (a := (rdfs.subClassOf, rdfs.domain, rdfs.Class)) (by simp [rdfsAxioms]))
  have cmpA := (axR (a := (rdfs.ContainerMembershipProperty, rdfs.subClassOf, rdf.Property))
    (by simp [rdfsAxioms]))
  have memA := (axR (a := (rdfs.member, rdfs.domain, rdfs.Resource)) (by simp [rdfsAxioms]))
  have dtA := (axR (a := (rdfs.Datatype, rdfs.subClassOf, rdfs.Class)) (by simp [rdfsAxioms]))
  have litA := (axR (a := (rdfs.comment, rdfs.range, rdfs.Literal)) (by simp [rdfsAxioms]))
  have prA := (axR (a := (rdfs.Proposition, rdfs.subClassOf, rdfs.Resource)) (by simp [rdfsAxioms]))
  have typeD : Term.iri rdf.type ∈ D := tyD.1
  have domD : Term.iri rdfs.domain ∈ D := tyD.2.1
  have resD : Term.iri rdfs.Resource ∈ D := tyD.2.2
  have rngD : Term.iri rdfs.range ∈ D := tyR.2.1
  have classD : Term.iri rdfs.Class ∈ D := tyR.2.2
  have spropD : Term.iri rdfs.subPropertyOf ∈ D := spD.1
  have propD : Term.iri rdf.Property ∈ D := spD.2.2
  have sclD : Term.iri rdfs.subClassOf ∈ D := scD.1
  have cmpD : Term.iri rdfs.ContainerMembershipProperty ∈ D := cmpA.1
  have memD : Term.iri rdfs.member ∈ D := memA.1
  have dtD : Term.iri rdfs.Datatype ∈ D := dtA.1
  have litD : Term.iri rdfs.Literal ∈ D := litA.2.2
  have propnD : Term.iri rdfs.Proposition ∈ D := prA.1
  have sI : ∀ {i : IRI}, Term.iri i ∈ D → (cand C).sI i = τ (.iri i) := fun h => cand_sI hw h
  have ipD : ∀ {x : Term}, x ∈ D → ⟨x, .iri rdf.type, .iri rdf.Property⟩ ∈ C →
      (cand C).ipB (τ x) = true := fun hx h => by
    refine (hf.toRDFFacts.ipB_iff hw (lt_n hf hx)).2 ?_
    rw [sI typeD, sI propD]; exact hf.E_of h
  have axM : ∀ {a}, a ∈ rdfsAxioms → ⟨.iri a.1, .iri a.2.1, .iri a.2.2⟩ ∈ C :=
    fun h => hf.ax (.inl h)
  have injD : ∀ {x y : Term}, x ∈ D → y ∈ D → τ x = τ y → x = y := fun hx hy h => sortIn_inj hx hy h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- resource
    intro k hk
    rw [cand_irB, decide_eq_true_iff]
    refine ⟨fun _ => by simpa using hk, fun _ => ?_⟩
    obtain ⟨x, hx, rfl⟩ := sort_term hk
    rw [sI typeD, sI resD]; exact hf.E_of (hf.resource_of hx)
  · -- datatypes
    have dt := fun {a} (h : a ∈ datatypeAxioms) => (hf.toRDFFacts.holdsI hw (hf.ax (.inr (.inl h)))).2
    exact ⟨dt (a := (xsd.string, rdf.type, rdfs.Datatype)) (by simp [datatypeAxioms]),
      dt (a := (rdf.langString, rdf.type, rdfs.Datatype)) (by simp [datatypeAxioms]),
      dt (a := (rdf.dirLangString, rdf.type, rdfs.Datatype)) (by simp [datatypeAxioms])⟩
  · -- domain
    intro e he h1 f hf' h2
    obtain ⟨s, o, ht, rfl⟩ := ext_at hf hw domD he h1
    obtain ⟨⟨us, up, uo⟩, hu, rfl⟩ := mem_ext hf'
    dsimp only at h2
    cases injD (mem_D_p hu) (mem_D_s ht) h2
    rw [sI typeD]
    exact hf.E_of (rdfs2_mem cl (inB (by simp [rdfsBasicRules])) ht hu)
  · -- range
    intro e he h1 f hf' h2
    obtain ⟨s, o, ht, rfl⟩ := ext_at hf hw rngD he h1
    obtain ⟨⟨us, up, uo⟩, hu, rfl⟩ := mem_ext hf'
    dsimp only at h2
    cases injD (mem_D_p hu) (mem_D_s ht) h2
    rw [sI typeD]
    exact hf.E_of (rdfs3_mem cl (inB (by simp [rdfsBasicRules])) ht hu)
  · -- subPropertyOf reflexive
    intro k hk hip
    obtain ⟨x, hx, rfl⟩ := sort_term hk
    have hE := (hf.toRDFFacts.ipB_iff hw hk).1 hip
    rw [sI typeD, sI propD] at hE
    rw [sI spropD]
    exact hf.E_of (rdfs6_mem cl (inX (by simp [rdfsExtraRules])) ((cand_E_iff hx typeD propD).1 hE))
  · -- subPropertyOf transitive
    intro e he h1 f hf' h2 h3
    obtain ⟨s, o, ht, rfl⟩ := ext_at hf hw spropD he h1
    obtain ⟨s', o', hu, rfl⟩ := ext_at hf hw spropD hf' h2
    dsimp only at h3
    cases injD (mem_D_s hu) (mem_D_o ht) h3
    rw [sI spropD]
    exact hf.E_of (rdfs5_mem cl (inB (by simp [rdfsBasicRules])) ht hu)
  · -- subPropertyOf includes extensions
    intro e he h1
    obtain ⟨s, o, ht, rfl⟩ := ext_at hf hw spropD he h1
    refine ⟨ipD (mem_D_s ht) (rdfs2_mem cl (inB (by simp [rdfsBasicRules])) (axM (a := (rdfs.subPropertyOf, rdfs.domain, rdf.Property)) (by simp [rdfsAxioms])) ht),
      ipD (mem_D_o ht) (rdfs3_mem cl (inB (by simp [rdfsBasicRules])) (axM (a := (rdfs.subPropertyOf, rdfs.range, rdf.Property)) (by simp [rdfsAxioms])) ht), ?_⟩
    intro f hf' h2
    obtain ⟨⟨us, up, uo⟩, hu, rfl⟩ := mem_ext hf'
    dsimp only at h2
    cases injD (mem_D_p hu) (mem_D_s ht) h2
    exact hf.E_of (rdfs7_mem cl (inB (by simp [rdfsBasicRules])) ht hu)
  · -- classes are subclasses of rdfs:Resource
    intro e he h1 h2
    obtain ⟨s, o, ht, rfl⟩ := ext_at hf hw typeD he h1
    dsimp only at h2
    rw [sI classD] at h2
    cases injD (mem_D_o ht) classD h2
    rw [sI sclD, sI resD]
    exact hf.E_of (rdfs8_mem cl (inX (by simp [rdfsExtraRules])) ht)
  · -- subClassOf reflexive
    intro e he h1 h2
    obtain ⟨s, o, ht, rfl⟩ := ext_at hf hw typeD he h1
    dsimp only at h2
    rw [sI classD] at h2
    cases injD (mem_D_o ht) classD h2
    rw [sI sclD]
    exact hf.E_of (rdfs10_mem cl (inX (by simp [rdfsExtraRules])) ht)
  · -- subClassOf transitive
    intro e he h1 f hf' h2 h3
    obtain ⟨s, o, ht, rfl⟩ := ext_at hf hw sclD he h1
    obtain ⟨s', o', hu, rfl⟩ := ext_at hf hw sclD hf' h2
    dsimp only at h3
    cases injD (mem_D_s hu) (mem_D_o ht) h3
    rw [sI sclD]
    exact hf.E_of (rdfs11_mem cl (inB (by simp [rdfsBasicRules])) ht hu)
  · -- subClassOf includes extensions
    intro e he h1
    obtain ⟨s, o, ht, rfl⟩ := ext_at hf hw sclD he h1
    rw [sI typeD, sI classD]
    refine ⟨hf.E_of (rdfs2_mem cl (inB (by simp [rdfsBasicRules])) (axM (a := (rdfs.subClassOf, rdfs.domain, rdfs.Class)) (by simp [rdfsAxioms])) ht),
      hf.E_of (rdfs3_mem cl (inB (by simp [rdfsBasicRules])) (axM (a := (rdfs.subClassOf, rdfs.range, rdfs.Class)) (by simp [rdfsAxioms])) ht), ?_⟩
    intro f hf' h2 h3
    rw [← sI typeD] at h2
    obtain ⟨s', o', hu, rfl⟩ := ext_at hf hw typeD hf' h2
    dsimp only at h3
    cases injD (mem_D_o hu) (mem_D_s ht) h3
    exact hf.E_of (rdfs9_mem cl (inB (by simp [rdfsBasicRules])) ht hu)
  · -- container membership properties
    intro e he h1 h2
    obtain ⟨s, o, ht, rfl⟩ := ext_at hf hw typeD he h1
    dsimp only at h2
    rw [sI cmpD] at h2
    cases injD (mem_D_o ht) cmpD h2
    rw [sI spropD, sI memD]
    exact hf.E_of (rdfs12_mem cl (inX (by simp [rdfsExtraRules])) ht)
  · -- datatypes are subclasses of rdfs:Literal
    intro e he h1 h2
    obtain ⟨s, o, ht, rfl⟩ := ext_at hf hw typeD he h1
    dsimp only at h2
    rw [sI dtD] at h2
    cases injD (mem_D_o ht) dtD h2
    rw [sI sclD, sI litD]
    exact hf.E_of (rdfs13_mem cl (inX (by simp [rdfsExtraRules])) ht)
  · -- triple terms are propositions
    intro k hk
    simp only [Presentation.tripleSortList, cand, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hk
    subst hk
    obtain ⟨x, y, h⟩ := hf.repTriple
    have hp := grdfs14O_mem cl (inX (by simp [rdfsExtraRules, propositionRules])) (a := .iri repIri)
      (b := .iri repProp) (d := .iri repIri) h
    have h6 : τ Canonical.repTriple = 6 := by
      rw [sortIn_fixed hf.toRDFFacts (by simp [fixedTerms])]; decide
    rw [sI typeD, sI propnD, ← h6]
    exact hf.E_of hp
  · -- the RDFS axioms
    intro a ha
    exact hf.toRDFFacts.holdsI hw (axM ha)
  · -- the axioms of rdf:_n
    intro k hk
    have tyP : (cand C).ipB ((cand C).sI rdf.type) = true := by
      rw [sI typeD]; exact cand_ipB_pred (t := ⟨_, _, _⟩) hf.toRDFFacts.typeProp
    have domP : (cand C).ipB ((cand C).sI rdfs.domain) = true := by
      rw [sI domD]; exact cand_ipB_pred (t := ⟨_, _, _⟩) (axM (a := (rdf.type, rdfs.domain, rdfs.Resource)) (by simp [rdfsAxioms]))
    have rngP : (cand C).ipB ((cand C).sI rdfs.range) = true := by
      rw [sI rngD]; exact cand_ipB_pred (t := ⟨_, _, _⟩) (axM (a := (rdf.type, rdfs.range, rdfs.Class)) (by simp [rdfsAxioms]))
    rw [sI typeD, sI cmpD, sI domD, sI rngD, sI resD] at *
    rcases memberSorts_cases hf hk with rfl | ⟨i, rfl, hm, hc, hin⟩
    · exact ⟨⟨tyP, hf.E_of hf.cmpCMP⟩, ⟨domP, hf.E_of hf.cmpDomain⟩, ⟨rngP, hf.E_of hf.cmpRange⟩⟩
    · obtain ⟨n, x, y, rfl, h⟩ := hf.memberPred i hm hc hin
      exact ⟨⟨tyP, hf.E_of (cmpType_mem cl (inX (by simp [rdfsExtraRules])) h)⟩,
        ⟨domP, hf.E_of (cmpDomain_mem cl (inX (by simp [rdfsExtraRules])) h)⟩,
        ⟨rngP, hf.E_of (cmpRange_mem cl (inX (by simp [rdfsExtraRules])) h)⟩⟩

end

end LeanRDF.Decide
