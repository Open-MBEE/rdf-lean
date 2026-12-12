import LeanRDFDecide.Origins
import LeanRDFDecide.CandRDFS
import LeanRDFDecide.CheckOk

/-!
# Completeness on the fragment

On `Fragment r g q`, `decideEntailment r g q` is never UNKNOWN (`decideEntailment_complete`).
When the closure `C_g` has no clash and no instance of the query, the candidate `cand C_m` is
accepted by the countermodel checker: it is well formed (`litsNormal`), satisfies the RDF and RDFS
conditions (`rdfFacts`, `rdfsFacts`), the data (`cand_dataHolds`) and falsifies the query
(`queryFails`).
-/

namespace LeanRDF.Decide

open Vocab Model Canonical RDFS Semantics

/-! ## The data, the seeds and the closures -/

section
variable {r : CRegime} {g q : Graph}

theorem mem_modelClosure_of_input {t : Triple} (h : t ∈ modelInput r g q) :
    t ∈ modelClosure r g q :=
  Array.mem_toList_iff.2 (mem_saturate h)

theorem data_sub {t : Triple} (h : t ∈ g) : t ∈ modelClosure r g q :=
  mem_modelClosure_of_input (Graph.mem_union.2 (.inl h))

theorem seeds_sub {t : Triple} (h : t ∈ seeds r q) : t ∈ modelClosure r g q :=
  mem_modelClosure_of_input (Graph.mem_union.2 (.inr (Graph.mem_ofList.2 h)))

theorem data_sub_closure {t : Triple} (h : t ∈ g) : t ∈ (closureOf r g).toList :=
  Array.mem_toList_iff.2 (mem_saturate h)

theorem mem_atoms_pos {g : Graph} {t : Triple} (ht : t ∈ g) {x : Term} (hb : x.Basic)
    (hx : x = t.s ∨ x = t.p ∨ x = t.o) : x ∈ graphAtoms g := by
  unfold graphAtoms positions
  refine List.mem_flatMap.2 ⟨x, List.mem_flatMap.2 ⟨t, Graph.mem_toList.2 ht, ?_⟩, ?_⟩
  · rcases hx with rfl | rfl | rfl <;> simp
  · cases x with
    | triple => exact absurd hb id
    | _ => simp [atoms]

theorem mem_atomLits_pos {g : Graph} {t : Triple} (ht : t ∈ g) {l : Literal}
    (hx : Term.lit l = t.s ∨ Term.lit l = t.p ∨ Term.lit l = t.o) : l ∈ atomLits g :=
  List.mem_filterMap.2 ⟨_, mem_atoms_pos (x := .lit l) ht trivial hx, rfl⟩

theorem mem_atomIris_pos {g : Graph} {t : Triple} (ht : t ∈ g) {i : IRI}
    (hx : Term.iri i = t.s ∨ Term.iri i = t.p ∨ Term.iri i = t.o) : i ∈ atomIris g :=
  List.mem_filterMap.2 ⟨_, mem_atoms_pos (x := .iri i) ht trivial hx, rfl⟩

theorem mem_graphIris_pos {g : Graph} {t : Triple} (ht : t ∈ g) {i : IRI}
    (hx : Term.iri i = t.s ∨ Term.iri i = t.p ∨ Term.iri i = t.o) : i ∈ graphIris g := by
  unfold graphIris
  rw [dedupX_eq, mem_dedup]
  refine List.mem_flatMap.2 ⟨t, Graph.mem_toList.2 ht, ?_⟩
  rcases hx with h | h | h <;> rw [← h] <;> simp [termIris]

theorem atomIris_of_graphIris {g : Graph} (hb : g.Basic) {i : IRI} (h : i ∈ graphIris g) :
    i ∈ atomIris g := by
  unfold graphIris at h
  rw [dedupX_eq, mem_dedup] at h
  obtain ⟨t, ht, hi⟩ := List.mem_flatMap.1 h
  have ht' := Graph.mem_toList.1 ht
  obtain ⟨b1, b2, b3⟩ := hb t ht'
  have key : ∀ y : Term, y.Basic → i ∈ termIris y → Term.iri i = y := by
    intro y hy hiy
    cases y with
    | iri j => simp [termIris] at hiy; rw [hiy]
    | triple => exact absurd hy id
    | _ => simp [termIris] at hiy
  simp only [List.mem_append] at hi
  rcases hi with (hi | hi) | hi
  · exact mem_atomIris_pos ht' (.inl (key _ b1 hi))
  · exact mem_atomIris_pos ht' (.inr (.inl (key _ b2 hi)))
  · exact mem_atomIris_pos ht' (.inr (.inr (key _ b3 hi)))

/-- Every IRI of the query is a sort term of the candidate. -/
theorem query_iri_mem {i : IRI} (h : i ∈ graphIris q) :
    Term.iri i ∈ sortTerms (modelClosure r g q) := by
  have hs : (⟨.iri i, .iri repProp, .iri repIri⟩ : Triple) ∈ seeds r q := by
    simp only [seeds, List.mem_append, List.mem_map]; exact .inr ⟨i, h, rfl⟩
  exact mem_sortTerms.2 (.inr (mem_termsAt (seeds_sub hs)).1)

end

/-! ## The literals of the candidate -/

section
variable {r : CRegime} {g q : Graph} (hf : Fragment r g q)
  (hclash : r ≠ .simple → ∀ t ∈ (closureOf r g).toList, illTypedObj t = false)
include hf

omit hf in
theorem repLits_normal : ∀ l ∈ [repString, repLang, repDir, repOther], litNormal l = true := by
  have h1 : Xsd.isStringLexical "urn:leanrdf:model:string" = true := by
    unfold Xsd.isStringLexical; rw [String.all_bool_eq]; decide
  have h2 : "x-leanrdf".toLower = "x-leanrdf" := by
    apply String.toList_inj.1
    simp [String.toLower, String.toList_map]
  have h3 : (⟨"urn:leanrdf:model:datatype"⟩ : IRI) ≠ xsd.string := by decide
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · simp [repString, litNormal, litDenotes, h1]
  · simp [repLang, litNormal, h2]
  · simp [repDir, litNormal, h2]
  · simp [repOther, litNormal, litDenotes, h3]

include hclash in
/-- A literal of the data is a value. -/
theorem dataLit_normal {l : Literal} (hl : l ∈ atomLits g) : litNormal l = true := by
  cases l with
  | typed s dt =>
    show (if dt = xsd.string then Xsd.isStringLexical s else true) = true
    by_cases hdt : dt = xsd.string
    · rw [ite_cond_eq_true _ _ (eq_true hdt)]
      subst hdt
      by_cases hr : r = .simple
      · have := hf.d10 hr _ hl
        simpa [illTypedLit] using this
      · obtain ⟨t, ht, hto⟩ := hf.d6 hr _ (List.mem_append_left _ hl)
        have := hclash hr t (data_sub_closure (Graph.mem_toList.1 ht))
        simpa [illTypedObj, hto] using this
    · simp [hdt]
  | lang s t =>
    have := hf.d3 _ (List.mem_append_left _ hl) t rfl
    simp [litNormal, this]
  | dirLang s t d =>
    have := hf.d3 _ (List.mem_append_left _ hl) t rfl
    simp [litNormal, this]

include hclash in
theorem litsNormal : LitsNormal (modelClosure r g q) := by
  intro l hl
  rcases mem_sortTerms.1 hl with h | h
  · simp only [fixedTerms, repTriple, List.mem_cons, List.not_mem_nil, or_false, Term.lit.injEq,
      reduceCtorEq, false_or, or_false] at h
    exact repLits_normal l (by simpa using h)
  · rcases origin hf.d2.1 h rfl with ⟨t, ht, hx⟩ | ⟨t, ht, y, hy, hx⟩
    · exact dataLit_normal hf hclash (mem_atomLits_pos ht hx)
    · exact repLits_normal l (by simpa using seeds_lit ht hy hx)

end

/-! ## The RDF and RDFS facts of the closure -/

section
variable {r : CRegime} {g q : Graph} (hf : Fragment r g q)
include hf

omit hf in
theorem rdf_rules_mem (hr : r ≠ .simple) :
    rdfD2 ∈ rulesOf r ∧ grdfD1String ∈ rulesOf r ∧ grdfD1Lang ∈ rulesOf r ∧
      grdfD1DirLang ∈ rulesOf r ∧ ∀ a ∈ rdfAxioms, axiomRule a ∈ rulesOf r := by
  cases r
  · exact absurd rfl hr
  · refine ⟨by simp [rulesOf, rdfRules], by simp [rulesOf, rdfRules], by simp [rulesOf, rdfRules],
      by simp [rulesOf, rdfRules], fun a ha => ?_⟩
    exact List.mem_append_right _ (List.mem_map_of_mem ha)
  · refine ⟨mem_rdfsRules_of (.inr (by simp [rdfsExtraRules])),
      mem_rdfsRules_of (.inr (by simp [rdfsExtraRules])),
      mem_rdfsRules_of (.inr (by simp [rdfsExtraRules])),
      mem_rdfsRules_of (.inr (by simp [rdfsExtraRules])), fun a ha => ?_⟩
    unfold rulesOf rdfsRules axiomRules
    exact List.mem_append_right _ (List.mem_map_of_mem (by simp [ha]))

omit hf in
theorem seed_terms {t : Triple} (ht : t ∈ seeds r q) :
    t.s ∈ termsAt (modelClosure r g q) ∧ t.p ∈ termsAt (modelClosure r g q) ∧
      t.o ∈ termsAt (modelClosure r g q) :=
  mem_termsAt (seeds_sub ht)

omit hf in
theorem cmpSeed_mem (hr : r ≠ .simple) :
    (⟨.iri repCmp, .iri rdf.type, .iri rdf.Property⟩ : Triple) ∈ seeds r q := by
  cases r
  · exact absurd rfl hr
  all_goals simp [seeds, cmpSeeds]

/-- An `rdf:_n` of `C_m` other than `repCmp` is a container IRI and a predicate of the data. -/
theorem member_origin (hr : r ≠ .simple) {i : IRI} (hm : isMemberIri i = true) (hc : i ≠ repCmp)
    (hin : Term.iri i ∈ termsAt (modelClosure r g q)) :
    (containerIndex? i).isSome ∧ ∃ t ∈ g.toList, t.p = .iri i := by
  have hp : plainConst (.iri i) = false := by simp [plainConst, hm]
  rcases origin hf.d2.1 hin hp with ⟨t, ht, hx⟩ | ⟨t, ht, y, hy, hx⟩
  · exact hf.d5 hr i (List.mem_append_left _ (mem_atomIris_pos ht (by
      rcases hx with h | h | h <;> simp [h]))) hm
  · rcases seeds_member ht hy hx hm with h | h
    · exact absurd h hc
    · exact hf.d5 hr i (List.mem_append_right _ (atomIris_of_graphIris hf.d2.2 h)) hm

theorem datatype_kind (hr : r ≠ .simple) {x : Term} {D : IRI}
    (hD : D ∈ [xsd.string, rdf.langString, rdf.dirLangString])
    (h : ⟨x, .iri rdf.type, .iri D⟩ ∈ modelClosure r g q) : datatypeOk D x = true :=
  hf.d8 hr ⟨x, _, _⟩ (by simpa using h) rfl D hD rfl

theorem rdfFacts (hr : r ≠ .simple) : RDFFacts (rulesOf r) (modelClosure r g q) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := rdf_rules_mem hr
  have e1 : (xsd.string == rdf.langString) = false := by decide
  have e2 : (xsd.string == rdf.dirLangString) = false := by decide
  have e3 : (rdf.langString == xsd.string) = false := by decide
  have e4 : (rdf.langString == rdf.dirLangString) = false := by decide
  have e5 : (rdf.dirLangString == xsd.string) = false := by decide
  have e6 : (rdf.dirLangString == rdf.langString) = false := by decide
  refine ⟨saturate_closed' (rulesOK_rulesOf r) _, h1, h2, h3, h4, h5, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- every literal is an object
    intro l hl
    rcases origin hf.d2.1 hl rfl with ⟨t, ht, hx⟩ | ⟨t, ht, y, hy, hx⟩
    · obtain ⟨u, hu, huo⟩ := hf.d6 hr l (List.mem_append_left _ (mem_atomLits_pos ht hx))
      exact ⟨u, data_sub (Graph.mem_toList.1 hu), huo⟩
    · have hs : (⟨.iri repIri, .iri repProp, .lit l⟩ : Triple) ∈ seeds r q := by
        rcases seeds_lit ht hy hx with rfl | rfl | rfl | rfl <;> simp [seeds]
      exact ⟨_, seeds_sub hs, rfl⟩
  · -- the representatives are at positions
    intro x hx
    simp only [fixedTerms, List.mem_cons, List.not_mem_nil, or_false] at hx
    have s1 : (⟨.iri repIri, .iri repProp, .lit repString⟩ : Triple) ∈ seeds r q := by simp [seeds]
    have s2 : (⟨.iri repIri, .iri repProp, .lit repLang⟩ : Triple) ∈ seeds r q := by simp [seeds]
    have s3 : (⟨.iri repIri, .iri repProp, .lit repDir⟩ : Triple) ∈ seeds r q := by simp [seeds]
    have s4 : (⟨.iri repIri, .iri repProp, .lit repOther⟩ : Triple) ∈ seeds r q := by simp [seeds]
    have s5 : (⟨.iri repIri, .iri repProp, repTriple⟩ : Triple) ∈ seeds r q := by simp [seeds]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (seed_terms s1).1
    · exact (seed_terms (cmpSeed_mem hr)).1
    · exact (seed_terms s1).2.2
    · exact (seed_terms s2).2.2
    · exact (seed_terms s3).2.2
    · exact (seed_terms s4).2.2
    · exact (seed_terms s5).2.2
  · exact seeds_sub (cmpSeed_mem hr)
  · -- every other rdf:_n is typed rdf:Property
    intro i hm hc hin
    obtain ⟨-, t, ht, htp⟩ := member_origin hf hr hm hc hin
    have := rdfD2_mem (saturate_closed' (rulesOK_rulesOf r) _) h1
      (data_sub (q := q) (r := r) (Graph.mem_toList.1 ht))
    rwa [htp] at this
  · intro x h
    have hk := datatype_kind hf hr (by simp) h
    cases x with
    | lit l =>
      cases l with
      | typed s dt =>
        simp only [datatypeOk, beq_self_eq_true, Bool.true_and, beq_iff_eq] at hk
        simp [kindOfTerm, kindOfLit, hk]
      | lang => simp [datatypeOk, e1] at hk
      | dirLang => simp [datatypeOk, e2] at hk
    | _ => simp [datatypeOk] at hk
  · intro x h
    have hk := datatype_kind hf hr (by simp) h
    cases x with
    | lit l =>
      cases l with
      | typed s dt => simp [datatypeOk, e3] at hk
      | lang => rfl
      | dirLang => simp [datatypeOk, e4] at hk
    | _ => simp [datatypeOk] at hk
  · intro x h
    have hk := datatype_kind hf hr (by simp) h
    cases x with
    | lit l =>
      cases l with
      | typed s dt => simp [datatypeOk, e5] at hk
      | lang => simp [datatypeOk, e6] at hk
      | dirLang => rfl
    | _ => simp [datatypeOk] at hk

theorem rdfsFacts (hr : r = .rdfs) : RDFSFacts (modelClosure r g q) := by
  subst hr
  have hr' : CRegime.rdfs ≠ .simple := by decide
  refine ⟨rdfFacts hf hr', seeds_sub (by simp [seeds, cmpSeeds]), seeds_sub (by simp [seeds, cmpSeeds]),
    seeds_sub (by simp [seeds, cmpSeeds]),
    ⟨.iri repIri, .iri repProp, seeds_sub (by simp [seeds])⟩, ?_⟩
  intro i hm hc hin
  obtain ⟨hci, t, ht, htp⟩ := member_origin hf hr' hm hc hin
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 hci
  obtain ⟨m, rfl⟩ := containerIndex?_spec hn
  refine ⟨m, t.s, t.o, rfl, ?_⟩
  have := data_sub (r := .rdfs) (q := q) (Graph.mem_toList.1 ht)
  rw [← htp]
  exact this

end

/-! ## The query fails in the candidate -/

theorem isRepTerm_of_fixed {x : Term} (h : x ∈ fixedTerms) : isRepTerm x = true := by
  simp [isRepTerm, h]

theorem isRepTerm_iri {i : IRI} (h : isRepTerm (.iri i) = true) :
    i = repIri ∨ i = repCmp ∨ i = repProp := by
  simp only [isRepTerm, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq, Term.iri.injEq,
    fixedTerms, repTriple, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
    false_or] at h
  rcases h with (h | h) | h <;> simp [h]

theorem isRepTerm_lit {l : Literal} (h : isRepTerm (.lit l) = true) :
    l = repString ∨ l = repLang ∨ l = repDir ∨ l = repOther := by
  simpa [isRepTerm, List.contains_iff_mem, fixedTerms, repTriple] using h

theorem repPrefix_iri : repIri.val.startsWith repPrefix = true ∧
    repProp.val.startsWith repPrefix = true := by
  constructor <;> (rw [String.startsWith_string_iff]; decide)

theorem repPrefix_lit : ∀ l ∈ [repString, repLang, repDir, repOther],
    (Literal.lex l).startsWith repPrefix = true := by
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl <;> (rw [String.startsWith_string_iff]; decide)

theorem assignments_vals {bs : List BlankNode} {ks : List Nat} {f : List (BlankNode × Nat)}
    (h : f ∈ Presentation.assignments bs ks) : ∀ e ∈ f, e.2 ∈ ks := by
  induction bs generalizing f with
  | nil =>
    simp only [Presentation.assignments, List.mem_singleton] at h
    subst h; intro e he; cases he
  | cons b bs ih =>
    simp only [Presentation.assignments, List.mem_flatMap, List.mem_map] at h
    obtain ⟨f', hf', k, hk, rfl⟩ := h
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact hk
    · exact ih hf' e he

theorem lookup_getD_lt {f : List (BlankNode × Nat)} {N : Nat} (h : ∀ e ∈ f, e.2 < N)
    (h0 : 0 < N) (b : BlankNode) : (f.lookup b).getD 0 < N := by
  induction f with
  | nil => simpa using h0
  | cons e f ih =>
    obtain ⟨c, v⟩ := e
    simp only [List.lookup]
    split
    · simpa using h _ (List.mem_cons_self ..)
    · exact ih fun e he => h e (List.mem_cons_of_mem _ he)

section
variable {r : CRegime} {g q : Graph} (hf : Fragment r g q)
  (hclash : r ≠ .simple → ∀ t ∈ (closureOf r g).toList, illTypedObj t = false)

local notation "Cm" => modelClosure r g q

/-- The term of a query blank node under a sort assignment. -/
def qmap (C : List Triple) (σ : BlankNode → Nat) (b : BlankNode) : Term :=
  ((sortTerms C)[σ b]?).getD (.bnode b)

/-- The three cases of a query position under a satisfying assignment: a blank node and its
term; a constant among the sort terms, not a representative; a literal outside them, which
falls on a representative. -/
def PosCase (C : List Triple) (σ : BlankNode → Nat) (x : Term) (k : Nat) : Prop :=
  (∃ b, x = .bnode b ∧ (sortTerms C)[k]? = some (qmap C σ b)) ∨
  ((sortTerms C)[k]? = some x ∧ x.instantiate (qmap C σ) = x ∧ isRepTerm x = false) ∨
  (∃ l, x = .lit l ∧ Term.lit l ∉ sortTerms C ∧ ∃ y, (sortTerms C)[k]? = some y ∧ isRepTerm y = true)

include hf hclash in
theorem posCase {σ : BlankNode → Nat} (hσ : ∀ b, σ b < (sortTerms Cm).length) {t : Triple} (ht : t ∈ q)
    {x : Term} (hx : x = t.s ∨ x = t.p ∨ x = t.o) {k : Nat} (hk : (cand Cm).sden σ x = some k) :
    k < (sortTerms Cm).length ∧ PosCase Cm σ x k := by
  have hl := litsNormal hf hclash
  have hw := cand_wellFormed hl
  have hb : x.Basic := by
    obtain ⟨b1, b2, b3⟩ := hf.d2.2 t ht
    rcases hx with rfl | rfl | rfl <;> assumption
  have hd := sortTerms_nodup Cm
  cases x with
  | triple => exact absurd hb id
  | bnode b =>
    have hk' : k = σ b := by simpa [Presentation.sden] using hk.symm
    subst hk'
    refine ⟨hσ b, .inl ⟨b, rfl, ?_⟩⟩
    simp [qmap, List.getElem?_eq_getElem (hσ b)]
  | iri i =>
    have hi := query_iri_mem (r := r) (g := g) (mem_graphIris_pos ht hx)
    rw [cand_sden_iri hw σ hi] at hk
    cases hk
    refine ⟨sortIn_lt hi, .inr (.inl ⟨by rw [List.getElem?_eq_getElem (sortIn_lt hi),
      getElem_sortIn hi], rfl, ?_⟩)⟩
    cases h : isRepTerm (.iri i)
    · rfl
    · have h4 := hf.d4.1 i (List.mem_append_right _ (mem_atomIris_pos ht hx))
      rcases isRepTerm_iri h with rfl | rfl | rfl
      · exact absurd repPrefix_iri.1 h4.1
      · exact absurd rfl h4.2
      · exact absurd repPrefix_iri.2 h4.1
  | lit l =>
    have hlq : l ∈ atomLits q := mem_atomLits_pos ht hx
    by_cases hlD : Term.lit l ∈ sortTerms Cm
    · rw [cand_sden_lit hl σ hlD] at hk
      cases hk
      refine ⟨sortIn_lt hlD, .inr (.inl ⟨by rw [List.getElem?_eq_getElem (sortIn_lt hlD),
        getElem_sortIn hlD], rfl, ?_⟩)⟩
      cases h : isRepTerm (.lit l)
      · rfl
      · have h4 := hf.d4.2 l (List.mem_append_right _ hlq)
        exact absurd (repPrefix_lit l (by simpa using isRepTerm_lit h)) h4
    · have hden : litDenotes l = true := by
        cases hn : litDenotes l
        · simp [Presentation.sden, hn] at hk
        · rfl
      have hn : litNormal l = true := by
        cases l with
        | typed => exact hden
        | lang s t' => simp [litNormal, hf.d3 _ (List.mem_append_right _ hlq) t' rfl]
        | dirLang s t' d => simp [litNormal, hf.d3 _ (List.mem_append_right _ hlq) t' rfl]
      simp only [Presentation.sden, hden, if_true, normLit_of_normal hn, Option.some.injEq] at hk
      subst hk
      unfold Presentation.sortOfLit
      rw [if_pos hn, cand_overrides_lookup, if_neg hlD, Option.getD_none]
      have h7 : 7 ≤ (sortTerms Cm).length := by unfold sortTerms; simp [fixedTerms]
      have hfix : ∀ k, k < 7 → ∃ y, (sortTerms Cm)[k]? = some y ∧ isRepTerm y = true := fun k hk =>
        ⟨fixedTerms[k], by rw [List.getElem?_eq_getElem (by omega), fixed_getElem _ k hk],
          isRepTerm_of_fixed (List.getElem_mem _)⟩
      have hdef : (cand Cm).defaultOf (kindOfLit l) < 7 := by
        cases kindOfLit l <;> simp [Presentation.defaultOf, cand]
      exact ⟨by omega, .inr (.inr ⟨l, rfl, hlD, hfix _ hdef⟩)⟩

include hf in
/-- The terms of a satisfied query triple form a triple of `C_m`. -/
theorem triple_image {σ : BlankNode → Nat} {t : Triple} (h : (cand Cm).sHolds σ t = true) :
    ∃ a b c, (cand Cm).sden σ t.s = some a ∧ (cand Cm).sden σ t.p = some b ∧
      (cand Cm).sden σ t.o = some c ∧ ∃ u ∈ Cm, (sortTerms Cm)[a]? = some u.s ∧
        (sortTerms Cm)[b]? = some u.p ∧ (sortTerms Cm)[c]? = some u.o := by
  unfold Presentation.sHolds at h
  split at h
  · rename_i a b c ha hb hc
    refine ⟨a, b, c, ha, hb, hc, ?_⟩
    simp only [Bool.and_eq_true, List.contains_iff_mem] at h
    obtain ⟨u, hu, he⟩ := mem_ext h.2
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    refine ⟨u, hu, ?_, ?_, ?_⟩ <;>
      rw [List.getElem?_eq_getElem (sortIn_lt (by first | exact mem_D_s hu | exact mem_D_p hu |
        exact mem_D_o hu))] <;>
      simp only [Option.some.injEq] <;>
      first | exact getElem_sortIn (mem_D_s hu) | exact getElem_sortIn (mem_D_p hu) |
        exact getElem_sortIn (mem_D_o hu)
  · cases h

omit hf in
/-- A position in the first two cases is its instance; a representative there is a blank node's. -/
theorem posResolve {σ : BlankNode → Nat} {x : Term} {k : Nat} {y : Term}
    (hc : PosCase Cm σ x k) (hy : (sortTerms Cm)[k]? = some y)
    (h3 : ¬ ∃ l, x = .lit l ∧ Term.lit l ∉ sortTerms Cm) :
    y = x.instantiate (qmap Cm σ) ∧
      (isRepTerm y = true → ∃ b, x = .bnode b ∧ isRepTerm (qmap Cm σ b) = true) := by
  rcases hc with ⟨b, rfl, hb⟩ | ⟨hx, hi, hr⟩ | ⟨l, rfl, hl, -⟩
  · rw [hy, Option.some.injEq] at hb
    subst hb
    exact ⟨rfl, fun h => ⟨b, rfl, h⟩⟩
  · rw [hy, Option.some.injEq] at hx
    subst hx
    exact ⟨hi.symm, fun h => by rw [hr] at h; cases h⟩
  · exact absurd ⟨l, rfl, hl⟩ h3

include hf hclash in
-- @tg: implements:: [[openspec:entailment-decision#Decision completeness]] {note: "build_queryFails"}
/-- When the query has no instance in `C_g`, no assignment satisfies it in the candidate. -/
theorem queryFails (hinst : findInstance (closureOf r g) q = none) : (cand Cm).QueryFails q := by
  intro f hfa
  have h7 : 7 ≤ (sortTerms Cm).length := by unfold sortTerms; simp [fixedTerms]
  have hσ : ∀ b, Presentation.asFun f b < (sortTerms Cm).length := fun b =>
    lookup_getD_lt (fun e he => by
      have := assignments_vals hfa e he
      simp only [Presentation.irSorts, List.mem_filter, List.mem_range] at this
      simpa using this.1) (by omega) b
  apply Classical.byContradiction
  intro hno
  have hall : ∀ t ∈ q, (cand Cm).sHolds (Presentation.asFun f) t = true := fun t ht => by
    cases h : (cand Cm).sHolds (Presentation.asFun f) t
    · exact absurd ⟨t, Graph.mem_toList.2 ht, h⟩ hno
    · rfl
  -- the image of a query triple, with the case of each position
  have img : ∀ t ∈ q, ∃ u ∈ Cm, ∃ a b c,
      PosCase Cm (Presentation.asFun f) t.s a ∧ PosCase Cm (Presentation.asFun f) t.p b ∧ PosCase Cm (Presentation.asFun f) t.o c ∧
      (sortTerms Cm)[a]? = some u.s ∧ (sortTerms Cm)[b]? = some u.p ∧
      (sortTerms Cm)[c]? = some u.o := by
    intro t ht
    obtain ⟨a, b, c, ha, hb, hc, u, hu, h1, h2, h3⟩ := triple_image hf (hall t ht)
    exact ⟨u, hu, a, b, c, (posCase hf hclash hσ ht (.inl rfl) ha).2,
      (posCase hf hclash hσ ht (.inr (.inl rfl)) hb).2,
      (posCase hf hclash hσ ht (.inr (.inr rfl)) hc).2, h1, h2, h3⟩
  -- an IRI position resolves to itself
  have iriPos : ∀ {i : IRI} {k : Nat} {y : Term}, PosCase Cm (Presentation.asFun f) (.iri i) k →
      (sortTerms Cm)[k]? = some y → y = .iri i := by
    intro i k y hc hy
    rcases hc with ⟨b, hb, -⟩ | ⟨hx, -, -⟩ | ⟨l, hl, -⟩
    · cases hb
    · rw [hy, Option.some.injEq] at hx; exact hx
    · cases hl
  -- D11 on a triple with a representative and a query predicate
  have d11b : ∀ {t : Triple}, t ∈ q → ∀ {u : Triple}, u ∈ Cm → hasRep u = true →
      ∀ {p : IRI}, t.p = .iri p → u.p = .iri p → r ≠ .simple ∧ isVocab p = true := by
    intro t ht u hu hr p htp hup
    refine hf.d11.2 u hu hr p hup (List.mem_filterMap.2 ⟨t, Graph.mem_toList.2 ht, ?_⟩)
    simp [htp]
  -- step 1: no query literal falls outside the sort terms
  have noOut : ∀ t ∈ q, ∀ x, (x = t.s ∨ x = t.p ∨ x = t.o) →
      ¬ ∃ l, x = .lit l ∧ Term.lit l ∉ sortTerms Cm := by
    rintro t ht x hx ⟨l, rfl, hlD⟩
    have hr : r = .simple := by
      apply Classical.byContradiction
      intro hr
      obtain ⟨u, hu, huo⟩ := hf.d6 hr l (List.mem_append_right _ (mem_atomLits_pos ht hx))
      exact hlD (mem_sortTerms.2 (.inr (huo ▸ (mem_termsAt (data_sub (r := r) (q := q)
        (Graph.mem_toList.1 hu))).2.2)))
    have hwf := hf.d1 hr t (Graph.mem_toList.2 ht)
    obtain ⟨p, hp⟩ : ∃ p, t.p = .iri p := by
      unfold Triple.WellFormed at hwf
      cases hq : t.p with
      | iri p => exact ⟨p, rfl⟩
      | _ => simp [hq, Term.isPredicate] at hwf
    obtain ⟨u, hu, a, b, c, ca, cb, cc, h1, h2, h3⟩ := img t ht
    have hup : u.p = .iri p := iriPos (hp ▸ cb) h2
    have hrep : hasRep u = true := by
      have rep3 : ∀ {k : Nat} {y : Term}, PosCase Cm (Presentation.asFun f) (.lit l) k →
          (sortTerms Cm)[k]? = some y → isRepTerm y = true := by
        intro k y hc hy
        rcases hc with ⟨b, hb, -⟩ | ⟨hx', -, -⟩ | ⟨l', hl', -, y', hy', hr'⟩
        · cases hb
        · rw [hy, Option.some.injEq] at hx'; subst hx'; exact absurd hlD (by
            intro h; exact h (by
              rw [← List.getElem?_eq_some_iff.mp hy |>.2]
              exact List.getElem_mem _))
        · rw [hy, Option.some.injEq] at hy'; subst hy'; exact hr'
      rcases hx with h | h | h
      · simp [hasRep, rep3 (h ▸ ca) h1]
      · simp [hasRep, rep3 (h ▸ cb) h2]
      · simp [hasRep, rep3 (h ▸ cc) h3]
    exact (d11b ht hu hrep hp hup).1 hr
  -- step 2: no query blank node falls on a representative
  have noRep : ∀ bn ∈ queryBnodes q, isRepTerm (qmap Cm (Presentation.asFun f) bn) = false := by
    intro bn hbn
    obtain ⟨t, ht, ⟨hpos, p, hp, hcond⟩⟩ := hf.d9 bn hbn
    have ht' := Graph.mem_toList.1 ht
    obtain ⟨u, hu, a, b, c, ca, cb, cc, h1, h2, h3⟩ := img t ht'
    have hup : u.p = .iri p := iriPos (hp ▸ cb) h2
    cases hrb : isRepTerm (qmap Cm (Presentation.asFun f) bn)
    · rfl
    · have hrep : hasRep u = true := by
        rcases hpos with hs | ho
        · have := (posResolve (hs ▸ ca) h1 (noOut t ht' _ (.inl hs.symm))).1
          simp [hasRep, this, Term.instantiate, hrb]
        · have := (posResolve (ho ▸ cc) h3 (noOut t ht' _ (.inr (.inr ho.symm)))).1
          simp [hasRep, this, Term.instantiate, hrb]
      have := d11b ht' hu hrep hp hup
      rcases hcond with hs | ⟨hv, -⟩
      · exact absurd hs this.1
      · rw [hv] at this; cases this.2
  -- step 3: every query triple, instantiated, is in C_g
  refine findInstance_none hinst ⟨qmap Cm (Presentation.asFun f), fun t ht => ?_⟩
  obtain ⟨u, hu, a, b, c, ca, cb, cc, h1, h2, h3⟩ := img t ht
  obtain ⟨es, rs⟩ := posResolve ca h1 (noOut t ht _ (.inl rfl))
  obtain ⟨ep, rp⟩ := posResolve cb h2 (noOut t ht _ (.inr (.inl rfl)))
  obtain ⟨eo, ro⟩ := posResolve cc h3 (noOut t ht _ (.inr (.inr rfl)))
  have bq : ∀ {x : Term}, (x = t.s ∨ x = t.p ∨ x = t.o) → ∀ {bn}, x = .bnode bn →
      bn ∈ queryBnodes q := by
    intro x hx bn hb
    refine List.mem_flatMap.2 ⟨t, Graph.mem_toList.2 ht, ?_⟩
    rcases hx with h | h | h <;> rw [hb] at h <;>
      simp [Triple.bnodes, ← h, Term.bnodes]
  have nr : ∀ {x y : Term}, (x = t.s ∨ x = t.p ∨ x = t.o) →
      (isRepTerm y = true → ∃ bn, x = .bnode bn ∧ isRepTerm (qmap Cm (Presentation.asFun f) bn) = true) →
      isRepTerm y = false := by
    intro x y hx hxy
    cases h : isRepTerm y
    · rfl
    · obtain ⟨bn, hb, hr⟩ := hxy h
      rw [noRep bn (bq hx hb)] at hr; cases hr
  have hnr : hasRep u = false := by
    simp [hasRep, nr (.inl rfl) rs, nr (.inr (.inl rfl)) rp, nr (.inr (.inr rfl)) ro]
  have := hf.d11.1 u hu hnr
  have hu' : u = t.instantiate (qmap Cm (Presentation.asFun f)) := by
    cases u; simp only [Triple.instantiate] at es ep eo ⊢; rw [es, ep, eo]
  rw [hu'] at this
  exact Array.mem_toList_iff.1 this

end

/-! ## The theorems -/

section
variable {r : CRegime} {g q : Graph}

theorem clashStep_error {T : Trace} {U : List Term} (hT : Inv (rulesOf r) g U T) {e : String}
    (h : clashStep r g T = .error e) : r ≠ .simple → ∀ t ∈ T.concl.toList, illTypedObj t = false := by
  intro hr t ht
  unfold clashStep at h
  rw [if_neg hr] at h
  cases hfc : findClash T.concl with
  | none => exact findClash_none hfc t (Array.mem_toList_iff.1 ht)
  | some i =>
    rw [hfc] at h
    simp only [certifyClashP_accepted hT hfc] at h
    cases h

theorem queryStep_error (hf : Fragment r g q) {T : Trace} {U : List Term}
    (hT : Inv (rulesOf r) g U T) {e : String} (h : queryStep r g q T = .error e) :
    findInstance T.concl q = none := by
  unfold queryStep at h
  cases hfi : findInstance T.concl q with
  | none => rfl
  | some σ =>
    rw [hfi] at h
    simp only at h
    split at h
    · rename_i hc
      have hwf : queryWellFormed q = true :=
        List.all_eq_true.2 fun t ht => decide_eq_true (hf.d1 hc.1 t ht)
      rw [hc.2] at hwf; cases hwf
    · rw [certifyQueryP_accepted hT hfi] at h
      cases h

-- @tg: implements:: [[openspec:entailment-decision#Decision completeness]] {note: "the candidate is accepted"}
/-- On the fragment, when `C_g` has no clash and no instance of the query, the candidate is
accepted within the budget the procedure gives it. -/
theorem candidate_accepted (hf : Fragment r g q)
    (hclash : r ≠ .simple → ∀ t ∈ (closureOf r g).toList, illTypedObj t = false)
    (hinst : findInstance (closureOf r g) q = none) :
    checkCountermodel r g q (candidate r g q) ((candidate r g q).searchSize q) = .ok () := by
  have hl := litsNormal hf hclash
  have hw := cand_wellFormed hl
  exact checkCountermodel_ok hw (fun hr => (rdfFacts hf hr).rdfSorts hw)
    (fun hr => (rdfsFacts hf hr).rdfsSorts hw)
    (cand_dataHolds hw hl (fun t ht => data_sub ht) hf.d2.1)
    (queryFails hf hclash hinst) (Nat.le_refl _)

-- @tg: implements:: [[openspec:entailment-decision#Decision completeness]]
/-- On the fragment the procedure never returns UNKNOWN. -/
theorem decideEntailment_complete (hf : Fragment r g q) (s : String) (b : Bool) :
    decideEntailment r g q ≠ .unknown s b := by
  have hT := inv_saturate (rulesOK_rulesOf r) g
  intro h
  unfold decideEntailment decideWithin at h
  simp only [Limits.over, Bool.false_eq_true, ite_false] at h
  split at h
  · cases h
  · rename_i e hc
    split at h
    · cases h
    · rename_i e₁ hq
      have hclash := clashStep_error hT hc
      have hinst := queryStep_error hf hT hq
      unfold modelStep at h
      rw [candidate_accepted hf hclash hinst] at h
      cases h

/-- On the fragment, entailment holds exactly when the procedure proves it or finds the data
inconsistent. -/
theorem entails_iff_proven (hf : Fragment r g q) :
    Entails r g q ↔
      (∃ c, decideEntailment r g q = .proven c) ∨ (∃ c, decideEntailment r g q = .inconsistent c) := by
  constructor
  · intro he
    cases h : decideEntailment r g q with
    | proven c => exact .inl ⟨c, rfl⟩
    | inconsistent c => exact .inr ⟨c, rfl⟩
    | refuted P => exact absurd he (decideEntailment_refuted h)
    | unknown s b => exact absurd h (decideEntailment_complete hf s b)
  · rintro (⟨c, h⟩ | ⟨c, h⟩)
    · exact decideEntailment_proven h
    · exact decideEntailment_inconsistent_entails h

end

end LeanRDF.Decide
