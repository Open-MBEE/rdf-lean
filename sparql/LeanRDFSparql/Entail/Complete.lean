import LeanRDFSparql.Entail.Closure

/-!
# Completeness on the fragment

The closure misses entailed triples in general: under RDFS, `ex:new rdf:type rdfs:Resource` is
entailed for every IRI, and the axiomatic triples are infinite. The W3C regimes therefore restrict
answers to a finite vocabulary (SPARQL 1.1 Entailment Regimes §4.1, the conditions on answers).
Here the vocabulary is the terms of the closure, `vocab r g`, and the closure is complete for
it when `VocabComplete r g` holds: the regime is RDF or RDFS, there are no domain rules, and the
conditions D2 to D11 of the decision procedure's fragment hold for every ground triple over the
vocabulary at once. The decision procedure's completeness (`candidate_accepted`) then gives:

- `closure_complete`: a triple over the vocabulary is entailed exactly when it is in the closure;
- `bgp_complete`: a mapping whose instance of a basic graph pattern is entailed and over the
  vocabulary is a solution over the closure.

With `bgp_entailed` this makes the solutions of a basic graph pattern over the closure the
regime's solutions within the vocabulary, so operators that read absence (`MINUS`,
`NOT EXISTS`, `OPTIONAL`, aggregates) are computed on the right sets. `VocabComplete` is decided
by `vocabComplete?`, once per graph: D8 and D11 are checked on a probe whose seeds cover every
IRI of the vocabulary, and carry over to each triple by the monotonicity of saturation.
-/

namespace LeanRDF.SparqlEntail

open LeanRDF.Sparql LeanRDF.Decide Model Canonical Vocab

/-! ## Saturation is monotone -/

/-- A larger graph has a larger closure. -/
theorem saturate_mono {rules : List Rule} (hok : RulesOK rules = true) {g h : Graph}
    (hsub : ∀ t ∈ g, t ∈ h) {t : Triple} (ht : t ∈ (saturate rules g).concl) :
    t ∈ (saturate rules h).concl := by
  have hd := saturate_sound hok ht
  clear ht
  induction hd with
  | fact hu => exact mem_saturate (hsub _ hu)
  | apply r σ hr hg _ ih =>
    exact saturate_closed hok hr (fun gd hgd => Guard.check_complete (hg gd hgd)) ih

/-! ## The vocabulary and the probe -/

/-- The closure of the decision procedure, as a graph. -/
def closureGraph (r : CRegime) (g : Graph) : Graph := Graph.ofList (closureOf r g).toList

/-- The vocabulary of a regime query: the terms at the positions of the closure. -/
def vocab (r : CRegime) (g : Graph) : List Term := positions (closureGraph r g)

/-- A basic triple over the vocabulary. -/
def OverVocab (r : CRegime) (g : Graph) (t : Triple) : Prop :=
  t.s ∈ vocab r g ∧ t.p ∈ vocab r g ∧ t.o ∈ vocab r g ∧ t.Basic

/-- The probe: one triple `⟨i, i, i⟩` per IRI of the closure, so that its seeds name every IRI
of the vocabulary and its predicates are all of them. -/
def probeOf (C : Graph) : Graph :=
  Graph.ofList ((atomIris C).map fun i => ⟨.iri i, .iri i, .iri i⟩)

/-- The probe of the closure. -/
def probe (r : CRegime) (g : Graph) : Graph := probeOf (closureGraph r g)

-- @tg: implements:: [[openspec:sparql-entailment#Completeness on the fragment]] {note: "the condition"}
/-- The condition under which the closure holds every entailed triple over its vocabulary: the
regime is RDF or RDFS, the data is basic, the closure is ground, the conditions D3 to D7 of the decision
procedure hold with the closure in place of the query, D8 and D11 hold for the probe, and the
closure has no clash. -/
structure VocabComplete (r : CRegime) (g : Graph) : Prop where
  regime : r ≠ .simple
  basic : ∀ t ∈ g.toList, t.Basic
  ground : ∀ t ∈ (closureOf r g).toList, t.bnodes = []
  tags : D3 g (closureGraph r g)
  reps : D4 g (closureGraph r g)
  members : D5 r g (closureGraph r g)
  lits : D6 r g (closureGraph r g)
  iris : D7 r g (closureGraph r g)
  d8 : D8 r (modelClosure r g (probe r g)).toArray
  d11 : D11 r (closureOf r g) (modelClosure r g (probe r g)) (probe r g)
  consistent : ∀ t ∈ (closureOf r g).toList, illTypedObj t = false

/-- The conditions of `VocabComplete` on a precomputed closure `C`, with their names, decided in
order. -/
def vocabChecks (r : CRegime) (g : Graph) (C : Array Triple) : List (String × Bool) :=
  let CG := Graph.ofList C.toList
  let P := probeOf CG
  let Cm := modelClosure r g P
  [("the regime is rdf or rdfs", decide (r ≠ .simple)),
   ("D2: no triple term in the data", g.toList.all fun t => decide t.Basic),
   ("no blank node in the closure", C.toList.all fun t => t.bnodes.isEmpty),
   ("D3: every language tag is lowercase", decide (D3 g CG)),
   ("D4: no representative IRI or lexical form", decide (D4 g CG)),
   ("D5: every rdf:_n is a container IRI used as a predicate of the data", decide (D5 r g CG)),
   ("D6: every literal is the object of a triple of the data", decide (D6 r g CG)),
   ("D7: every IRI occurs in the data or the axioms", decide (D7 r g CG)),
   ("D8: the datatype classes hold only their literals", decide (D8 r Cm.toArray)),
   ("D11: the representatives add no fact to the data's terms", decide (D11 r C Cm P)),
   ("the closure has no clash", C.toList.all fun t => !illTypedObj t)]

/-- The first condition of `VocabComplete` that fails on the closure `C`, if any. -/
def vocabFailure (r : CRegime) (g : Graph) (C : Array Triple) : Option String :=
  ((vocabChecks r g C).find? (!·.2)).map (·.1)

/-- `VocabComplete`, decided on the closure `C` (which must be `closureOf r g`). -/
def vocabComplete? (r : CRegime) (g : Graph) (C : Array Triple) : Bool :=
  (vocabFailure r g C).isNone

theorem vocabComplete?_iff {r : CRegime} {g : Graph} :
    vocabComplete? r g (closureOf r g) = true ↔ VocabComplete r g := by
  simp only [vocabComplete?, vocabFailure, Option.isNone_iff_eq_none, Option.map_eq_none_iff,
    List.find?_eq_none, vocabChecks, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.all_eq_true, List.isEmpty_iff, Bool.not_eq_eq_eq_not, Bool.not_true, Bool.not_eq_false,
    decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-! ## From the vocabulary to one triple -/

theorem mem_positions {G : Graph} {x : Term} :
    x ∈ positions G ↔ ∃ u ∈ G, x = u.s ∨ x = u.p ∨ x = u.o := by
  simp [positions, List.mem_flatMap, Graph.mem_toList]

theorem positions_singleton {t : Triple} {x : Term} :
    x ∈ positions (Graph.singleton t) ↔ x = t.s ∨ x = t.p ∨ x = t.o := by
  rw [mem_positions]
  constructor
  · rintro ⟨u, hu, hx⟩; rw [Graph.mem_singleton] at hu; subst hu; exact hx
  · intro hx; exact ⟨t, Graph.mem_singleton.2 rfl, hx⟩

theorem graphAtoms_mono {q q' : Graph} (h : ∀ x ∈ positions q, x ∈ positions q') :
    ∀ a ∈ graphAtoms q, a ∈ graphAtoms q' := by
  intro a ha
  unfold graphAtoms at ha ⊢
  obtain ⟨x, hx, hax⟩ := List.mem_flatMap.1 ha
  exact List.mem_flatMap.2 ⟨x, h x hx, hax⟩

theorem atomIris_mono {q q' : Graph} (h : ∀ x ∈ positions q, x ∈ positions q') :
    ∀ i ∈ atomIris q, i ∈ atomIris q' := by
  intro i hi
  obtain ⟨a, ha, e⟩ := List.mem_filterMap.1 hi
  exact List.mem_filterMap.2 ⟨a, graphAtoms_mono h a ha, e⟩

theorem atomLits_mono {q q' : Graph} (h : ∀ x ∈ positions q, x ∈ positions q') :
    ∀ l ∈ atomLits q, l ∈ atomLits q' := by
  intro l hl
  obtain ⟨a, ha, e⟩ := List.mem_filterMap.1 hl
  exact List.mem_filterMap.2 ⟨a, graphAtoms_mono h a ha, e⟩

section
variable {r : CRegime} {g : Graph}

theorem mem_closureGraph {t : Triple} : t ∈ closureGraph r g ↔ t ∈ closureOf r g := by
  simp [closureGraph]

theorem over_positions {t : Triple} (ht : OverVocab r g t) :
    ∀ x ∈ positions (Graph.singleton t), x ∈ positions (closureGraph r g) := by
  intro x hx
  rcases positions_singleton.1 hx with rfl | rfl | rfl
  · exact ht.1
  · exact ht.2.1
  · exact ht.2.2.1

theorem bnodes_of_vocab (hv : VocabComplete r g) {x : Term} (hx : x ∈ vocab r g) :
    Term.bnodes x = [] := by
  obtain ⟨u, hu, e⟩ := mem_positions.1 hx
  have h := hv.ground u (Array.mem_toList_iff.2 (mem_closureGraph.1 hu))
  simp only [Triple.bnodes, List.append_eq_nil_iff] at h
  rcases e with rfl | rfl | rfl
  · exact h.1.1
  · exact h.1.2
  · exact h.2

theorem ground_of_vocab (hv : VocabComplete r g) {t : Triple} (ht : OverVocab r g t) :
    t.bnodes = [] := by
  simp [Triple.bnodes, bnodes_of_vocab hv ht.1, bnodes_of_vocab hv ht.2.1, bnodes_of_vocab hv ht.2.2.1]

theorem iri_of_vocab {i : IRI} (hx : Term.iri i ∈ vocab r g) : i ∈ atomIris (closureGraph r g) := by
  obtain ⟨u, hu, e⟩ := mem_positions.1 hx
  exact mem_atomIris_pos hu (by rcases e with h | h | h <;> simp [h])

theorem mem_probe_iri {i : IRI} (hi : i ∈ atomIris (closureGraph r g)) :
    (⟨.iri i, .iri i, .iri i⟩ : Triple) ∈ probe r g :=
  Graph.mem_ofList.2 (List.mem_map.2 ⟨i, hi, rfl⟩)

/-- The seeds of a triple over the vocabulary are among the seeds of the probe. -/
theorem seeds_sub (_hv : VocabComplete r g) {t : Triple} (ht : OverVocab r g t) {u : Triple}
    (hu : u ∈ seeds r (Graph.singleton t)) : u ∈ seeds r (probe r g) := by
  simp only [seeds, List.mem_append, List.mem_map] at hu ⊢
  rcases hu with h | ⟨i, hi, rfl⟩
  · exact .inl h
  · refine .inr ⟨i, ?_, rfl⟩
    have hb : (Graph.singleton t).Basic := fun w hw => by
      rw [Graph.mem_singleton] at hw; subst hw; exact ht.2.2.2
    have hi' := atomIris_mono (over_positions ht) i (Decide.atomIris_of_graphIris hb hi)
    exact mem_graphIris_pos (mem_probe_iri hi') (.inl rfl)

/-- The closure with the seeds of a triple over the vocabulary is inside the closure with the
seeds of the probe. -/
theorem modelClosure_sub (hv : VocabComplete r g) {t : Triple} (ht : OverVocab r g t) {u : Triple}
    (hu : u ∈ modelClosure r g (Graph.singleton t)) : u ∈ modelClosure r g (probe r g) := by
  unfold modelClosure at hu ⊢
  refine Array.mem_toList_iff.2 (saturate_mono (rulesOK_rulesOf r) (fun w hw => ?_)
    (Array.mem_toList_iff.1 hu))
  rcases Graph.mem_union.1 hw with h | h
  · exact Graph.mem_union.2 (.inl h)
  · exact Graph.mem_union.2 (.inr (Graph.mem_ofList.2 (seeds_sub hv ht (Graph.mem_ofList.1 h))))

-- @tg: implements:: [[openspec:sparql-entailment#Completeness on the fragment]] {note: "one triple"}
/-- Under `VocabComplete`, every triple over the vocabulary is in the decidable fragment. -/
theorem fragment_of_vocab (hv : VocabComplete r g) {t : Triple} (ht : OverVocab r g t) :
    Fragment r g (Graph.singleton t) := by
  have hpos := over_positions ht
  have hI := atomIris_mono hpos
  have hL := atomLits_mono hpos
  have appI : ∀ {P : IRI → Prop}, (∀ i ∈ atomIris g ++ atomIris (closureGraph r g), P i) →
      ∀ i ∈ atomIris g ++ atomIris (Graph.singleton t), P i := fun h i hi =>
    h i (by rcases List.mem_append.1 hi with h | h
            · exact List.mem_append_left _ h
            · exact List.mem_append_right _ (hI i h))
  have appL : ∀ {P : Literal → Prop}, (∀ l ∈ atomLits g ++ atomLits (closureGraph r g), P l) →
      ∀ l ∈ atomLits g ++ atomLits (Graph.singleton t), P l := fun h l hl =>
    h l (by rcases List.mem_append.1 hl with h | h
            · exact List.mem_append_left _ h
            · exact List.mem_append_right _ (hL l h))
  have hground := ground_of_vocab hv ht
  refine ⟨fun hs => absurd hs hv.regime, ⟨fun w hw => hv.basic w (Graph.mem_toList.2 hw), fun w hw => ?_⟩, appL hv.tags,
    ⟨appI hv.reps.1, appL hv.reps.2⟩, fun hr => appI (hv.members hr),
    fun hr => appL (hv.lits hr), fun hr i hi => hv.iris hr i (hI i hi), ?_, ?_,
    fun hs => absurd hs hv.regime, ⟨fun u hu hr => ?_, fun u hu hr p hp hq => ?_⟩⟩
  · rw [Graph.mem_singleton] at hw; subst hw; exact ht.2.2.2
  · intro hr u hu
    rw [List.toList_toArray] at hu
    exact hv.d8 hr u (by rw [List.toList_toArray]; exact modelClosure_sub hv ht hu)
  · intro b hb
    obtain ⟨w, hw, hbw⟩ := List.mem_flatMap.1 hb
    rw [Graph.mem_toList, Graph.mem_singleton] at hw; subst hw
    rw [hground] at hbw; exact absurd hbw List.not_mem_nil
  · exact hv.d11.1 u (modelClosure_sub hv ht hu) hr
  · refine hv.d11.2 u (modelClosure_sub hv ht hu) hr p hp ?_
    obtain ⟨w, hw, hpw⟩ := List.mem_filterMap.1 hq
    rw [Graph.mem_toList, Graph.mem_singleton] at hw; subst hw
    have htp : w.p = .iri p := by
      revert hpw; cases w.p <;> simp
    have hi : p ∈ atomIris (closureGraph r g) := iri_of_vocab (htp ▸ ht.2.1)
    exact List.mem_filterMap.2 ⟨_, Graph.mem_toList.2 (mem_probe_iri hi), rfl⟩

/-! ## The theorems -/

-- @tg: implements:: [[openspec:sparql-entailment#Completeness on the fragment]]
/-- Completeness of the closure on the fragment: under `VocabComplete`, a triple over the
vocabulary is entailed by the data under the regime exactly when it is in the closure. With
every triple of the closure over the vocabulary, the closure is the set of entailed triples over
it. -/
theorem closure_complete (hv : VocabComplete r g) {t : Triple} (ht : OverVocab r g t) :
    Entails r g (Graph.singleton t) ↔ t ∈ closureOf r g := by
  constructor
  · intro he
    refine Classical.byContradiction fun hn => ?_
    have hinst : findInstance (closureOf r g) (Graph.singleton t) = none := by
      cases h : findInstance (closureOf r g) (Graph.singleton t) with
      | none => rfl
      | some σ =>
        exfalso
        have hm := findInstance_some h t (Graph.mem_singleton.2 rfl)
        have e := triple_instantiate_eq (μ := fun b => .bnode b) (τ := σ.toSubst) t
          (fun b hb => by rw [ground_of_vocab hv ht] at hb; exact absurd hb List.not_mem_nil)
        rw [Triple.instantiate_bnode] at e
        rw [← e] at hm
        exact hn hm
    have hc := candidate_accepted (fragment_of_vocab hv ht) (fun _ => hv.consistent) hinst
    cases r with
    | simple => exact hv.regime rfl
    | rdf => exact checkCountermodel_sound_rdf hc he
    | rdfs => exact checkCountermodel_sound_rdfs hc he
  · intro hm
    have hok : RulesOK (rulesUnder r []) = true := by
      simpa [rulesUnder] using rulesOK_rulesOf r
    exact entailsUnder_nil.1 (closure_entails_triple hok (by rw [closure_nil]; exact hm)
      (fun hs => absurd hs hv.regime))

-- @tg: implements:: [[openspec:sparql-entailment#Completeness on the fragment]] {note: "basic graph patterns"}
/-- Completeness for basic graph patterns: under `VocabComplete`, a mapping of exactly the
pattern's variables whose instance of every triple pattern is over the vocabulary and entailed
gives a solution over every graph holding the basic triples of the closure, such as the regime
graph. With `bgp_entailed`, the solutions
over the closure are the regime's solutions within the vocabulary. -/
theorem bgp_complete (hv : VocabComplete r g) {G : Graph}
    (hG : ∀ t, t.Basic → t ∈ closureOf r g → t ∈ G)
    {tps : List TriplePattern} {ν : Mapping} (hdom : ∀ v, (ν.find? v).isSome ↔ v ∈ bgpVarList tps)
    (hent : ∀ tp ∈ tps, ∃ t, tp.inst ν = some t ∧ OverVocab r g t ∧ Entails r g (Graph.singleton t)) :
    ν.restrict (visibleVars tps) ∈ Spec.bgp G tps := by
  unfold Spec.bgp
  refine List.mem_map.2 ⟨ν, mem_spec_unprojected.2 ⟨fun v => by rw [hdom, mem_bgpVarList],
    satisfies_iff.2 fun tp htp => ?_⟩, rfl⟩
  obtain ⟨t, hi, ho, he⟩ := hent tp htp
  exact ⟨t, hi, hG t ho.2.2.2 ((closure_complete hv ho).1 he)⟩

end

end LeanRDF.SparqlEntail
