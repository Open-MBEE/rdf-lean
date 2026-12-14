import LeanRDFSparql
import LeanRDFDecide

/-!
# SPARQL over a certified closure

Under an entailment regime (SPARQL 1.1 Entailment Regimes §2–§4) the proven evaluator runs over
the closure of the active graph instead of the graph: the saturation of `leanrdf-decide` under
the regime's rules followed by the domain rules `R` (F14). Every triple of the closure is
derivable (`saturate_sound`), so it is entailed under the regime and `R`:

- `closure_entails`: a graph whose instance lies in the closure is entailed;
- `bgp_entailed`: every solution of a basic graph pattern over the closure instantiates the
  pattern to a graph the data entails;
- `positive_entailed`: the same for every solution of a join, union and filter of basic graph
  patterns;
- `regimeRows_answer`: the rows are the algebra's answer over the dataset whose default graph is
  the regime graph: the closure, less its triple-term triples when the data has none
  (`regimeGraph`, a subset of the closure, `regime_default_sub`).

These are soundness theorems: they say nothing about the answers the closure misses. Completeness
is in `Complete.lean`, on a fragment.
-/

namespace LeanRDF.SparqlEntail

open LeanRDF.Sparql LeanRDF.Decide Model

/-! ## The closure -/

/-- The closure of `g` under regime `r` and domain rules `R`, as an array of triples. -/
def closure (r : CRegime) (R : List Rule) (g : Graph) : Array Triple :=
  (saturate (rulesUnder r R) g).concl

/-- With no domain rules, the closure is `closureOf` of the decision procedure. -/
theorem closure_nil (r : CRegime) (g : Graph) : closure r [] g = closureOf r g := by
  simp [closure, closureOf, rulesUnder]

/-- The data is in its closure. -/
theorem data_mem_closure {r : CRegime} {R : List Rule} {g : Graph} {t : Triple} (h : t ∈ g) :
    t ∈ closure r R g :=
  mem_saturate h

/-- With no domain rules, entailment under them is entailment under the regime. -/
theorem entailsUnder_nil {r : CRegime} {g q : Graph} : EntailsUnder r [] g q ↔ Entails r g q := by
  cases r
  · exact Graph.simpleEntailsUnder_nil
  · exact Graph.rdfEntailsUnder_nil
  · exact Graph.rdfsEntailsUnder_nil

-- @tg: implements:: [[openspec:sparql-entailment#Certified closure]]
/-- Every graph with an instance in the closure is entailed by the data under the regime and the
domain rules. Its blank nodes are existential (RDF 1.2 Semantics §5.3). Under simple entailment
the graph must be well-formed. -/
theorem closure_entails {r : CRegime} {R : List Rule} {g q : Graph}
    (hok : RulesOK (rulesUnder r R) = true) (μ : BlankNode → Term)
    (h : ∀ t ∈ q, t.instantiate μ ∈ closure r R g)
    (hwf : r = .simple → ∀ t ∈ q, t.WellFormed) : EntailsUnder r R g q := by
  have hd : ∀ t ∈ q, Derives (rulesUnder r R) g (t.instantiate μ) :=
    fun t ht => saturate_sound hok (h t ht)
  cases r with
  | simple =>
    exact fun I hR hg => Derives.satisfies_graph_wf
      (rulesUnder_sound (C := fun _ => True) (fun _ hr => absurd hr List.not_mem_nil)) μ
      (hwf rfl) hd I ⟨trivial, hR⟩ hg
  | rdf =>
    exact fun I hI hR hg => Derives.satisfies_graph (rulesUnder_sound rdfRules_sound) μ hd
      I.toSimpleInterp ⟨hI.toRDFCore, hR⟩ (fun _ hx => RDFConditions.IP_IR hI hx) hg
  | rdfs =>
    exact fun I hI hR hg => Derives.satisfies_graph (rulesUnder_sound rdfsRules_sound) μ hd
      I.toSimpleInterp ⟨hI.toCore, hR⟩ (fun _ hx => hI.1.IP_IR hx) hg

/-- Every triple of the closure is entailed by the data (well-formed, under simple entailment). -/
theorem closure_entails_triple {r : CRegime} {R : List Rule} {g : Graph}
    (hok : RulesOK (rulesUnder r R) = true) {t : Triple} (ht : t ∈ closure r R g)
    (hwf : r = .simple → t.WellFormed) : EntailsUnder r R g (Graph.singleton t) :=
  closure_entails hok (fun b => .bnode b)
    (fun u hu => by rw [Graph.mem_singleton] at hu; subst hu; simpa using ht)
    (fun hs u hu => by rw [Graph.mem_singleton] at hu; subst hu; exact hwf hs)

/-! ## Basic graph patterns -/

-- @tg: implements:: [[openspec:sparql-entailment#Regime soundness]] {note: "basic graph patterns"}
/-- Soundness for basic graph patterns: a solution `μ` of `tps` over a graph `G` inside the
closure is the projection of a full mapping `ν` that sends every triple pattern into the
closure, and the data entails the instantiated pattern under the regime and the domain rules
(SPARQL 1.1 Entailment Regimes §2, the condition `SG ⊨ P(μ)`). -/
theorem bgp_entailed {r : CRegime} {R : List Rule} {g G : Graph}
    (hok : RulesOK (rulesUnder r R) = true) (hG : ∀ t ∈ G, t ∈ closure r R g)
    (hwf : r = .simple → ∀ t ∈ closure r R g, t.WellFormed)
    {tps : List TriplePattern} {μ : Mapping} (h : μ ∈ Spec.bgp G tps) :
    ∃ ν : Mapping, μ = ν.restrict (visibleVars tps) ∧
      (∀ tp ∈ tps, ∃ t, tp.inst ν = some t ∧ t ∈ closure r R g) ∧
      EntailsUnder r R g (Graph.ofList (tps.filterMap (·.inst ν))) := by
  unfold Spec.bgp at h
  obtain ⟨ν, hν, rfl⟩ := List.mem_map.1 h
  have hs := satisfies_iff.1 (List.mem_filter.1 hν).2
  have hin : ∀ tp ∈ tps, ∃ t, tp.inst ν = some t ∧ t ∈ closure r R g := fun tp htp => by
    obtain ⟨t, ht, hGt⟩ := hs tp htp
    exact ⟨t, ht, hG t hGt⟩
  have hmem : ∀ t ∈ Graph.ofList (tps.filterMap (·.inst ν)), t ∈ closure r R g := by
    intro t ht
    obtain ⟨tp, htp, hi⟩ := List.mem_filterMap.1 (Graph.mem_ofList.1 ht)
    obtain ⟨t', ht', hc⟩ := hin tp htp
    rw [hi] at ht'; cases ht'; exact hc
  refine ⟨ν, rfl, hin, closure_entails hok (fun b => .bnode b) (fun t ht => ?_) ?_⟩
  · simpa using hmem t ht
  · exact fun hr t ht => hwf hr t (hmem t ht)

/-! ## Join, union and filter -/

/-- The positive patterns: basic graph patterns combined by join, union and filter. Their
solutions only grow with the graph, so soundness carries over from the basic graph patterns. -/
def Positive : Pattern → Prop
  | .bgp _ => True
  | .join a b => Positive a ∧ Positive b
  | .union a b => Positive a ∧ Positive b
  | .filter _ a => Positive a
  | _ => False

/-- A mapping backed by entailed instances of the basic graph patterns of a positive pattern:
for a basic graph pattern, the projection of a full mapping whose instance of the pattern the
data entails; for a join, the merge of two compatible backed mappings; for a union, one backed
by a branch; for a filter, one backed by its pattern. -/
inductive Entailed (r : CRegime) (R : List Rule) (g : Graph) : Pattern → Mapping → Prop
  | bgp {tps : List TriplePattern} (ν : Mapping) :
      (∀ tp ∈ tps, ∃ t, tp.inst ν = some t) →
      EntailsUnder r R g (Graph.ofList (tps.filterMap (·.inst ν))) →
      Entailed r R g (.bgp tps) (ν.restrict (visibleVars tps))
  | join {a b : Pattern} {μ ν : Mapping} : Entailed r R g a μ → Entailed r R g b ν →
      μ.Compatible ν → Entailed r R g (.join a b) (μ.merge ν)
  | unionL {a b : Pattern} {μ : Mapping} : Entailed r R g a μ → Entailed r R g (.union a b) μ
  | unionR {a b : Pattern} {μ : Mapping} : Entailed r R g b μ → Entailed r R g (.union a b) μ
  | filter {e : Expr} {a : Pattern} {μ : Mapping} : Entailed r R g a μ →
      Entailed r R g (.filter e a) μ

-- @tg: implements:: [[openspec:sparql-entailment#Regime soundness]] {note: "join, union and filter"}
/-- Soundness for positive patterns: every solution over a graph inside the closure is backed by entailed instances of its basic graph patterns. -/
theorem positive_entailed {r : CRegime} {R : List Rule} {g G : Graph}
    (hok : RulesOK (rulesUnder r R) = true) (hG : ∀ t ∈ G, t ∈ closure r R g)
    (hwf : r = .simple → ∀ t ∈ closure r R g, t.WellFormed) (D : Dataset) :
    ∀ (n : Nat) (P : Pattern) (μ : Mapping), Positive P → μ ∈ Spec.evalN n D G P →
      Entailed r R g P μ
  | 0, _, _, _, h => by simp [Spec.evalN] at h
  | n + 1, P, μ, hp, h => by
    cases P with
    | bgp tps =>
      obtain ⟨ν, rfl, hin, he⟩ := bgp_entailed hok hG hwf h
      exact .bgp ν (fun tp htp => (hin tp htp).imp fun _ h => h.1) he
    | join a b =>
      simp only [Spec.evalN, Spec.join, List.mem_flatMap, List.mem_filterMap] at h
      obtain ⟨μ₁, h₁, μ₂, h₂, hc⟩ := h
      split at hc
      · rename_i hcomp
        cases hc
        exact .join (positive_entailed hok hG hwf D n a μ₁ hp.1 h₁)
          (positive_entailed hok hG hwf D n b μ₂ hp.2 h₂) (Mapping.compatible_iff.1 hcomp)
      · cases hc
    | union a b =>
      simp only [Spec.evalN, List.mem_append] at h
      rcases h with h | h
      · exact .unionL (positive_entailed hok hG hwf D n a μ hp.1 h)
      · exact .unionR (positive_entailed hok hG hwf D n b μ hp.2 h)
    | filter e a =>
      simp only [Spec.evalN, List.mem_filter] at h
      exact .filter (positive_entailed hok hG hwf D n a μ hp h.1)
    | _ => exact absurd hp id

/-! ## The query dataset under a regime -/

/-- A dataset with its default graph replaced by the triples `C`; the named graphs unchanged. -/
def withDefault (C : Array Triple) (D : Dataset) : Dataset :=
  Dataset.ofList (C.toList.map (Quad.ofTriple · none) ++ D.toList.filter (·.g.isSome))

theorem mem_withDefault_default {C : Array Triple} {D : Dataset} {t : Triple} :
    t ∈ (withDefault C D).defaultGraph ↔ t ∈ C := by
  rw [Dataset.mem_defaultGraph, withDefault, Dataset.mem_ofList, List.mem_append]
  constructor
  · rintro (h | h)
    · obtain ⟨u, hu, e⟩ := List.mem_map.1 h
      rw [(Quad.ofTriple_inj.1 e).1] at hu
      exact Array.mem_toList_iff.1 hu
    · simp at h
  · intro h
    exact .inl (List.mem_map.2 ⟨t, Array.mem_toList_iff.2 h, rfl⟩)

/-- Every triple of the graph is basic: no triple term occurs in it. -/
def basicData (g : Graph) : Bool := g.toList.all fun t => decide t.Basic

-- @tg: implements:: [[openspec:sparql-entailment#Certified closure]] {note: "the graph queried"}
/-- The graph a regime query reads: the closure, without its triples with a triple term when the
data has none. Those are the RDF 1.2 axiomatic propositions (`<<( rdf:type rdf:type rdf:Property
)>> rdf:type rdfs:Proposition` and its consequences), which the SPARQL 1.1 regimes, over RDF 1.1,
do not have. They are entailed, so dropping them loses no soundness. -/
def regimeGraph (r : CRegime) (R : List Rule) (g : Graph) : Array Triple :=
  let C := closure r R g
  if basicData g then C.filter fun t => decide t.Basic else C

/-- The regime graph is inside the closure. -/
theorem regimeGraph_sub {r : CRegime} {R : List Rule} {g : Graph} {t : Triple}
    (h : t ∈ regimeGraph r R g) : t ∈ closure r R g := by
  unfold regimeGraph at h
  split at h
  · exact (Array.mem_filter.1 h).1
  · exact h

/-- A basic triple of the closure is in the regime graph. -/
theorem mem_regimeGraph {r : CRegime} {R : List Rule} {g : Graph} {t : Triple} (hb : t.Basic)
    (h : t ∈ closure r R g) : t ∈ regimeGraph r R g := by
  unfold regimeGraph
  split
  · exact Array.mem_filter.2 ⟨h, decide_eq_true hb⟩
  · exact h

/-- The rows of a query under regime `r` and domain rules `R`: the proven evaluator on the query's
own dataset (§13.2) with its default graph replaced by the regime graph of it. -/
def executeRegimeRows (r : CRegime) (R : List Rule) (D : Dataset) (sq : SQuery)
    (gs : List (IRI × Graph)) (q : Query) : List Mapping :=
  let Dq := queryDataset D sq.dataset gs
  Eval.runQuery (withDefault (regimeGraph r R Dq.defaultGraph) Dq) q

-- @tg: implements:: [[openspec:sparql-entailment#Regime soundness]] {note: "the rows"}
/-- The rows of a query under a regime are a correct answer of the algebra over the query's
dataset with its default graph replaced by the regime graph (§13.2, §18.5). That default graph is
inside the closure (`regime_default_sub`), so `bgp_entailed` and `positive_entailed` apply to it
with `g` the query's default graph. -/
theorem regimeRows_answer {r : CRegime} {R : List Rule} {D : Dataset} {sq : SQuery}
    {gs : List (IRI × Graph)} {q : Query} (_h : sq.toAlgebra = .ok q) :
    Spec.Answer (withDefault (regimeGraph r R (queryDataset D sq.dataset gs).defaultGraph)
      (queryDataset D sq.dataset gs)) q (executeRegimeRows r R D sq gs q) :=
  runQuery_answer _ q

/-- The default graph of a regime query is inside the closure of the query's default graph. -/
theorem regime_default_sub {r : CRegime} {R : List Rule} {D : Dataset} {t : Triple}
    (h : t ∈ (withDefault (regimeGraph r R D.defaultGraph) D).defaultGraph) :
    t ∈ closure r R D.defaultGraph :=
  regimeGraph_sub (mem_withDefault_default.1 h)

end LeanRDF.SparqlEntail
