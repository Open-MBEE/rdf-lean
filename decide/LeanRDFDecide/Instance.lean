import LeanRDFDecide.Saturate

/-!
# Instances of a query in a closure

A query's blank nodes are existential (RDF 1.2 Semantics §5.3): the query has an instance in a
set of triples when some mapping of its blank nodes to terms puts every query triple in the set.
`findInstance` searches for one by the join of `Saturate`, with every query triple as a body
pattern whose variables are the blank nodes. `findInstance_none` is its completeness.
-/

namespace LeanRDF.Decide

open Cert

/-- A query term as a pattern: blank nodes become variables named by their labels. -/
def queryPat : Term → Pat
  | .bnode b => .var b.label
  | .triple s p o => .triple (queryPat s) (queryPat p) (queryPat o)
  | t => .const t

/-- A query triple as a triple pattern. -/
def queryTPat (t : Triple) : TPat := ⟨queryPat t.s, queryPat t.p, queryPat t.o⟩

/-- The blank nodes of a term, inside triple terms too. -/
def Term.bnodes : Term → List BlankNode
  | .bnode b => [b]
  | .triple s p o => bnodes s ++ bnodes p ++ bnodes o
  | _ => []

/-- The blank nodes of a triple. -/
def _root_.LeanRDF.Triple.bnodes (t : Triple) : List BlankNode := Term.bnodes t.s ++ Term.bnodes t.p ++ Term.bnodes t.o

/-- The blank nodes of a query. -/
def queryBnodes (q : Graph) : List BlankNode := q.toList.flatMap Triple.bnodes

theorem term_instantiate_eq {μ : BlankNode → Term} {τ : Subst} : ∀ (t : Term),
    (∀ b ∈ Term.bnodes t, μ b = τ b.label) → t.instantiate μ = (queryPat t).apply τ
  | .bnode b, h => h b (by simp [Term.bnodes])
  | .iri _, _ | .lit _, _ => rfl
  | .triple s p o, h => by
    simp only [Term.instantiate, queryPat, Pat.apply]
    rw [term_instantiate_eq s fun b hb => h b (by simp [Term.bnodes, hb]),
      term_instantiate_eq p fun b hb => h b (by simp [Term.bnodes, hb]),
      term_instantiate_eq o fun b hb => h b (by simp [Term.bnodes, hb])]

theorem triple_instantiate_eq {μ : BlankNode → Term} {τ : Subst} (t : Triple)
    (h : ∀ b ∈ t.bnodes, μ b = τ b.label) : t.instantiate μ = (queryTPat t).apply τ := by
  simp only [Triple.instantiate, queryTPat, TPat.apply]
  rw [term_instantiate_eq t.s fun b hb => h b (by simp [Triple.bnodes, hb]),
    term_instantiate_eq t.p fun b hb => h b (by simp [Triple.bnodes, hb]),
    term_instantiate_eq t.o fun b hb => h b (by simp [Triple.bnodes, hb])]

/-- An instance of `q` in `C`, as a substitution of its blank-node labels. -/
def findInstance (C : Array Triple) (q : Graph) : Option PSubst :=
  ((joinBody C [] (q.toList.map queryTPat)).head?).map (·.1)

/-- A found instance puts every query triple in `C`. -/
theorem findInstance_some {C : Array Triple} {q : Graph} {σ : PSubst} (h : findInstance C q = some σ) :
    ∀ t ∈ q, (queryTPat t).apply σ.toSubst ∈ C := by
  unfold findInstance at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨ts, hts, hm⟩ := joinBody_sound (List.mem_of_head? hx)
  intro t ht
  obtain ⟨u, hu, hfit⟩ := (matchBody_spec hm).2 (queryTPat t)
    (List.mem_map.2 ⟨t, Graph.mem_toList.2 ht, rfl⟩)
  rw [hfit.apply]
  exact premiseTriples_mem hts u hu

/-- Completeness of the search: when it finds nothing, no mapping of the query's blank nodes puts
every query triple in `C`. -/
theorem findInstance_none {C : Array Triple} {q : Graph} (h : findInstance C q = none) :
    ¬ ∃ μ : BlankNode → Term, ∀ t ∈ q, t.instantiate μ ∈ C := by
  rintro ⟨μ, hμ⟩
  let τ : Subst := fun n => μ ⟨n⟩
  have hb : ∀ b ∈ q.toList.map queryTPat, b.apply τ ∈ C := by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hb
    rw [← triple_instantiate_eq t fun _ _ => rfl]
    exact hμ t (Graph.mem_toList.1 ht)
  obtain ⟨x, hx, -⟩ := joinBody_complete hb (Agrees.nil τ)
  unfold findInstance at h
  rw [Option.map_eq_none_iff, List.head?_eq_none_iff] at h
  rw [h] at hx
  exact absurd hx List.not_mem_nil

end LeanRDF.Decide
