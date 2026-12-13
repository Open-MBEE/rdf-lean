import Std.Data.String.ToNat
import LeanRDFSparql.Ops

/-!
# The dataset of a query

A query's dataset clauses, `FROM` and `FROM NAMED`, replace the dataset it runs on (SPARQL 1.1
§13.2). `queryDataset D clauses graphs` builds that dataset from the graphs the clauses name,
already loaded: the default graph is the RDF merge of the `FROM` graphs, each renamed apart with
`renameApart k`, and each distinct `FROM NAMED` IRI names one graph. Loading is IO and stays
outside; this file is pure, and its theorems state §13.2 member by member.
-/

namespace LeanRDF.Sparql

open LeanRDF

/-- Rename a blank node into the `k`-th graph of a merge: the label gets the prefix `g{k}_`. -/
def renameApart (k : Nat) (b : BlankNode) : BlankNode := ⟨s!"g{k}_" ++ b.label⟩

/-- The distinct IRIs of the `FROM` clauses, in order. -/
def fromIris (cl : List (Bool × IRI)) : List IRI :=
  dedup (cl.filterMap fun c => if c.1 then none else some c.2)

/-- The distinct IRIs of the `FROM NAMED` clauses, in order. -/
def namedIris (cl : List (Bool × IRI)) : List IRI :=
  dedup (cl.filterMap fun c => if c.1 then some c.2 else none)

/-- The renaming index of the named graph `i`: after every `FROM` graph, so that no two graphs of
the query dataset share a blank node. -/
def namedIndex (cl : List (Bool × IRI)) (i : IRI) : Nat :=
  (fromIris cl).length + (namedIris cl).idxOf i

/-- The quads of the loaded graph `i`, renamed with `k`, in the graph `g`; none when `i` was not
loaded. -/
def clauseQuads (gs : List (IRI × Graph)) (i : IRI) (k : Nat) (g : Option Term) : List Quad :=
  match gs.lookup i with
  | some gr => gr.toList.map fun t => Quad.ofTriple (t.renameBNodes (renameApart k)) g
  | none => []

-- @tg: implements:: [[openspec:sparql-algebra#Query datasets]]
/-- The dataset of a query (SPARQL 1.1 §13.2). With no clause, `D`. Otherwise `D` is replaced:
the default graph is the merge of the `FROM` graphs, the `k`-th distinct one renamed with
`renameApart k`, and empty when there is none; each distinct `FROM NAMED` IRI `i` names its
graph, renamed with `namedIndex cl i`. `gs` holds the loaded graphs by IRI. -/
def queryDataset (D : Dataset) (cl : List (Bool × IRI)) (gs : List (IRI × Graph)) : Dataset :=
  if cl = [] then D
  else Dataset.ofList ((fromIris cl).zipIdx.flatMap (fun p => clauseQuads gs p.1 p.2 none) ++
    (namedIris cl).flatMap fun i => clauseQuads gs i (namedIndex cl i) (some (.iri i)))

/-! ## Lemmas -/

private theorem underscore_split : ∀ {a a' l l' : List Char}, '_' ∉ a → '_' ∉ a' →
    a ++ '_' :: l = a' ++ '_' :: l' → a = a' ∧ l = l'
  | [], [], _, _, _, _, h => by simp at h; exact ⟨rfl, h⟩
  | [], c :: a', _, _, _, h', h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) h'
  | c :: a, [], _, _, h₀, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (h.1 ▸ List.mem_cons_self) h₀
  | c :: a, c' :: a', _, _, h₀, h', h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨e, h⟩ := h
    have := underscore_split (fun m => h₀ (List.mem_cons_of_mem _ m))
      (fun m => h' (List.mem_cons_of_mem _ m)) h
    exact ⟨by rw [e, this.1], this.2⟩

private theorem underscore_not_mem_repr (k : Nat) : '_' ∉ (Nat.repr k).toList := by
  intro h
  rw [Nat.toList_repr] at h
  have := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  revert this; decide

-- @tg: implements:: [[openspec:sparql-algebra#Query datasets]] {note: "renameApart_injective"}
/-- Renaming apart is injective in the index and the blank node together: graphs renamed with
different indices share no blank node. -/
theorem renameApart_injective {k k' : Nat} {b b' : BlankNode}
    (h : renameApart k b = renameApart k' b') : k = k' ∧ b = b' := by
  have h := congrArg (fun b => b.label.toList) h
  simp only [renameApart, String.toList_append] at h
  have eg : (toString "g").toList = ['g'] := by decide
  have eu : (toString "_").toList = ['_'] := by decide
  have en : ∀ n : Nat, (toString n).toList = (Nat.repr n).toList := fun _ => rfl
  rw [eg, eu, en, en] at h
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and, List.append_assoc]
    at h
  obtain ⟨h₁, h₂⟩ := underscore_split (underscore_not_mem_repr k) (underscore_not_mem_repr k') h
  refine ⟨Nat.repr_injective (String.toList_injective h₁), ?_⟩
  cases b; cases b'; simp only [BlankNode.mk.injEq]; exact String.toList_injective h₂

theorem Quad.ofTriple_inj {t t' : Triple} {g g' : Option Term} :
    Quad.ofTriple t g = Quad.ofTriple t' g' ↔ t = t' ∧ g = g' := by
  cases t; cases t'; simp [Quad.ofTriple, and_assoc]

private theorem idxOf_of_getElem? {α : Type} [DecidableEq α] :
    ∀ {l : List α} {k : Nat} {a : α}, l.Nodup → l[k]? = some a → l.idxOf a = k
  | [], _, _, _, h => by simp at h
  | x :: l, 0, a, _, h => by simp at h; subst h; simp
  | x :: l, k + 1, a, hn, h => by
    simp only [List.getElem?_cons_succ] at h
    have hx : x ≠ a := by
      intro e; subst e; exact (List.nodup_cons.mp hn).1 (List.mem_of_getElem? h)
    rw [List.idxOf_cons, idxOf_of_getElem? (List.nodup_cons.mp hn).2 h]
    simp [hx]

private theorem mem_clauseQuads {q : Quad} {gs : List (IRI × Graph)} {i : IRI} {k : Nat}
    {g : Option Term} :
    q ∈ clauseQuads gs i k g ↔
      ∃ gr, gs.lookup i = some gr ∧ ∃ u ∈ gr, q = Quad.ofTriple (u.renameBNodes (renameApart k)) g := by
  unfold clauseQuads
  split <;> rename_i h <;> simp [h, eq_comm]

private theorem mem_queryDataset {D : Dataset} {cl : List (Bool × IRI)} {gs : List (IRI × Graph)}
    (h : cl ≠ []) {q : Quad} :
    q ∈ queryDataset D cl gs ↔
      (∃ p ∈ (fromIris cl).zipIdx, q ∈ clauseQuads gs p.1 p.2 none) ∨
      (∃ i ∈ namedIris cl, q ∈ clauseQuads gs i (namedIndex cl i) (some (.iri i))) := by
  simp [queryDataset, h]

/-! ## The theorems of §13.2 -/

-- @tg: implements:: [[openspec:sparql-algebra#Query datasets]] {note: "queryDataset_nil"}
/-- With no dataset clause, a query runs on the dataset it is given. -/
theorem queryDataset_nil {D : Dataset} {gs : List (IRI × Graph)} : queryDataset D [] gs = D := by
  simp [queryDataset]

-- @tg: implements:: [[openspec:sparql-algebra#Query datasets]] {note: "mem_defaultGraph_queryDataset"}
/-- The default graph is the merge of the `FROM` graphs: a triple is in it iff it is a triple of
the `k`-th distinct `FROM` graph renamed with `renameApart k` (§13.2.1). -/
theorem mem_defaultGraph_queryDataset {D : Dataset} {cl : List (Bool × IRI)}
    {gs : List (IRI × Graph)} {t : Triple} (h : cl ≠ []) :
    t ∈ (queryDataset D cl gs).defaultGraph ↔
      ∃ k i g, (fromIris cl)[k]? = some i ∧ gs.lookup i = some g ∧
        ∃ u ∈ g, t = u.renameBNodes (renameApart k) := by
  rw [Dataset.mem_defaultGraph, mem_queryDataset h]
  constructor
  · rintro (⟨⟨i, k⟩, hp, hq⟩ | ⟨i, _, hq⟩)
    · obtain ⟨g, hg, u, hu, e⟩ := mem_clauseQuads.mp hq
      exact ⟨k, i, g, List.mem_zipIdx_iff_getElem?.mp hp, hg, u, hu, (Quad.ofTriple_inj.mp e).1⟩
    · obtain ⟨_, _, _, _, e⟩ := mem_clauseQuads.mp hq
      exact absurd (Quad.ofTriple_inj.mp e).2 (by simp)
  · rintro ⟨k, i, g, hk, hg, u, hu, rfl⟩
    exact .inl ⟨(i, k), List.mem_zipIdx_iff_getElem?.mpr hk, mem_clauseQuads.mpr ⟨g, hg, u, hu, rfl⟩⟩

private theorem named_quad {D : Dataset} {cl : List (Bool × IRI)} {gs : List (IRI × Graph)}
    (h : cl ≠ []) {t : Triple} {i : IRI} :
    Quad.ofTriple t (some (.iri i)) ∈ queryDataset D cl gs ↔
      i ∈ namedIris cl ∧ ∃ g, gs.lookup i = some g ∧
        ∃ u ∈ g, t = u.renameBNodes (renameApart (namedIndex cl i)) := by
  rw [mem_queryDataset h]
  constructor
  · rintro (⟨_, _, hq⟩ | ⟨j, hj, hq⟩)
    · obtain ⟨_, _, _, _, e⟩ := mem_clauseQuads.mp hq
      exact absurd (Quad.ofTriple_inj.mp e).2 (by simp)
    · obtain ⟨g, hg, u, hu, e⟩ := mem_clauseQuads.mp hq
      obtain ⟨e₁, e₂⟩ := Quad.ofTriple_inj.mp e
      simp only [Option.some.injEq, Term.iri.injEq] at e₂
      subst e₂
      exact ⟨hj, g, hg, u, hu, e₁⟩
  · rintro ⟨hi, g, hg, u, hu, rfl⟩
    exact .inr ⟨i, hi, mem_clauseQuads.mpr ⟨g, hg, u, hu, rfl⟩⟩

-- @tg: implements:: [[openspec:sparql-algebra#Query datasets]] {note: "mem_graphNames_queryDataset"}
/-- The named graphs are the non-empty loaded `FROM NAMED` graphs, by IRI (§13.2.2). A named
graph exists in a dataset only while it holds a triple. -/
theorem mem_graphNames_queryDataset {D : Dataset} {cl : List (Bool × IRI)}
    {gs : List (IRI × Graph)} {n : Term} (h : cl ≠ []) :
    n ∈ (queryDataset D cl gs).graphNames ↔
      ∃ i g, n = .iri i ∧ i ∈ namedIris cl ∧ gs.lookup i = some g ∧ ∃ u, u ∈ g := by
  rw [Dataset.mem_graphNames]
  constructor
  · rintro ⟨t, ht⟩
    rw [mem_queryDataset h] at ht
    rcases ht with ⟨_, _, hq⟩ | ⟨j, hj, hq⟩
    · obtain ⟨_, _, _, _, e⟩ := mem_clauseQuads.mp hq
      exact absurd (Quad.ofTriple_inj.mp e).2 (by simp)
    · obtain ⟨g, hg, u, hu, e⟩ := mem_clauseQuads.mp hq
      obtain ⟨_, e₂⟩ := Quad.ofTriple_inj.mp e
      exact ⟨j, g, Option.some.inj e₂, hj, hg, u, hu⟩
  · rintro ⟨i, g, rfl, hi, hg, u, hu⟩
    exact ⟨_, (named_quad h).mpr ⟨hi, g, hg, u, hu, rfl⟩⟩

-- @tg: implements:: [[openspec:sparql-algebra#Query datasets]] {note: "mem_namedGraph_queryDataset"}
/-- The graph named by a `FROM NAMED` IRI is its loaded graph, renamed with its index after the
`FROM` graphs, once however often the IRI is repeated (§13.2.2). -/
theorem mem_namedGraph_queryDataset {D : Dataset} {cl : List (Bool × IRI)}
    {gs : List (IRI × Graph)} {i : IRI} {g : Graph} {t : Triple} (h : cl ≠ [])
    (hi : i ∈ namedIris cl) (hg : gs.lookup i = some g) :
    t ∈ (queryDataset D cl gs).namedGraph (.iri i) ↔
      ∃ u ∈ g, t = u.renameBNodes (renameApart (namedIndex cl i)) := by
  rw [Dataset.mem_namedGraph, named_quad h]
  constructor
  · rintro ⟨_, g', hg', hu⟩
    rw [hg] at hg'; cases hg'; exact hu
  · intro hu; exact ⟨hi, g, hg, hu⟩

/-! ## Isomorphism -/

/-- The blank nodes of a term, inside triple terms too. -/
def termBNodes : Term → List BlankNode
  | .bnode b => [b]
  | .triple s p o => termBNodes s ++ termBNodes p ++ termBNodes o
  | _ => []

private theorem term_rename_congr {f f' : BlankNode → BlankNode} :
    ∀ (t : Term), (∀ b ∈ termBNodes t, f b = f' b) → t.renameBNodes f = t.renameBNodes f'
  | .bnode b, h => by simp [Term.renameBNodes, h b (by simp [termBNodes])]
  | .triple s p o, h => by
    simp only [Term.renameBNodes]
    rw [term_rename_congr s (fun b m => h b (by simp [termBNodes, m])),
      term_rename_congr p (fun b m => h b (by simp [termBNodes, m])),
      term_rename_congr o (fun b m => h b (by simp [termBNodes, m]))]
  | .iri _, _ => rfl
  | .lit _, _ => rfl

private theorem triple_rename_congr {f f' : BlankNode → BlankNode} (t : Triple)
    (h : ∀ b ∈ termBNodes t.s ++ termBNodes t.p ++ termBNodes t.o, f b = f' b) :
    t.renameBNodes f = t.renameBNodes f' := by
  simp only [Triple.renameBNodes]
  rw [term_rename_congr t.s (fun b m => h b (by simp [m])),
    term_rename_congr t.p (fun b m => h b (by simp [m])),
    term_rename_congr t.o (fun b m => h b (by simp [m]))]

/-- Exchange two blank nodes. -/
private def swap (a b x : BlankNode) : BlankNode := if x = a then b else if x = b then a else x

private theorem swap_swap (a b x : BlankNode) : swap a b (swap a b x) = x := by
  unfold swap
  by_cases h₁ : x = a <;> by_cases h₂ : x = b <;> simp_all

private theorem bijective_comp {f g : BlankNode → BlankNode} (hf : Bijective f) (hg : Bijective g) :
    Bijective (f ∘ g) :=
  ⟨fun _ _ h => hg.1 _ _ (hf.1 _ _ h), fun c =>
    let ⟨b, hb⟩ := hf.2 c; let ⟨a, ha⟩ := hg.2 b; ⟨a, by simp [ha, hb]⟩⟩

private theorem bijective_swap (a b : BlankNode) : Bijective (swap a b) :=
  ⟨fun x y h => by rw [← swap_swap a b x, h, swap_swap], fun y => ⟨swap a b y, swap_swap a b y⟩⟩

/-- A map injective on a finite list of blank nodes agrees there with a bijection. -/
private theorem extend_bijective (ρ : BlankNode → BlankNode) :
    ∀ (S : List BlankNode), (∀ x ∈ S, ∀ y ∈ S, ρ x = ρ y → x = y) →
      ∃ f, Bijective f ∧ ∀ x ∈ S, f x = ρ x
  | [], _ => ⟨id, bijective_id, by simp⟩
  | b :: S, hρ => by
    obtain ⟨f, hf, hfS⟩ := extend_bijective ρ S
      (fun x hx y hy => hρ x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))
    by_cases hb : b ∈ S
    · exact ⟨f, hf, fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hfS x hb
        · exact hfS x hx⟩
    refine ⟨swap (f b) (ρ b) ∘ f, bijective_comp (bijective_swap _ _) hf, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · simp [swap]
    · have hxb : x ≠ b := fun e => hb (e ▸ hx)
      have h₁ : f x ≠ f b := fun e => hxb (hf.1 _ _ e)
      have h₂ : ρ x ≠ ρ b := fun e =>
        hxb (hρ x (List.mem_cons_of_mem _ hx) b List.mem_cons_self e)
      simp only [Function.comp, swap, hfS x hx]
      rw [hfS x hx] at h₁
      simp [h₁, h₂]

/-- The blank nodes of a graph. -/
private def graphBNodes (g : Graph) : List BlankNode :=
  g.toList.flatMap fun t => termBNodes t.s ++ termBNodes t.p ++ termBNodes t.o

private theorem term_rename_inj {f : BlankNode → BlankNode} (hf : ∀ a b, f a = f b → a = b) :
    ∀ {t u : Term}, t.renameBNodes f = u.renameBNodes f → t = u
  | .bnode a, .bnode b, h => by simp [Term.renameBNodes] at h; rw [hf _ _ h]
  | .triple s p o, .triple s' p' o', h => by
    simp only [Term.renameBNodes, Term.triple.injEq] at h
    rw [term_rename_inj hf h.1, term_rename_inj hf h.2.1, term_rename_inj hf h.2.2]
  | .iri _, .iri _, h | .lit _, .lit _, h => by simpa [Term.renameBNodes] using h
  | .iri _, .bnode _, h | .iri _, .lit _, h | .iri _, .triple _ _ _, h
  | .bnode _, .iri _, h | .bnode _, .lit _, h | .bnode _, .triple _ _ _, h
  | .lit _, .iri _, h | .lit _, .bnode _, h | .lit _, .triple _ _ _, h
  | .triple _ _ _, .iri _, h | .triple _ _ _, .bnode _, h | .triple _ _ _, .lit _, h => by
    simp [Term.renameBNodes] at h

/-- A graph is isomorphic to its image under a renaming injective on its blank nodes. -/
private theorem iso_of_rename {g h : Graph} (ρ : BlankNode → BlankNode)
    (hρ : ∀ a b, ρ a = ρ b → a = b)
    (hh : ∀ t, t ∈ h ↔ ∃ u ∈ g, t = u.renameBNodes ρ) : Graph.Iso h g := by
  obtain ⟨e, he, heS⟩ := extend_bijective ρ (graphBNodes g) (fun x _ y _ => hρ x y)
  -- `e` is a bijection agreeing with `ρ` on the blank nodes of `g`; `f` is its inverse
  let f : BlankNode → BlankNode := fun y => Classical.choose (he.2 y)
  have ef : ∀ y, e (f y) = y := fun y => Classical.choose_spec (he.2 y)
  have fe : ∀ x, f (e x) = x := fun x => he.1 _ _ (ef (e x))
  have fe' : f ∘ e = id := funext fe
  have ef' : e ∘ f = id := funext ef
  have hf : Bijective f := ⟨fun a b hab => by rw [← ef a, hab, ef], fun x => ⟨e x, fe x⟩⟩
  have agree : ∀ u ∈ g, u.renameBNodes ρ = u.renameBNodes e := fun u hu =>
    triple_rename_congr u fun b m => (heS b (List.mem_flatMap.mpr ⟨u, Graph.mem_toList.mpr hu, m⟩)).symm
  refine ⟨f, hf, fun t => ?_⟩
  rw [hh]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [agree u hu, Triple.renameBNodes_comp, fe', Triple.renameBNodes_id]; exact hu
  · intro ht
    refine ⟨_, ht, ?_⟩
    rw [agree _ ht, Triple.renameBNodes_comp, ef', Triple.renameBNodes_id]

-- @tg: implements:: [[openspec:sparql-algebra#Query datasets]] {note: "namedGraph_queryDataset_iso"}
/-- The graph named by a `FROM NAMED` IRI is isomorphic to the graph loaded for it, however often
the IRI is repeated (§13.2.2). -/
theorem namedGraph_queryDataset_iso {D : Dataset} {cl : List (Bool × IRI)}
    {gs : List (IRI × Graph)} {i : IRI} {g : Graph} (h : cl ≠ []) (hi : i ∈ namedIris cl)
    (hg : gs.lookup i = some g) :
    Graph.Iso ((queryDataset D cl gs).namedGraph (.iri i)) g :=
  iso_of_rename (renameApart (namedIndex cl i)) (fun _ _ e => (renameApart_injective e).2)
    (fun _ => mem_namedGraph_queryDataset h hi hg)

end LeanRDF.Sparql
