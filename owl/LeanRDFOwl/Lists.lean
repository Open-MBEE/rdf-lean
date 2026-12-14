module
public import LeanRDFOwl.Vocab
import Std.Data.String.ToNat

@[expose] public section

/-!
# Sequences

OWL 2 RDF-Based Semantics §3.3: a node denotes the sequence `c₁ … cₙ` when `rdf:first` gives
`c₁` and `rdf:rest` leads to a node denoting `c₂ … cₙ`, down to `rdf:nil`.
-/

namespace LeanRDF.Owl

open Vocab

/-- `l` denotes the sequence `cs` through `IEXT(rdf:first)` and `IEXT(rdf:rest)`. -/
def ListOf (I : SimpleInterp) : I.Dom → List I.Dom → Prop
  | l, [] => l = I.IS rdf.nil
  | l, c :: cs => I.IEXT (I.IS rdf.first) l c ∧ ∃ l', I.IEXT (I.IS rdf.rest) l l' ∧ ListOf I l' cs

theorem listOf_two {I : SimpleInterp} {l a l2 b : I.Dom} (h1 : I.IEXT (I.IS rdf.first) l a)
    (h2 : I.IEXT (I.IS rdf.rest) l l2) (h3 : I.IEXT (I.IS rdf.first) l2 b)
    (h4 : I.IEXT (I.IS rdf.rest) l2 (I.IS rdf.nil)) : ListOf I l [a, b] :=
  ⟨h1, l2, h2, h3, _, h4, rfl⟩

theorem listOf_three {I : SimpleInterp} {l a l2 b l3 d : I.Dom} (h1 : I.IEXT (I.IS rdf.first) l a)
    (h2 : I.IEXT (I.IS rdf.rest) l l2) (h3 : I.IEXT (I.IS rdf.first) l2 b)
    (h4 : I.IEXT (I.IS rdf.rest) l2 l3) (h5 : I.IEXT (I.IS rdf.first) l3 d)
    (h6 : I.IEXT (I.IS rdf.rest) l3 (I.IS rdf.nil)) : ListOf I l [a, b, d] :=
  ⟨h1, l2, h2, h3, l3, h4, h5, _, h6, rfl⟩

/-- `x` and `y` are joined by the chain of properties `ps`: `x = y` for the empty chain, and a step
along the first property followed by the rest of the chain otherwise. -/
def Chain (I : SimpleInterp) : List I.Dom → I.Dom → I.Dom → Prop
  | [], x, y => x = y
  | q :: qs, x, y => ∃ z, I.IEXT q x z ∧ Chain I qs z y

end LeanRDF.Owl

/-! ## The list patterns of a template denote a sequence -/

namespace LeanRDF.ListBody

open Vocab SimpleInterp Owl

variable {I : SimpleInterp} {A : BlankNode → I.Dom} {σ : Subst} (t : ListBody)

-- @tg: implements:: [[openspec:owl-rl#List rule soundness]]
/-- True instances of the list from node `m`, `n ≥ 1` nodes long, make node `m` denote a sequence
of `n` elements, the `k`-th the value of the member variable `m + k`. -/
theorem listFrom_listOf : ∀ (n m : Nat), 0 < n →
    (∀ b ∈ t.listFrom m n, I.Holds A (b.apply σ)) →
    ∃ l es, I.denote A (σ (t.ivar t.node m)) = some l ∧ es.length = n ∧
      (∀ k (hk : k < es.length), I.denote A (σ (t.ivar t.elem (m + k))) = some es[k]) ∧
      ListOf I l es
  | 0, _, h, _ => absurd h (Nat.lt_irrefl 0)
  | 1, m, _, hb => by
    obtain ⟨l, c, hl, hc, hf⟩ := holds_iri (hb _ (List.mem_cons_self ..))
    obtain ⟨l', nl, hl', hn, hr⟩ := holds_iri (hb _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    cases same hl hl'
    have hn : I.denote A (.iri rdf.nil) = some nl := hn
    rw [denote_iri] at hn; cases hn
    refine ⟨l, [c], hl, rfl, fun k hk => ?_, hf, _, hr, rfl⟩
    simp only [List.length_singleton, Nat.lt_one_iff] at hk
    subst hk; simp only [Nat.add_zero]; exact hc
  | n + 2, m, _, hb => by
    obtain ⟨l, c, hl, hc, hf⟩ := holds_iri (hb _ (List.mem_cons_self ..))
    obtain ⟨l', l2, hl', hl2, hr⟩ := holds_iri (hb _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    cases same hl hl'
    obtain ⟨l2', es, hl2', hlen, hes, hrest⟩ := listFrom_listOf (n + 1) (m + 1) (Nat.succ_pos _)
      fun b hm => hb b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
    cases same hl2 hl2'
    refine ⟨l, c :: es, hl, by simp [hlen], fun k hk => ?_, hf, l2, hr, hrest⟩
    cases k with
    | zero => simp only [Nat.add_zero, List.getElem_cons_zero]; exact hc
    | succ k =>
      have := hes k (by simpa using hk)
      rw [show m + 1 + k = m + (k + 1) by omega] at this
      simpa using this

-- @tg: implements:: [[openspec:owl-rl#List rule soundness]]
/-- True instances of `listPats t n`, `n ≥ 1`, make node 1 denote a sequence of `n` elements,
the `k`-th (from 0) the value of the member variable `k + 1`. -/
theorem listPats_listOf {n : Nat} (hn : 0 < n) (hb : ∀ b ∈ t.listPats n, I.Holds A (b.apply σ)) :
    ∃ l es, I.denote A (σ (t.ivar t.node 1)) = some l ∧ es.length = n ∧
      (∀ k (hk : k < es.length), I.denote A (σ (t.ivar t.elem (k + 1))) = some es[k]) ∧
      ListOf I l es := by
  obtain ⟨l, es, hl, hlen, hes, hlist⟩ := t.listFrom_listOf n 1 hn hb
  exact ⟨l, es, hl, hlen, fun k hk => by rw [Nat.add_comm]; exact hes k hk, hlist⟩

end LeanRDF.ListBody

namespace LeanRDF.Owl

open SimpleInterp

/-- The chain of steps `?(u (m+k)) ?(p (m+k+1)) ?(u (m+k+1))` for `k < length ps` joins the value
of `u m` to the value of `u (m + length ps)` along `ps`, the values of the `p (m+k+1)`. -/
theorem chainPats_chain {I : SimpleInterp} {A : BlankNode → I.Dom} {σ : Subst} (u p : Nat → String) :
    ∀ (ps : List I.Dom) (m : Nat),
    (∀ k (hk : k < ps.length), I.denote A (σ (p (m + k + 1))) = some ps[k]) →
    (∀ k, k < ps.length → I.Holds A ⟨σ (u (m + k)), σ (p (m + k + 1)), σ (u (m + k + 1))⟩) →
    ∀ x, I.denote A (σ (u m)) = some x →
    ∃ y, I.denote A (σ (u (m + ps.length))) = some y ∧ Chain I ps x y
  | [], m, _, _, x, hx => ⟨x, by simpa using hx, rfl⟩
  | q :: qs, m, hp, hs, x, hx => by
    obtain ⟨x', q', z, hx', hq', hz, hxz⟩ := SimpleInterp.holds_any (hs 0 (by simp))
    simp only [Nat.add_zero] at hx' hq' hz
    cases same hx hx'
    have hq := hp 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hq
    cases same hq hq'
    obtain ⟨y, hy, hc⟩ := chainPats_chain u p qs (m + 1)
      (fun k hk => by
        have := hp (k + 1) (by simp; omega)
        rw [show m + (k + 1) + 1 = m + 1 + k + 1 by omega] at this
        simpa using this)
      (fun k hk => by
        have := hs (k + 1) (by simp; omega)
        rw [show m + (k + 1) = m + 1 + k by omega,
          show m + 1 + k + 1 = m + 1 + k + 1 by omega] at this
        exact this)
      z hz
    refine ⟨y, ?_, z, hxz, hc⟩
    rw [show m + (q :: qs).length = m + 1 + qs.length by simp; omega]
    exact hy

/-! ## Indexed variable names -/

/-- Indexed names with one base are injective in the index. -/
theorem idxVar_injective {x : String} {k k' : Nat} (h : idxVar x k = idxVar x k') : k = k' := by
  unfold idxVar at h
  rw [String.append_assoc, String.append_assoc, String.append_right_inj,
    String.append_right_inj] at h
  exact Nat.repr_injective h

/-- A name without `#` is no indexed name: the fixed variables of a template, which have no
`#`, are disjoint from its indexed variables. -/
theorem idxVar_ne_fixed {x y : String} {k : Nat} (hx : '#' ∉ x.toList) : x ≠ idxVar y k := by
  rintro rfl
  exact hx (by simp [idxVar, String.toList_append])

end LeanRDF.Owl
