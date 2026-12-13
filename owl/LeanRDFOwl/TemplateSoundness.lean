module
public import LeanRDFOwl.Templates
public import LeanRDFOwl.Soundness
public import LeanRDFOwl.ELSoundness
public import LeanRDFOwl.ClashSoundness

@[expose] public section

/-!
# Soundness of the list rule templates

Every instance of every template, for every length and every selection, is sound in the OWL
interpretations: one theorem per template, by `ListBody.listPats_listOf` (the list patterns make
node 1 denote the sequence of the member values) and the list conditions of `OWLConds`. So
`listRules_sound`, `elListRules_sound` and `listClashRules_sound` follow from membership alone,
whatever `listLengths` returns.
-/

namespace LeanRDF.Owl

open Vocab RDFS Semantics SimpleInterp TBuild

/-! ## Premises of an instance -/

namespace TSound

variable {t : ListBody} {n : Nat} {s : Selection} {I : SimpleInterp} {A : BlankNode → I.Dom}
  {σ : Subst}

theorem env_n : (ListBody.env n s).n = n := by cases s <;> rfl

/-- A pattern before the list holds. -/
theorem fixed (hb : ∀ b ∈ t.body n s, I.Holds A (b.apply σ)) {b : LPat} (h : b ∈ t.fixed) :
    I.Holds A ((t.res (ListBody.env n s) b).apply σ) :=
  hb _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem h)))

/-- The list patterns hold. -/
theorem list (hb : ∀ b ∈ t.body n s, I.Holds A (b.apply σ)) :
    ∀ b ∈ t.listPats n, I.Holds A (b.apply σ) :=
  fun _ h => hb _ (List.mem_append_left _ (List.mem_append_right _ h))

/-- A single pattern after the list holds. -/
theorem oneP (hb : ∀ b ∈ t.body n s, I.Holds A (b.apply σ)) {b : LPat} (h : LItem.one b ∈ t.after) :
    I.Holds A ((t.res (ListBody.env n s) b).apply σ) :=
  hb _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, h, List.mem_singleton_self _⟩))

/-- A repeated pattern after the list holds for every member `k + 1`, `k < n`. -/
theorem each (hb : ∀ b ∈ t.body n s, I.Holds A (b.apply σ)) {bs : List LPat} {b : LPat}
    (h : LItem.each bs ∈ t.after) (hm : b ∈ bs) {k : Nat} (hk : k < n) :
    I.Holds A ((t.res { ListBody.env n s with k := k + 1 } b).apply σ) :=
  hb _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨_, h, List.mem_flatMap.2
    ⟨k, List.mem_range.2 (by rw [env_n]; exact hk), List.mem_map_of_mem hm⟩⟩))

/-- A member of the list is at some index. -/
theorem idx {α : Type} {es : List α} {d : α} (h : d ∈ es) : ∃ k, ∃ hk : k < es.length, es[k] = d :=
  List.mem_iff_getElem.1 h

end TSound

open TSound

/-- The values of the members of a template with default names: `?e#k` denotes the `k`-th
member (from 1). -/
abbrev Members (I : SimpleInterp) (A : BlankNode → I.Dom) (σ : Subst) (es : List I.Dom) : Prop :=
  ∀ k (hk : k < es.length), I.denote A (σ (idxVar "e" (k + 1))) = some es[k]

/-- The list of a template with default names (`l`, `e`, `#`): node `?l#1` denotes the sequence
of the member values. -/
theorem defaultList {t : ListBody} (hnode : t.node = "l") (helem : t.elem = "e") (hsep : t.sep = "#")
    {n : Nat} {s : Selection} {I : SimpleInterp} {A : BlankNode → I.Dom} {σ : Subst} (hn : 0 < n)
    (hb : ∀ b ∈ t.body n s, I.Holds A (b.apply σ)) :
    ∃ l es, I.denote A (σ (idxVar "l" 1)) = some l ∧ es.length = n ∧ Members I A σ es ∧
      ListOf I l es := by
  obtain ⟨l, es, hl, hlen, hes, hlist⟩ := t.listPats_listOf hn (list hb)
  simp only [ListBody.ivar, hnode, helem, hsep] at hl hes
  exact ⟨l, es, hl, hlen, hes, hlist⟩

/-! ## Derivation templates -/

theorem clsInt1T_sound {n : Nat} {s : Selection} (hs : s ∈ clsInt1T.selections n) :
    (clsInt1T.instance n s).SoundIn OWLCore := by
  obtain ⟨rfl, hn⟩ := SelKind.mem_whole hs
  intro I hI A σ _ hb
  have hb : ∀ b ∈ clsInt1T.body n .whole, I.Holds A (b.apply σ) := hb
  obtain ⟨c, l, hc, hl, hi⟩ := holds_iri (fixed hb (b := P (v "c") (TBuild.c intersectionOf) l1)
    (List.mem_singleton_self _))
  obtain ⟨l', es, hl', hlen, hes, hlist⟩ := defaultList rfl rfl rfl hn hb
  cases same hl hl'
  have hk : ∀ k (hk : k < es.length), ∃ y, I.denote A (σ "y") = some y ∧ I.InClass y es[k] := by
    intro k hk
    have h : I.Holds A ⟨σ "y", .iri rdf.type, σ (idxVar "e" (k + 1))⟩ :=
      each hb (bs := [P (v "y") ty (e .k)]) (List.mem_singleton_self _) (List.mem_singleton_self _)
        (by omega)
    obtain ⟨y, d, hy, hd, h⟩ := holds_iri h
    cases same hd (hes k hk)
    exact ⟨y, hy, h⟩
  obtain ⟨y, hy, hy0⟩ := hk 0 (by omega)
  obtain ⟨-, -, hx⟩ := hI.2.intersection c l es hi hlist
  refine Holds.intro I hy rfl hc ((hx y (I.IEXT_wt _ _ _ hy0).2.1).2 fun d hd => ?_)
  obtain ⟨k, hk', rfl⟩ := idx hd
  obtain ⟨y', hy', h⟩ := hk k hk'
  cases same hy hy'
  exact h

theorem clsInt2T_sound {n : Nat} {s : Selection} (hs : s ∈ clsInt2T.selections n) :
    (clsInt2T.instance n s).SoundIn OWLCore := by
  obtain ⟨i, rfl, hi1, hin⟩ := SelKind.mem_each hs
  intro I hI A σ _ hb
  have hb : ∀ b ∈ clsInt2T.body n (.each i), I.Holds A (b.apply σ) := hb
  obtain ⟨c, l, hc, hl, hint⟩ := holds_iri (fixed hb (b := P (v "c") (TBuild.c intersectionOf) l1)
    (List.mem_singleton_self _))
  obtain ⟨l', es, hl', hlen, hes, hlist⟩ := defaultList rfl rfl rfl (by omega) hb
  cases same hl hl'
  obtain ⟨y, c', hy, hc', h⟩ := holds_iri (oneP hb (b := P (v "y") ty (v "c"))
    (List.mem_singleton_self _))
  cases same hc hc'
  have hei := hes (i - 1) (by omega)
  rw [Nat.sub_add_cancel hi1] at hei
  obtain ⟨-, -, hx⟩ := hI.2.intersection c l es hint hlist
  exact Holds.intro I hy rfl hei ((hx y (I.IEXT_wt _ _ _ h).2.1).1 h _ (List.getElem_mem _))

theorem clsUniT_sound {n : Nat} {s : Selection} (hs : s ∈ clsUniT.selections n) :
    (clsUniT.instance n s).SoundIn OWLCore := by
  obtain ⟨i, rfl, hi1, hin⟩ := SelKind.mem_each hs
  intro I hI A σ _ hb
  have hb : ∀ b ∈ clsUniT.body n (.each i), I.Holds A (b.apply σ) := hb
  obtain ⟨c, l, hc, hl, hu⟩ := holds_iri (fixed hb (b := P (v "c") (TBuild.c unionOf) l1)
    (List.mem_singleton_self _))
  obtain ⟨l', es, hl', hlen, hes, hlist⟩ := defaultList rfl rfl rfl (by omega) hb
  cases same hl hl'
  have h : I.Holds A ⟨σ "y", .iri rdf.type, σ (idxVar "e" i)⟩ :=
    oneP hb (b := P (v "y") ty (e .i)) (List.mem_singleton_self _)
  obtain ⟨y, d, hy, hd, h⟩ := holds_iri h
  have hei := hes (i - 1) (by omega)
  rw [Nat.sub_add_cancel hi1] at hei
  cases same hd hei
  exact Holds.intro I hy rfl hc (unionOf_sub hI.2 hu hlist _ (List.getElem_mem _) y h)

theorem clsOoT_sound {n : Nat} {s : Selection} (hs : s ∈ clsOoT.selections n) :
    (clsOoT.instance n s).SoundIn OWLCore := by
  obtain ⟨i, rfl, hi1, hin⟩ := SelKind.mem_each hs
  intro I hI A σ _ hb
  have hb : ∀ b ∈ clsOoT.body n (.each i), I.Holds A (b.apply σ) := hb
  obtain ⟨c, l, hc, hl, ho⟩ := holds_iri (fixed hb (b := P (v "c") (TBuild.c oneOf) l1)
    (List.mem_singleton_self _))
  obtain ⟨l', es, hl', hlen, hes, hlist⟩ := defaultList rfl rfl rfl (by omega) hb
  cases same hl hl'
  have hei := hes (i - 1) (by omega)
  rw [Nat.sub_add_cancel hi1] at hei
  exact Holds.intro I hei rfl hc (((hI.2.oneOf c l es ho hlist).2 _).2 (List.getElem_mem _))

theorem scmIntT_sound {n : Nat} {s : Selection} (hs : s ∈ scmIntT.selections n) :
    (scmIntT.instance n s).SoundIn OWLCore := by
  obtain ⟨i, rfl, hi1, hin⟩ := SelKind.mem_each hs
  intro I hI A σ _ hb
  have hb : ∀ b ∈ scmIntT.body n (.each i), I.Holds A (b.apply σ) := hb
  obtain ⟨c, l, hc, hl, hint⟩ := holds_iri (fixed hb (b := P (v "c") (TBuild.c intersectionOf) l1)
    (List.mem_singleton_self _))
  obtain ⟨l', es, hl', hlen, hes, hlist⟩ := defaultList rfl rfl rfl (by omega) hb
  cases same hl hl'
  have hei := hes (i - 1) (by omega)
  rw [Nat.sub_add_cancel hi1] at hei
  obtain ⟨hic, hcs, hx⟩ := hI.2.intersection c l es hint hlist
  exact Holds.intro I hc rfl hei (hI.2.subClass_of _ _ hic (hcs _ (List.getElem_mem _))
    fun y h => (hx y (I.IEXT_wt _ _ _ h).2.1).1 h _ (List.getElem_mem _))

theorem scmUniT_sound {n : Nat} {s : Selection} (hs : s ∈ scmUniT.selections n) :
    (scmUniT.instance n s).SoundIn OWLCore := by
  obtain ⟨i, rfl, hi1, hin⟩ := SelKind.mem_each hs
  intro I hI A σ _ hb
  have hb : ∀ b ∈ scmUniT.body n (.each i), I.Holds A (b.apply σ) := hb
  obtain ⟨c, l, hc, hl, hu⟩ := holds_iri (fixed hb (b := P (v "c") (TBuild.c unionOf) l1)
    (List.mem_singleton_self _))
  obtain ⟨l', es, hl', hlen, hes, hlist⟩ := defaultList rfl rfl rfl (by omega) hb
  cases same hl hl'
  have hei := hes (i - 1) (by omega)
  rw [Nat.sub_add_cancel hi1] at hei
  obtain ⟨hic, hcs, -⟩ := hI.2.unionOf c l es hu hlist
  exact Holds.intro I hei rfl hc (hI.2.subClass_of _ _ (hcs _ (List.getElem_mem _)) hic
    (unionOf_sub hI.2 hu hlist _ (List.getElem_mem _)))

theorem prpKeyT_sound {n : Nat} {s : Selection} (hs : s ∈ prpKeyT.selections n) :
    (prpKeyT.instance n s).SoundIn OWLCore := by
  obtain ⟨rfl, hn⟩ := SelKind.mem_whole hs
  intro I hI A σ _ hb
  have hb : ∀ b ∈ prpKeyT.body n .whole, I.Holds A (b.apply σ) := hb
  obtain ⟨c, l, hc, hl, hk⟩ := holds_iri (fixed hb (b := P (v "c") (TBuild.c hasKey) l1)
    (List.mem_singleton_self _))
  obtain ⟨l', es, hl', hlen, hes, hlist⟩ := defaultList rfl rfl rfl hn hb
  cases same hl hl'
  obtain ⟨x, c', hx, hc', hxc⟩ := holds_iri (oneP hb (b := P (v "x") ty (v "c")) (.head _))
  obtain ⟨y, c'', hy, hc'', hyc⟩ := holds_iri (oneP hb (b := P (v "y") ty (v "c"))
    (.tail _ (.tail _ (.head _))))
  cases same hc hc'; cases same hc hc''
  obtain ⟨-, -, hkey⟩ := hI.2.hasKey c l es hk hlist
  have heq : x = y := hkey x y hxc hyc fun p hp => by
    obtain ⟨k, hk', rfl⟩ := idx hp
    have h1 : I.Holds A ⟨σ "x", σ (idxVar "e" (k + 1)), σ (idxVar "z" (k + 1))⟩ :=
      each hb (bs := [P (v "x") (e .k) (.idx "z" .k)]) (.tail _ (.head _))
        (List.mem_singleton_self _) (by omega)
    have h2 : I.Holds A ⟨σ "y", σ (idxVar "e" (k + 1)), σ (idxVar "z" (k + 1))⟩ :=
      each hb (bs := [P (v "y") (e .k) (.idx "z" .k)]) (.tail _ (.tail _ (.tail _ (.head _))))
        (List.mem_singleton_self _) (by omega)
    obtain ⟨x', p1, z1, hx', hp1, hz1, h1⟩ := holds_any h1
    obtain ⟨y', p2, z2, hy', hp2, hz2, h2⟩ := holds_any h2
    cases same hx hx'; cases same hy hy'; cases same hz1 hz2
    cases same hp1 (hes k hk'); cases same hp2 (hes k hk')
    exact ⟨z1, h1, h2⟩
  subst heq
  exact Holds.intro I hx rfl hy ((hI.2.sameAs x x).2 ⟨rfl, (I.IEXT_wt _ _ _ hxc).2.1⟩)

-- @tg: implements:: [[openspec:owl-rl#Property chains]]
theorem prpSpo2T_sound {n : Nat} {s : Selection} (hs : s ∈ prpSpo2T.selections n) :
    (prpSpo2T.instance n s).SoundIn OWLCore := by
  obtain ⟨rfl, hn⟩ := SelKind.mem_whole hs
  intro I hI A σ _ hb
  have hb : ∀ b ∈ prpSpo2T.body n .whole, I.Holds A (b.apply σ) := hb
  let u : Nat → String := fun m => prpSpo2T.ivar "u" m
  let p : Nat → String := fun m => prpSpo2T.ivar "p" m
  have hstep : ∀ k, k < n → I.Holds A ⟨σ (u k), σ (p (k + 1)), σ (u (k + 1))⟩ := fun k hk =>
    each hb (bs := [P (.idx "u" .prev) (.idx "p" .k) (.idx "u" .k)]) (List.mem_singleton_self _)
      (List.mem_singleton_self _) hk
  obtain ⟨pv, l, hp, hl, hc⟩ := holds_iri (fixed hb
    (b := P (v "p") (TBuild.c propertyChainAxiom) (.idx "l" (.num 1))) (List.mem_singleton_self _))
  obtain ⟨l', es, hl', hlen, hes, hlist⟩ := prpSpo2T.listPats_listOf hn (list hb)
  cases same hl hl'
  obtain ⟨x, q, z, hx, -, -, -⟩ := holds_any (hstep 0 hn)
  obtain ⟨y, hy, hch⟩ := chainPats_chain u p es 0
    (fun k hk => by rw [Nat.zero_add]; exact hes k hk)
    (fun k hk => by rw [Nat.zero_add]; exact hstep k (by omega)) x hx
  rw [Nat.zero_add, hlen] at hy
  have hne : es ≠ [] := by intro h; subst h; simp at hlen; omega
  exact Holds.intro I hx hp hy ((hI.2.propertyChain pv l es hne hc hlist).2.2 x y hch)

/-! ## EL templates -/

-- @tg: implements:: [[openspec:owl-el#Intersections of any length]]
theorem elIntET_sound {n : Nat} {s : Selection} (hs : s ∈ elIntET.selections n) :
    (elIntET.instance n s).SoundIn OWLCore := by
  obtain ⟨i, rfl, hi1, hin⟩ := SelKind.mem_each hs
  intro I hI A σ _ hb
  have hb : ∀ b ∈ elIntET.body n (.each i), I.Holds A (b.apply σ) := hb
  obtain ⟨c, x, hc, hx, hcx⟩ := holds_iri (fixed hb
    (b := P (v "c") (TBuild.c rdfs.subClassOf) (v "x")) (.head _))
  obtain ⟨x', l, hx', hl, hint⟩ := holds_iri (fixed hb
    (b := P (v "x") (TBuild.c intersectionOf) l1) (.tail _ (.head _)))
  cases same hx hx'
  obtain ⟨l', es, hl', hlen, hes, hlist⟩ := defaultList rfl rfl rfl (by omega) hb
  cases same hl hl'
  have hei := hes (i - 1) (by omega)
  rw [Nat.sub_add_cancel hi1] at hei
  obtain ⟨-, hcs, hxs⟩ := hI.2.intersection x l es hint hlist
  exact Holds.intro I hc rfl hei (hI.2.subClass_of _ _ (sub_ic hI hcx).1 (hcs _ (List.getElem_mem _))
    fun y h => (hxs y (I.IEXT_wt _ _ _ h).2.1).1 (hI.1.subClass_ext _ _ hcx y h) _
      (List.getElem_mem _))

-- @tg: implements:: [[openspec:owl-el#Intersections of any length]]
theorem elIntIT_sound {n : Nat} {s : Selection} (hs : s ∈ elIntIT.selections n) :
    (elIntIT.instance n s).SoundIn OWLCore := by
  obtain ⟨rfl, hn⟩ := SelKind.mem_whole hs
  intro I hI A σ _ hb
  have hb : ∀ b ∈ elIntIT.body n .whole, I.Holds A (b.apply σ) := hb
  obtain ⟨x, l, hx, hl, hint⟩ := holds_iri (fixed hb
    (b := P (v "x") (TBuild.c intersectionOf) l1) (.head _))
  obtain ⟨l', es, hl', hlen, hes, hlist⟩ := defaultList rfl rfl rfl hn hb
  cases same hl hl'
  have hk : ∀ k (hk : k < es.length), ∃ c, I.denote A (σ "c") = some c ∧ I.SubClass c es[k] := by
    intro k hk
    have h : I.Holds A ⟨σ "c", .iri rdfs.subClassOf, σ (idxVar "e" (k + 1))⟩ :=
      each hb (bs := [P (v "c") (TBuild.c rdfs.subClassOf) (e .k)]) (List.mem_singleton_self _)
        (List.mem_singleton_self _) (by omega)
    obtain ⟨c, d, hc, hd, h⟩ := holds_iri h
    cases same hd (hes k hk)
    exact ⟨c, hc, h⟩
  obtain ⟨c, hc, hc0⟩ := hk 0 (by omega)
  obtain ⟨hix, -, hxs⟩ := hI.2.intersection x l es hint hlist
  refine Holds.intro I hc rfl hx (hI.2.subClass_of _ _ (sub_ic hI hc0).1 hix fun y hy =>
    (hxs y (I.IEXT_wt _ _ _ hy).2.1).2 fun d hd => ?_)
  obtain ⟨k, hk', rfl⟩ := idx hd
  obtain ⟨c', hc', h⟩ := hk k hk'
  cases same hc hc'
  exact hI.1.subClass_ext _ _ h y hy

/-! ## Clash templates -/

theorem prpAdpT_sound {n : Nat} {s : Selection} (hs : s ∈ prpAdpT.selections n) :
    (prpAdpT.instance n s).SoundIn OWLCore := by
  obtain ⟨i, j, rfl, hi1, hij, hjn⟩ := SelKind.mem_pair hs
  intro I hI A σ _ hb
  have hb : ∀ b ∈ prpAdpT.body n (.pair i j), I.Holds A (b.apply σ) := hb
  obtain ⟨x, hx, hxt⟩ := holds_const (fixed hb
    (b := P (v "x") ty (TBuild.c AllDisjointProperties)) (.head _))
  obtain ⟨x', l, hx', hl, hm⟩ := holds_iri (fixed hb
    (b := P (v "x") (TBuild.c members) l1) (.tail _ (.head _)))
  cases same hx hx'
  obtain ⟨l', es, hl', hlen, hes, hlist⟩ := defaultList rfl rfl rfl (by omega) hb
  cases same hl hl'
  have h1 : I.Holds A ⟨σ "u", σ (idxVar "e" i), σ "y"⟩ :=
    oneP hb (b := P (v "u") (e .i) (v "y")) (.head _)
  have h2 : I.Holds A ⟨σ "u", σ (idxVar "e" j), σ "y"⟩ :=
    oneP hb (b := P (v "u") (e .j) (v "y")) (.tail _ (.head _))
  obtain ⟨u, p1, y, hu, hp1, hy, h1⟩ := holds_any h1
  obtain ⟨u', p2, y', hu', hp2, hy', h2⟩ := holds_any h2
  cases same hu hu'; cases same hy hy'
  have hei := hes (i - 1) (by omega)
  have hej := hes (j - 1) (by omega)
  rw [Nat.sub_add_cancel hi1] at hei
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hej
  cases same hp1 hei; cases same hp2 hej
  obtain ⟨-, hpw⟩ := hI.2.allDisjointProperties x l es hxt hm hlist
  exact List.pairwise_iff_getElem.1 hpw (i - 1) (j - 1) _ _ (by omega) u y ⟨h1, h2⟩

theorem caxAdcT_sound {n : Nat} {s : Selection} (hs : s ∈ caxAdcT.selections n) :
    (caxAdcT.instance n s).SoundIn OWLCore := by
  obtain ⟨i, j, rfl, hi1, hij, hjn⟩ := SelKind.mem_pair hs
  intro I hI A σ _ hb
  have hb : ∀ b ∈ caxAdcT.body n (.pair i j), I.Holds A (b.apply σ) := hb
  obtain ⟨x, hx, hxt⟩ := holds_const (fixed hb
    (b := P (v "x") ty (TBuild.c AllDisjointClasses)) (.head _))
  obtain ⟨x', l, hx', hl, hm⟩ := holds_iri (fixed hb
    (b := P (v "x") (TBuild.c members) l1) (.tail _ (.head _)))
  cases same hx hx'
  obtain ⟨l', es, hl', hlen, hes, hlist⟩ := defaultList rfl rfl rfl (by omega) hb
  cases same hl hl'
  have h1 : I.Holds A ⟨σ "z", .iri rdf.type, σ (idxVar "e" i)⟩ :=
    oneP hb (b := P (v "z") ty (e .i)) (.head _)
  have h2 : I.Holds A ⟨σ "z", .iri rdf.type, σ (idxVar "e" j)⟩ :=
    oneP hb (b := P (v "z") ty (e .j)) (.tail _ (.head _))
  obtain ⟨z, c1, hz, hc1, h1⟩ := holds_iri h1
  obtain ⟨z', c2, hz', hc2, h2⟩ := holds_iri h2
  cases same hz hz'
  have hei := hes (i - 1) (by omega)
  have hej := hes (j - 1) (by omega)
  rw [Nat.sub_add_cancel hi1] at hei
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hej
  cases same hc1 hei; cases same hc2 hej
  obtain ⟨-, hpw⟩ := hI.2.allDisjointClasses x l es hxt hm hlist
  exact List.pairwise_iff_getElem.1 hpw (i - 1) (j - 1) _ _ (by omega) z ⟨h1, h2⟩

/-- `eq-diff2` and `eq-diff3`: two members of a list of distinct values are the same. -/
private theorem eqDiff_clash {n i j : Nat} {I : SimpleInterp} (hI : OWLCore I) {A : BlankNode → I.Dom}
    {σ : Subst} {es : List I.Dom} (hlen : es.length = n) (hes : Members I A σ es) (hi1 : 1 ≤ i)
    (hij : i < j) (hjn : j ≤ n) (hnd : es.Nodup)
    (h : I.Holds A ⟨σ (idxVar "e" i), .iri sameAs, σ (idxVar "e" j)⟩) : False := by
  obtain ⟨a, b, ha, hb, hab⟩ := holds_iri h
  have hei := hes (i - 1) (by omega)
  have hej := hes (j - 1) (by omega)
  rw [Nat.sub_add_cancel hi1] at hei
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at hej
  cases same ha hei; cases same hb hej
  exact List.pairwise_iff_getElem.1 hnd (i - 1) (j - 1) _ _ (by omega)
    ((hI.2.sameAs _ _).1 hab).1

theorem eqDiff2T_sound {n : Nat} {s : Selection} (hs : s ∈ eqDiff2T.selections n) :
    (eqDiff2T.instance n s).SoundIn OWLCore := by
  obtain ⟨i, j, rfl, hi1, hij, hjn⟩ := SelKind.mem_pair hs
  intro I hI A σ _ hb
  have hb : ∀ b ∈ eqDiff2T.body n (.pair i j), I.Holds A (b.apply σ) := hb
  obtain ⟨x, hx, hxt⟩ := holds_const (fixed hb
    (b := P (v "x") ty (TBuild.c AllDifferent)) (.head _))
  obtain ⟨x', l, hx', hl, hm⟩ := holds_iri (fixed hb
    (b := P (v "x") (TBuild.c members) l1) (.tail _ (.head _)))
  cases same hx hx'
  obtain ⟨l', es, hl', hlen, hes, hlist⟩ := defaultList rfl rfl rfl (by omega) hb
  cases same hl hl'
  exact eqDiff_clash hI hlen hes hi1 hij hjn (hI.2.allDifferent x l es hxt hm hlist)
    (oneP hb (b := P (e .i) (TBuild.c sameAs) (e .j)) (.head _))

theorem eqDiff3T_sound {n : Nat} {s : Selection} (hs : s ∈ eqDiff3T.selections n) :
    (eqDiff3T.instance n s).SoundIn OWLCore := by
  obtain ⟨i, j, rfl, hi1, hij, hjn⟩ := SelKind.mem_pair hs
  intro I hI A σ _ hb
  have hb : ∀ b ∈ eqDiff3T.body n (.pair i j), I.Holds A (b.apply σ) := hb
  obtain ⟨x, hx, hxt⟩ := holds_const (fixed hb
    (b := P (v "x") ty (TBuild.c AllDifferent)) (.head _))
  obtain ⟨x', l, hx', hl, hm⟩ := holds_iri (fixed hb
    (b := P (v "x") (TBuild.c distinctMembers) l1) (.tail _ (.head _)))
  cases same hx hx'
  obtain ⟨l', es, hl', hlen, hes, hlist⟩ := defaultList rfl rfl rfl (by omega) hb
  cases same hl hl'
  exact eqDiff_clash hI hlen hes hi1 hij hjn (hI.2.allDifferentDistinct x l es hxt hm hlist)
    (oneP hb (b := P (e .i) (TBuild.c sameAs) (e .j)) (.head _))

/-! ## Every template, every length -/

-- @tg: implements:: [[openspec:owl-rl#List rule soundness]]
/-- Every instance of every derivation template, for every length and selection, is sound. -/
theorem _root_.LeanRDF.ListTemplate.instance_sound :
    ∀ t ∈ owlListTemplates ++ elListTemplates, ∀ n s, s ∈ t.selections n →
      (t.instance n s).SoundIn OWLCore := by
  intro t ht n s hs
  simp only [owlListTemplates, elListTemplates, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prpSpo2T_sound hs
  · exact prpKeyT_sound hs
  · exact clsInt1T_sound hs
  · exact clsInt2T_sound hs
  · exact clsUniT_sound hs
  · exact clsOoT_sound hs
  · exact scmIntT_sound hs
  · exact scmUniT_sound hs
  · exact elIntET_sound hs
  · exact elIntIT_sound hs

-- @tg: implements:: [[openspec:owl-rl#List rule soundness]]
/-- Every instance of every clash template, for every length and selection, is sound. -/
theorem _root_.LeanRDF.ListClashTemplate.instance_sound :
    ∀ t ∈ owlListClashTemplates, ∀ n s, s ∈ t.selections n → (t.instance n s).SoundIn OWLCore := by
  intro t ht n s hs
  simp only [owlListClashTemplates, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact prpAdpT_sound hs
  · exact caxAdcT_sound hs
  · exact eqDiff2T_sound hs
  · exact eqDiff3T_sound hs

/-- The expansion of sound templates is sound, at any lengths. -/
theorem expandTemplates_sound {ts : List ListTemplate}
    (h : ∀ t ∈ ts, ∀ n s, s ∈ t.selections n → (t.instance n s).SoundIn OWLCore) (lens : List Nat) :
    ∀ r ∈ expandTemplates ts lens, r.SoundIn OWLCore := by
  intro r hr
  simp only [expandTemplates, List.mem_flatMap, List.mem_map] at hr
  obtain ⟨t, ht, n, -, s, hs, rfl⟩ := hr
  exact h t ht n s hs

/-- The expansion of sound clash templates is sound, at any lengths. -/
theorem expandClashTemplates_sound {ts : List ListClashTemplate}
    (h : ∀ t ∈ ts, ∀ n s, s ∈ t.selections n → (t.instance n s).SoundIn OWLCore) (lens : List Nat) :
    ∀ r ∈ expandClashTemplates ts lens, r.SoundIn OWLCore := by
  intro r hr
  simp only [expandClashTemplates, List.mem_flatMap, List.mem_map] at hr
  obtain ⟨t, ht, n, -, s, hs, rfl⟩ := hr
  exact h t ht n s hs

-- @tg: implements:: [[openspec:owl-rl#List rule soundness]]
/-- Every list rule of every graph is sound: no hypothesis on `listLengths`. -/
theorem listRules_sound : ∀ g, ∀ r ∈ listRules g, r.SoundIn OWLCore := fun _ =>
  expandTemplates_sound (fun t ht => ListTemplate.instance_sound t (List.mem_append_left _ ht)) _

-- @tg: implements:: [[openspec:owl-el#Intersections of any length]]
/-- Every EL list rule of every graph is sound. -/
theorem elListRules_sound : ∀ g, ∀ r ∈ elListRules g, r.SoundIn OWLCore := fun _ =>
  expandTemplates_sound (fun t ht => ListTemplate.instance_sound t (List.mem_append_right _ ht)) _

-- @tg: implements:: [[openspec:owl-rl#List rule soundness]]
/-- Every list clash rule of every graph is sound. -/
theorem listClashRules_sound : ∀ g, ∀ r ∈ listClashRules g, r.SoundIn OWLCore := fun _ =>
  expandClashTemplates_sound ListClashTemplate.instance_sound _

/-! ## Entailment and inconsistency for the rule lists of the data -/

theorem owlRulesFor_sound (g : Graph) : ∀ r ∈ owlRulesFor g, r.SoundIn OWLCore := by
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · exact owlRules_sound r hr
  · exact listRules_sound g r hr

theorem owlELRulesFor_sound (g : Graph) : ∀ r ∈ owlELRulesFor g, r.SoundIn OWLCore := by
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · rcases List.mem_append.1 hr with hr | hr
    · exact owlELRules_sound r hr
    · exact listRules_sound g r hr
  · exact elListRules_sound g r hr

theorem owlClashRulesFor_sound (g : Graph) : ∀ r ∈ owlClashRulesFor g, r.SoundIn OWLCore := by
  intro r hr
  rcases List.mem_append.1 hr with hr | hr
  · exact owlClashRules_sound r hr
  · exact listClashRules_sound g r hr

-- @tg: implements:: [[openspec:owl-rl#List rule soundness]]
/-- Soundness for graph queries under the OWL rule list of the data. -/
theorem _root_.LeanRDF.Derives.owlFor_sound_graph {g q : Graph} (μ : BlankNode → Term)
    (h : ∀ t ∈ q, Derives (owlRulesFor g) g (t.instantiate μ)) : g.OWLEntails q :=
  fun I hI hg => Derives.satisfies_graph (owlRulesFor_sound g) μ h I.toSimpleInterp hI.toCore
    (fun _ hx => hI.1.1.IP_IR hx) hg

-- @tg: implements:: [[openspec:owl-el#Intersections of any length]]
/-- Soundness for graph queries under the EL rule list of the data. -/
theorem _root_.LeanRDF.Derives.elFor_sound_graph {g q : Graph} (μ : BlankNode → Term)
    (h : ∀ t ∈ q, Derives (owlELRulesFor g) g (t.instantiate μ)) : g.OWLEntails q :=
  fun I hI hg => Derives.satisfies_graph (owlELRulesFor_sound g) μ h I.toSimpleInterp hI.toCore
    (fun _ hx => hI.1.1.IP_IR hx) hg

-- @tg: implements:: [[openspec:owl-rl#List rule soundness]]
/-- An accepted clash certificate under the OWL rule lists of the data proves that no OWL
interpretation satisfies it. -/
theorem _root_.LeanRDF.Cert.checkClash_sound_owlFor {g : Graph} {c : Cert.Certificate}
    (h : Cert.checkClash (owlRulesFor g) (owlClashRulesFor g) g c = .ok ()) :
    ¬ ∃ I : DInterp, I.IsOWL ∧ I.Satisfies g := by
  rintro ⟨I, hI, hg⟩
  exact Cert.checkClash_unsat (owlRulesFor_sound g) (owlClashRulesFor_sound g) h hI.toCore hg

/-- An accepted clash certificate under the EL rule lists of the data proves that no OWL
interpretation satisfies it. -/
theorem _root_.LeanRDF.Cert.checkClash_sound_elFor {g : Graph} {c : Cert.Certificate}
    (h : Cert.checkClash (owlELRulesFor g) (owlClashRulesFor g) g c = .ok ()) :
    ¬ ∃ I : DInterp, I.IsOWL ∧ I.Satisfies g := by
  rintro ⟨I, hI, hg⟩
  exact Cert.checkClash_unsat (owlELRulesFor_sound g) (owlClashRulesFor_sound g) h hI.toCore hg

end LeanRDF.Owl
