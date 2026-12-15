module
public import LeanRDF.Cert.Clash

@[expose] public section

/-!
# Minimal certificates

`Certificate.minimize q c` keeps the nodes of `c` that the query `q` and the clash of `c` depend
on, and renumbers them in order. The roots are every node whose conclusion is an instance of a
query triple under the certificate's mapping, and the premises of the clash; a node is kept when
a root depends on it through premises (backward reachability, `markNeeded`). The mapping and the
envelope are kept as they are: an envelope binds the data, the query, the rules and the regime,
none of which minimization changes, and the checker never reads it.

What is proven:

- `minimize_accepted`: a certificate accepted by `checkQuery rules g q` stays accepted after
  minimization, so every soundness theorem of `checkQuery` applies to it unchanged;
  `minimize_accepted_clash` is the same for `checkClash`;
- `minimize_length_le`: it has no more nodes;
- `minimize_node`: each of its nodes is a node of the original, with the same conclusion and
  rule and as many premises;
- `minimize_used`: it is reachability-minimal: every node is a root (a goal, or a premise of the
  clash) or a premise of a later node. Since premises point to earlier nodes, every node is then
  used, through a chain of premises, by a root.

What is not claimed: that the result is the smallest certificate for `q`. Another derivation
with fewer nodes may exist; minimization only drops nodes, it never searches for a different
proof.
-/

namespace LeanRDF.Cert

/-! ## New ids -/

/-- The number of kept ids below `i`: the new id of a kept id `i`. -/
def keptBelow (keep : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => keptBelow keep i + if keep i then 1 else 0

theorem keptBelow_succ_of_keep {keep : Nat → Bool} {i : Nat} (h : keep i = true) :
    keptBelow keep (i + 1) = keptBelow keep i + 1 := by
  simp [keptBelow, h]

theorem keptBelow_succ_of_not_keep {keep : Nat → Bool} {i : Nat} (h : keep i = false) :
    keptBelow keep (i + 1) = keptBelow keep i := by
  simp [keptBelow, h]

theorem keptBelow_mono (keep : Nat → Bool) {i j : Nat} (h : i ≤ j) :
    keptBelow keep i ≤ keptBelow keep j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    simp only [keptBelow]
    split <;> omega

theorem keptBelow_lt {keep : Nat → Bool} {i j : Nat} (hk : keep i = true) (h : i < j) :
    keptBelow keep i < keptBelow keep j := by
  have := keptBelow_mono keep (show i + 1 ≤ j from h)
  rw [keptBelow_succ_of_keep hk] at this
  omega

/-- The new ids of the ids below `n`, in a table: entry `i` is `keptBelow keep i`
(`rankTable_get`). -/
def rankTable (keep : Nat → Bool) (n : Nat) : Array Nat := go 0 0 #[]
where
  go (i k : Nat) (acc : Array Nat) : Array Nat :=
    if i < n then go (i + 1) (if keep i then k + 1 else k) (acc.push k) else acc
  termination_by n - i

theorem rankTable_go_get (keep : Nat → Bool) (n : Nat) (i k : Nat) (acc : Array Nat)
    (hs : acc.size = i) (hk : k = keptBelow keep i)
    (ha : ∀ j < i, acc[j]? = some (keptBelow keep j)) (j : Nat) (hj : j < n) :
    (rankTable.go keep n i k acc)[j]? = some (keptBelow keep j) := by
  rw [rankTable.go]
  split
  · apply rankTable_go_get keep n (i + 1) _ _ (by simp [hs]) (by subst hk; simp only [keptBelow]; split <;> simp) _ j hj
    intro j' hj'
    rw [Array.getElem?_push]
    split
    · rename_i he
      rw [he, hs, hk]
    · rename_i he
      exact ha j' (by omega)
  · exact ha j (by omega)
termination_by n - i

theorem rankTable_get (keep : Nat → Bool) (n : Nat) {j : Nat} (hj : j < n) :
    (rankTable keep n)[j]? = some (keptBelow keep j) :=
  rankTable_go_get keep n 0 0 #[] rfl rfl (fun _ h => absurd h (Nat.not_lt_zero _)) j hj

/-! ## Renumbering -/

/-- The kept nodes of `ns`, whose first node has id `i`, with new ids and premises by `rk`. -/
def renumber (keep : Nat → Bool) (rk : Nat → Nat) (ns : List Node) (i : Nat := 0) : List Node :=
  (ns.zipIdx i).filterMap fun (n, j) =>
    if keep j then some { n with id := rk j, premises := n.premises.map rk } else none

theorem renumber_cons_keep {keep : Nat → Bool} {rk : Nat → Nat} {n : Node} {ns : List Node}
    {i : Nat} (h : keep i = true) :
    renumber keep rk (n :: ns) i =
      { n with id := rk i, premises := n.premises.map rk } :: renumber keep rk ns (i + 1) := by
  simp [renumber, List.zipIdx_cons, h]

theorem renumber_cons_not_keep {keep : Nat → Bool} {rk : Nat → Nat} {n : Node} {ns : List Node}
    {i : Nat} (h : keep i = false) :
    renumber keep rk (n :: ns) i = renumber keep rk ns (i + 1) := by
  simp [renumber, List.zipIdx_cons, h]

theorem renumber_length_le (keep : Nat → Bool) (rk : Nat → Nat) (ns : List Node) (i : Nat) :
    (renumber keep rk ns i).length ≤ ns.length := by
  have := List.length_filterMap_le (fun (x : Node × Nat) =>
    if keep x.2 then some { x.1 with id := rk x.2, premises := x.1.premises.map rk } else none)
    (ns.zipIdx i)
  simpa [renumber] using this

/-- The conclusions of the premise ids, read through a renumbering that agrees on them. -/
theorem premiseTriples_map {done done' : Array Triple} {rk : Nat → Nat} :
    ∀ {ps : List Nat} {xs : List Triple},
    (∀ p ∈ ps, p < done.size → done'[rk p]? = done[p]?) →
    premiseTriples done ps = .ok xs → premiseTriples done' (ps.map rk) = .ok xs
  | [], xs, _, h => by cases h; rfl
  | p :: ps, xs, hp, h => by
    simp only [premiseTriples] at h
    split at h
    · cases h
    rename_i t ht
    split at h
    · cases h
    rename_i ts hts
    cases h
    have hlt : p < done.size := by
      rcases Nat.lt_or_ge p done.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at ht; cases ht
    have h1 : done'[rk p]? = some t := by rw [hp p (by simp) hlt, ht]
    have h2 := premiseTriples_map (fun q hq => hp q (by simp [hq])) hts
    simp only [List.map_cons, premiseTriples, h1, h2]

/-- Every premise of an accepted list of premise ids names an earlier node. -/
theorem premiseTriples_lt {done : Array Triple} :
    ∀ {ps : List Nat} {xs : List Triple}, premiseTriples done ps = .ok xs → ∀ p ∈ ps, p < done.size
  | [], _, _ => by simp
  | p :: ps, xs, h => by
    simp only [premiseTriples] at h
    split at h
    · cases h
    rename_i t ht
    split at h
    · cases h
    rename_i ts hts
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · rcases Nat.lt_or_ge q done.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at ht; cases ht
    · exact premiseTriples_lt hts q hq

/-- An accepted node has the next id, and its conclusion is what is accepted. -/
theorem checkNode_ok {rules : List Rule} {g : Graph} {done : Array Triple} {n : Node} {t : Triple}
    (h : checkNode rules g done n = .ok t) : n.id = done.size ∧ t = n.conclusion := by
  unfold checkNode at h
  split at h
  · cases h
  rename_i hid
  refine ⟨Classical.not_not.1 hid, ?_⟩
  split at h
  · split at h
    · cases h; rfl
    · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h; rfl
  · cases h

/-- A renumbered node is accepted when the nodes it names are accepted at their new ids. -/
theorem checkNode_renumber {rules : List Rule} {g : Graph} {done done' : Array Triple} {n : Node}
    {t : Triple} (rk : Nat → Nat) (h : checkNode rules g done n = .ok t)
    (hid : rk n.id = done'.size)
    (hp : ∀ p ∈ n.premises, p < done.size → done'[rk p]? = done[p]?) :
    checkNode rules g done' { n with id := rk n.id, premises := n.premises.map rk } = .ok t := by
  unfold checkNode at h ⊢
  split at h
  · cases h
  simp only [hid, ne_eq, not_true_eq_false, ite_false]
  split at h
  · rename_i hf
    rw [ite_eq_left hf]
    split at h
    · rename_i hc
      rw [ite_eq_left ⟨by simp [hc.1], hc.2⟩]
      exact h
    · cases h
  rename_i hf
  rw [ite_eq_right hf]
  split at h
  · cases h
  rename_i r hr
  split at h
  · cases h
  rename_i ps hps
  simp only [premiseTriples_map hp hps]
  split at h
  · cases h
  rename_i σ hσ
  try simp only [hσ]
  split at h
  · rename_i hok
    rw [ite_eq_left hok]
    exact h
  · cases h

theorem getElem?_push_lt {done : Array Triple} {t : Triple} {j : Nat} (h : j < done.size) :
    (done.push t)[j]? = done[j]? := by
  rw [Array.getElem?_push, ite_eq_right (by omega)]

/-- The renumbered kept nodes of an accepted list are accepted, each at its new id. -/
theorem checkNodes_renumber {rules : List Rule} {g : Graph} (keep : Nat → Bool)
    (rk : Nat → Nat) (N : Nat) (hrk : ∀ j < N, rk j = keptBelow keep j) :
    ∀ (ns : List Node) (i : Nat) (done done' out : Array Triple),
    i + ns.length ≤ N →
    (∀ n ∈ ns, keep n.id = true → ∀ p ∈ n.premises, p < n.id → keep p = true) →
    done.size = i → done'.size = keptBelow keep i →
    (∀ j < i, keep j = true → done'[keptBelow keep j]? = done[j]?) →
    checkNodes rules g ns done = .ok out →
    ∃ out', checkNodes rules g (renumber keep rk ns i) done' = .ok out' ∧
      out'.size = keptBelow keep (i + ns.length) ∧
      ∀ j < i + ns.length, keep j = true → out'[keptBelow keep j]? = out[j]?
  | [], i, done, done', out, _, _, hs, hs', hP, h => by
    cases h
    exact ⟨done', by simp [renumber, checkNodes], by simpa using hs', by simpa using hP⟩
  | n :: ns, i, done, done', out, hN, hcl, hs, hs', hP, h => by
    simp only [checkNodes] at h
    split at h
    · cases h
    rename_i t ht
    obtain ⟨hid, rfl⟩ := checkNode_ok ht
    have hlen : i + (n :: ns).length = (i + 1) + ns.length := by simp; omega
    rw [hlen]
    have hN' : i + 1 + ns.length ≤ N := by simp at hN; omega
    have hcl' : ∀ m ∈ ns, keep m.id = true → ∀ p ∈ m.premises, p < m.id → keep p = true :=
      fun m hm => hcl m (List.mem_cons_of_mem _ hm)
    cases hk : keep i with
    | true =>
      rw [renumber_cons_keep hk]
      have hn : checkNode rules g done' { n with id := rk i, premises := n.premises.map rk } =
          .ok n.conclusion := by
        have := checkNode_renumber (done' := done') rk ht (by rw [hid, hs, hrk i (by simp at hN; omega), hs'])
          (fun p hp hlt => by
            have hkp := hcl n (List.mem_cons_self ..) (by rw [hid, hs]; exact hk) p hp
              (by rw [hid]; exact hlt)
            rw [hrk p (by omega)]
            exact hP p (by omega) hkp)
        rwa [hid, hs] at this
      simp only [checkNodes, hn]
      refine checkNodes_renumber keep rk N hrk ns (i + 1) (done.push n.conclusion)
        (done'.push n.conclusion) out hN' hcl' (by simp [hs])
        (by simp [hs', keptBelow_succ_of_keep hk]) ?_ h
      intro j hj hkj
      rcases Nat.lt_or_ge j i with hji | hji
      · have hlt : keptBelow keep j < done'.size := by rw [hs']; exact keptBelow_lt hkj hji
        rw [getElem?_push_lt hlt, getElem?_push_lt (by omega)]
        exact hP j hji hkj
      · have hji : j = i := by omega
        subst hji
        rw [Array.getElem?_push, ite_eq_left hs'.symm, Array.getElem?_push, ite_eq_left hs.symm]
    | false =>
      rw [renumber_cons_not_keep hk]
      refine checkNodes_renumber keep rk N hrk ns (i + 1) (done.push n.conclusion) done' out hN'
        hcl' (by simp [hs]) (by rw [keptBelow_succ_of_not_keep hk]; exact hs') ?_ h
      intro j hj hkj
      have hji : j < i := by
        rcases Nat.lt_or_ge j i with hji | hji
        · exact hji
        · have : j = i := by omega
          subst this; rw [hk] at hkj; cases hkj
      rw [getElem?_push_lt (by omega)]
      exact hP j hji hkj

/-- An accepted list of nodes: its conclusions follow those accepted before it, and the id of
each node is its position. -/
theorem checkNodes_spec {rules : List Rule} {g : Graph} :
    ∀ {ns : List Node} {done out : Array Triple}, checkNodes rules g ns done = .ok out →
    out.toList = done.toList ++ ns.map (·.conclusion) ∧
      ∀ k (n : Node), ns[k]? = some n → n.id = done.size + k
  | [], done, out, h => by cases h; simp
  | n :: ns, done, out, h => by
    simp only [checkNodes] at h
    split at h
    · cases h
    rename_i t ht
    obtain ⟨hid, rfl⟩ := checkNode_ok ht
    obtain ⟨h1, h2⟩ := checkNodes_spec h
    refine ⟨by simp [h1], ?_⟩
    intro k m hm
    cases k with
    | zero => simp at hm; subst hm; simp [hid]
    | succ k =>
      have := h2 k m (by simpa using hm)
      simp at this; omega

/-! ## Backward reachability -/

/-- The premises of the node at position `i`, `[]` past the end. -/
def premsAt (arr : Array Node) (i : Nat) : List Nat := (arr[i]?.map (·.premises)).getD []

/-- The ids below `i` that the pending ids depend on, added to `kept`: from `i - 1` down to `0`,
a pending id is kept and its premises become pending. -/
def markNeeded (arr : Array Node) : Nat → Std.HashSet Nat → Std.HashSet Nat → Std.HashSet Nat
  | 0, _, kept => kept
  | i + 1, pend, kept =>
    if pend.contains i then markNeeded arr i (pend.insertMany (premsAt arr i)) (kept.insert i)
    else markNeeded arr i pend kept

theorem markNeeded_mono (arr : Array Node) :
    ∀ (i : Nat) (pend kept : Std.HashSet Nat) (x : Nat), kept.contains x = true →
    (markNeeded arr i pend kept).contains x = true
  | 0, _, _, _, h => h
  | i + 1, pend, kept, x, h => by
    simp only [markNeeded]
    split
    · exact markNeeded_mono arr i _ _ x (by simp [Std.HashSet.contains_insert, h])
    · exact markNeeded_mono arr i _ _ x h

theorem markNeeded_root (arr : Array Node) :
    ∀ (i : Nat) (pend kept : Std.HashSet Nat) (x : Nat), x < i → pend.contains x = true →
    (markNeeded arr i pend kept).contains x = true
  | 0, _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | i + 1, pend, kept, x, hx, hp => by
    simp only [markNeeded]
    split
    · rcases Nat.lt_or_ge x i with h | h
      · exact markNeeded_root arr i _ _ x h (by simp [Std.HashSet.contains_insertMany_list, hp])
      · have : x = i := by omega
        subst this
        exact markNeeded_mono arr _ _ _ _ (by simp [Std.HashSet.contains_insert])
    · rename_i hn
      rcases Nat.lt_or_ge x i with h | h
      · exact markNeeded_root arr i _ _ x h hp
      · have : x = i := by omega
        subst this; exact absurd hp hn

theorem markNeeded_bound (arr : Array Node) :
    ∀ (i : Nat) (pend kept : Std.HashSet Nat) (x : Nat),
    (markNeeded arr i pend kept).contains x = true → kept.contains x = true ∨ x < i
  | 0, _, _, _, h => .inl h
  | i + 1, pend, kept, x, h => by
    simp only [markNeeded] at h
    split at h
    · rcases markNeeded_bound arr i _ _ x h with h | h
      · rw [Std.HashSet.contains_insert] at h
        rcases Bool.or_eq_true_iff.1 h with h | h
        · right; have := beq_iff_eq.1 h; omega
        · exact .inl h
      · right; omega
    · rcases markNeeded_bound arr i _ _ x h with h | h
      · exact .inl h
      · right; omega

/-- The kept ids are closed under the premises that point to earlier nodes. -/
theorem markNeeded_closed (arr : Array Node) :
    ∀ (i : Nat) (pend kept : Std.HashSet Nat), (∀ y, kept.contains y = true → i ≤ y) →
    ∀ x, (markNeeded arr i pend kept).contains x = true → x < i →
    ∀ p ∈ premsAt arr x, p < x → (markNeeded arr i pend kept).contains p = true
  | 0, _, _, _, _, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | i + 1, pend, kept, hk, x, hx, hxi, p, hp, hpx => by
    simp only [markNeeded] at hx ⊢
    split at hx
    · rename_i hc
      simp only [hc, ite_true]
      rcases Nat.lt_or_ge x i with h | h
      · exact markNeeded_closed arr i _ _ (fun y hy => by
          rw [Std.HashSet.contains_insert] at hy
          rcases Bool.or_eq_true_iff.1 hy with hy | hy
          · exact Nat.le_of_eq (beq_iff_eq.1 hy)
          · have := hk y hy; omega) x hx h p hp hpx
      · have : x = i := by omega
        subst this
        exact markNeeded_root arr _ _ _ _ hpx
          (by simp [Std.HashSet.contains_insertMany_list, hp])
    · rename_i hc
      simp only [hc]
      rcases Nat.lt_or_ge x i with h | h
      · exact markNeeded_closed arr i _ _ (fun y hy => by have := hk y hy; omega) x hx h p hp hpx
      · rcases markNeeded_bound arr i _ _ x hx with h' | h'
        · have := hk x h'; omega
        · omega

/-- A kept id is pending at the start, or a premise of a later kept id. -/
theorem markNeeded_used (arr : Array Node) :
    ∀ (i : Nat) (pend kept : Std.HashSet Nat), (∀ y, kept.contains y = true → i ≤ y) →
    ∀ x, (markNeeded arr i pend kept).contains x = true → x < i →
    pend.contains x = true ∨ ∃ y, (markNeeded arr i pend kept).contains y = true ∧ y < i ∧
      x < y ∧ x ∈ premsAt arr y
  | 0, _, _, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | i + 1, pend, kept, hk, x, hx, hxi => by
    simp only [markNeeded] at hx ⊢
    split at hx
    · rename_i hc
      simp only [hc, ite_true]
      rcases Nat.lt_or_ge x i with h | h
      · rcases markNeeded_used arr i _ _ (fun y hy => by
          rw [Std.HashSet.contains_insert] at hy
          rcases Bool.or_eq_true_iff.1 hy with hy | hy
          · exact Nat.le_of_eq (beq_iff_eq.1 hy)
          · have := hk y hy; omega) x hx h with hp | ⟨y, hy, hyi, hxy, hxp⟩
        · rw [Std.HashSet.contains_insertMany_list] at hp
          rcases Bool.or_eq_true_iff.1 hp with hp | hp
          · exact .inl hp
          · exact .inr ⟨i, markNeeded_mono arr _ _ _ _ (by simp [Std.HashSet.contains_insert]),
              by omega, h, List.contains_iff_mem.1 hp⟩
        · exact .inr ⟨y, hy, by omega, hxy, hxp⟩
      · have : x = i := by omega
        subst this; exact .inl hc
    · rename_i hc
      simp only [hc]
      rcases Nat.lt_or_ge x i with h | h
      · rcases markNeeded_used arr i _ _ (fun y hy => by have := hk y hy; omega) x hx h with
          hp | ⟨y, hy, hyi, hxy, hxp⟩
        · exact .inl hp
        · exact .inr ⟨y, hy, by omega, hxy, hxp⟩
      · rcases markNeeded_bound arr i _ _ x hx with h' | h'
        · have := hk x h'; omega
        · omega

/-! ## Minimization -/

/-- The ids of the nodes whose conclusion is an instance of a query triple under the
certificate's mapping. -/
def Certificate.queryRoots (q : Graph) (c : Certificate) : List Nat :=
  let mu := c.muFast
  let inst : Std.HashSet Triple := Std.HashSet.ofList (q.toList.map (·.instantiate mu))
  (c.nodes.zipIdx).filterMap fun (n, i) => if inst.contains n.conclusion then some i else none

/-- The roots of a minimization: the query roots and the premises of the clash. -/
def Certificate.roots (q : Graph) (c : Certificate) : List Nat :=
  c.queryRoots q ++ (c.clash.map (·.premises)).getD []

/-- The ids of the nodes the roots depend on. -/
def Certificate.needed (q : Graph) (c : Certificate) : Std.HashSet Nat :=
  markNeeded c.nodes.toArray c.nodes.length (Std.HashSet.ofList (c.roots q)) ∅

-- @tg: implements:: [[openspec:certificates#Minimal certificates]]
/-- The certificate minimized for the query `q`: the nodes the query roots and the clash depend
on, renumbered in order; the goals are the query roots. The mapping and the envelope are kept. -/
def Certificate.minimize (q : Graph) (c : Certificate) : Certificate :=
  let kept := c.needed q
  let keep := fun i => kept.contains i
  let tbl := rankTable keep c.nodes.length
  let rk := fun i => (tbl[i]?).getD 0
  { c with nodes := renumber keep rk c.nodes,
           goals := (c.queryRoots q).map rk,
           clash := c.clash.map fun k => { k with premises := k.premises.map rk } }

theorem minimize_rk {q : Graph} {c : Certificate} {j : Nat} (hj : j < c.nodes.length) :
    ((rankTable (fun i => (c.needed q).contains i) c.nodes.length)[j]?).getD 0 =
      keptBelow (fun i => (c.needed q).contains i) j := by
  rw [rankTable_get _ _ hj]; rfl

theorem needed_root {q : Graph} {c : Certificate} {j : Nat} (hj : j < c.nodes.length)
    (hr : j ∈ c.roots q) : (c.needed q).contains j = true :=
  markNeeded_root _ _ _ _ _ hj (by simp [Std.HashSet.contains_ofList, hr])

theorem needed_lt {q : Graph} {c : Certificate} {j : Nat} (h : (c.needed q).contains j = true) :
    j < c.nodes.length := by
  rcases markNeeded_bound _ _ _ _ _ h with h | h
  · simp at h
  · simpa using h

/-- The kept nodes of an accepted certificate are closed under premises. -/
theorem needed_closed {rules : List Rule} {g : Graph} {q : Graph} {c : Certificate}
    {ts : Array Triple} (h : checkCert rules g c = .ok ts) :
    ∀ n ∈ c.nodes, (c.needed q).contains n.id = true → ∀ p ∈ n.premises, p < n.id →
      (c.needed q).contains p = true := by
  intro n hn hk p hp hpn
  obtain ⟨-, hids⟩ := checkNodes_spec h
  obtain ⟨k, hk'⟩ := List.getElem?_of_mem hn
  have hid : n.id = k := by simpa using hids k n hk'
  have hlt : n.id < c.nodes.length := by
    rw [hid]; exact (List.getElem?_eq_some_iff.1 hk').1
  exact markNeeded_closed _ _ _ _ (by simp) n.id hk hlt p
    (by simp [premsAt, List.getElem?_toArray, hid, hk', hp]) hpn

/-- The acceptance of the renumbered kept nodes of an accepted certificate. -/
theorem minimize_checkCert {rules : List Rule} {g : Graph} {q : Graph} {c : Certificate}
    {ts : Array Triple} (h : checkCert rules g c = .ok ts) :
    ∃ ts', checkCert rules g (c.minimize q) = .ok ts' ∧
      ∀ j < c.nodes.length, (c.needed q).contains j = true →
        ts'[keptBelow (fun i => (c.needed q).contains i) j]? = ts[j]? := by
  obtain ⟨ts', h1, -, h3⟩ := checkNodes_renumber (fun i => (c.needed q).contains i)
    (fun i => ((rankTable (fun i => (c.needed q).contains i) c.nodes.length)[i]?).getD 0)
    c.nodes.length (fun j hj => minimize_rk hj) c.nodes 0 #[] #[] ts (by simp)
    (needed_closed h) rfl rfl (fun _ h => absurd h (Nat.not_lt_zero _)) h
  exact ⟨ts', h1, fun j hj hk => h3 j (by simpa using hj) hk⟩

-- @tg: implements:: [[openspec:certificates#Minimal certificates]]
/-- Minimization keeps acceptance: a certificate accepted for `q` stays accepted for `q` once
minimized, so every soundness theorem of `checkQuery` applies to it. -/
theorem minimize_accepted {rules : List Rule} {g q : Graph} {c : Certificate}
    (h : checkQuery rules g q c = .ok ()) : checkQuery rules g q (c.minimize q) = .ok () := by
  unfold checkQuery at h
  split at h
  · cases h
  rename_i ts hts
  simp only at h
  split at h
  · rename_i hall
    obtain ⟨ts', h1, h3⟩ := minimize_checkCert (q := q) hts
    obtain ⟨hconcl, -⟩ := checkNodes_spec hts
    unfold checkQuery
    rw [h1]
    simp only
    have hmu : (c.minimize q).muFast = c.muFast := rfl
    rw [hmu, ite_eq_left]
    rw [List.all_eq_true]
    intro t ht
    have := List.all_eq_true.1 hall t ht
    rw [Std.HashSet.contains_ofList, List.contains_iff_mem, Array.mem_toList_iff] at this
    obtain ⟨j, hj⟩ := Array.getElem?_of_mem this
    have hj' : ts.toList[j]? = some (t.instantiate c.muFast) := by simpa using hj
    rw [hconcl] at hj'
    simp only [List.nil_append, List.getElem?_map] at hj'
    obtain ⟨n, hn, hnc⟩ := Option.map_eq_some_iff.1 hj'
    have hjl : j < c.nodes.length := (List.getElem?_eq_some_iff.1 hn).1
    have hroot : j ∈ c.roots q := by
      refine List.mem_append_left _ (List.mem_filterMap.2 ⟨(n, j), ?_, ?_⟩)
      · exact List.mem_zipIdx_iff_getElem?.2 hn
      · simp only
        rw [ite_eq_left]
        rw [Std.HashSet.contains_ofList, List.contains_iff_mem, hnc]
        exact List.mem_map.2 ⟨t, Graph.mem_toList.2 (Graph.mem_toList.1 ht), rfl⟩
    have hk := needed_root hjl hroot
    have := h3 j hjl hk
    rw [hj] at this
    rw [Std.HashSet.contains_ofList, List.contains_iff_mem, Array.mem_toList_iff]
    exact Array.mem_of_getElem? this
  · cases h

-- @tg: implements:: [[openspec:certificates#Minimal certificates]]
/-- Minimization keeps the acceptance of a clash certificate. -/
theorem minimize_accepted_clash {rules : List Rule} {clashes : List ClashRule} {g q : Graph}
    {c : Certificate} (h : checkClash rules clashes g c = .ok ()) :
    checkClash rules clashes g (c.minimize q) = .ok () := by
  unfold checkClash at h
  split at h
  · cases h
  rename_i ts hts
  obtain ⟨ts', h1, h3⟩ := minimize_checkCert (q := q) hts
  obtain ⟨hconcl, -⟩ := checkNodes_spec hts
  have hsize : ts.size = c.nodes.length := by
    have := congrArg List.length hconcl; simpa using this
  unfold checkClash
  rw [h1]
  simp only
  split at h
  · cases h
  rename_i k hk
  simp only [Certificate.minimize, hk, Option.map_some]
  split at h
  · cases h
  rename_i r hr
  split at h
  · cases h
  rename_i ps hps
  rw [premiseTriples_map (fun p hp hp' => by
      have hpl : p < c.nodes.length := by rw [← hsize]; exact hp'
      rw [minimize_rk hpl]
      exact h3 p hpl (needed_root hpl (List.mem_append_right _ (by simp [hk, hp])))) hps]
  exact h

/-- Minimization never adds nodes. -/
theorem minimize_length_le (q : Graph) (c : Certificate) :
    (c.minimize q).nodes.length ≤ c.nodes.length := by
  simp only [Certificate.minimize]
  exact renumber_length_le _ _ _ _

/-- Each node of a minimized certificate is a node of the original, renumbered: the same
conclusion and rule, and as many premises. -/
theorem minimize_node {q : Graph} {c : Certificate} {n' : Node} (h : n' ∈ (c.minimize q).nodes) :
    ∃ n ∈ c.nodes, n'.conclusion = n.conclusion ∧ n'.rule = n.rule ∧
      n'.premises.length = n.premises.length := by
  simp only [Certificate.minimize, renumber] at h
  obtain ⟨⟨n, j⟩, hm, hf⟩ := List.mem_filterMap.1 h
  split at hf
  · cases hf
    exact ⟨n, List.fst_mem_of_mem_zipIdx hm, rfl, rfl, by simp⟩
  · cases hf

-- @tg: implements:: [[openspec:certificates#Minimal certificates]]
/-- A minimized certificate is reachability-minimal: each node is a goal (it concludes an
instance of a query triple), a premise of the clash, or a premise of a later node. -/
theorem minimize_used {q : Graph} {c : Certificate} {n' : Node} (h : n' ∈ (c.minimize q).nodes) :
    n'.id ∈ (c.minimize q).goals ∨
      (∃ k, (c.minimize q).clash = some k ∧ n'.id ∈ k.premises) ∨
      ∃ m ∈ (c.minimize q).nodes, n'.id < m.id ∧ n'.id ∈ m.premises := by
  simp only [Certificate.minimize, renumber] at h
  obtain ⟨⟨n, j⟩, hm, hf⟩ := List.mem_filterMap.1 h
  split at hf
  · rename_i hkj
    cases hf
    have hjn := List.mem_zipIdx_iff_getElem?.1 hm
    have hjl : j < c.nodes.length := (List.getElem?_eq_some_iff.1 hjn).1
    simp only at hkj ⊢
    rw [minimize_rk hjl]
    rcases markNeeded_used _ _ _ _ (by simp) j hkj (by simpa using hjl) with hp | ⟨y, hy, hyl, hjy, hjp⟩
    · rw [Std.HashSet.contains_ofList, List.contains_iff_mem] at hp
      rcases List.mem_append.1 hp with hp | hp
      · left
        simp only [Certificate.minimize]
        exact List.mem_map.2 ⟨j, hp, minimize_rk hjl⟩
      · right; left
        cases hc : c.clash with
        | none => simp [hc] at hp
        | some k =>
          simp only [hc, Option.map_some, Option.getD_some] at hp
          let rk' : Nat → Nat := fun i => ((rankTable (fun i => (c.needed q).contains i) c.nodes.length)[i]?).getD 0
          exact ⟨{ k with premises := k.premises.map rk' }, by simp [Certificate.minimize, hc, rk'], List.mem_map.2 ⟨j, hp, minimize_rk hjl⟩⟩
    · right; right
      have hyl' : y < c.nodes.length := by simpa using hyl
      obtain ⟨ny, hny⟩ : ∃ ny, c.nodes[y]? = some ny :=
        ⟨_, List.getElem?_eq_getElem hyl'⟩
      have hjp' : j ∈ ny.premises := by simpa [premsAt, List.getElem?_toArray, hny] using hjp
      let rk' : Nat → Nat := fun i => ((rankTable (fun i => (c.needed q).contains i) c.nodes.length)[i]?).getD 0
      refine ⟨{ ny with id := keptBelow (fun i => (c.needed q).contains i) y, premises := ny.premises.map rk' }, ?_, keptBelow_lt hkj hjy, ?_⟩
      · simp only [Certificate.minimize, renumber]
        refine List.mem_filterMap.2 ⟨(ny, y), List.mem_zipIdx_iff_getElem?.2 hny, ?_⟩
        have hy' : (c.needed q).contains y = true := hy
        simp only [hy', ite_true, Option.some.injEq, Node.mk.injEq]
        exact ⟨minimize_rk hyl', trivial, trivial, rfl⟩
      · exact List.mem_map.2 ⟨j, hjp', minimize_rk hjl⟩
  · cases hf

end LeanRDF.Cert
