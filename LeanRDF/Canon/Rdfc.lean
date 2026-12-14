module
public import LeanRDF.Canon.Hash
public import LeanRDF.Canon.Label

@[expose] public section

/-!
# RDFC-1.0 canonicalization

`canonicalLabels` runs the RDFC-1.0 canonicalization algorithm (§4.4.3) and returns the
canonical issue order of the blank nodes, with the relabeling that sends the `i`-th of them to
`_:c14n<i>`. `canonicalNQuads` writes the relabeled dataset as sorted canonical N-Quads (§4.4.3
step 6, §4.3).

The relabeling is applied as a composition of swaps (`LeanRDF.Canon.Label`), so it is a
bijection however the order was chosen: `canonicalLabels_injective` and `canonical_iso` hold for
every labeling, and need no proof about the hashing. The swaps are applied through a `SwapMap`,
one hash-map lookup per blank node, proven equal to the list of swaps
(`Labeling.renameFast_eq`, `swapsFor_eq_swapsForFast`); the issuers of Hash N-Degree Quads are persistent, and hashes are
memoized (`LeanRDF.Canon.Hash`), so a symmetric structure costs its work limit, not more.
Steps 2 to 4 of §4.4.3 are pure functions (`bnodeQuads`, `firstDegreeHashes`, `hashGroups`,
`uniqueByHash`) with lemmas that state their results through `datasetBNodes`,
`firstDegreeSignature` and `firstDegreeHash`. That isomorphic datasets get the same output is
proven where distinct blank nodes have distinct first-degree hashes (`FirstDegreeDistinct`,
decided by `firstDegreeDistinct`): there Hash N-Degree Quads never runs
(`canonicalLabelsWith_distinct`), and `canonicalNQuadsWith_iso` holds for every hash function.
Beyond that fragment it is tested on the W3C rdf-canon suite.
-- SIMPLIFICATION: [[simplifications#Canonicity is tested, not proven]]
-/

namespace LeanRDF.Canon

/-- The canonical label of the `i`-th blank node: `c14n<i>`. -/
def c14n (i : Nat) : BlankNode := ⟨"c14n" ++ toString i⟩

/-- The swaps that send the `i`-th blank node of `order` to `c14n i`: the `i`-th swap exchanges
`c14n i` with the image of the `i`-th blank node under the swaps before it. -/
def swapsFor (order : List BlankNode) : List (BlankNode × BlankNode) :=
  (order.zip (List.range order.length)).foldl
    (fun acc (b, i) => acc ++ [(applySwaps acc b, c14n i)]) []

/-- `swapsFor`, computed with a `SwapMap` for the images, so one lookup per blank node instead
of one step per earlier swap (`swapsFor_eq_swapsForFast`). -/
def swapsForFast (order : List BlankNode) : List (BlankNode × BlankNode) :=
  let r := (order.zip (List.range order.length)).foldl
    (fun (st : SwapMap × Array (BlankNode × BlankNode)) (b, i) =>
      let a := st.1.apply b
      (st.1.push a (c14n i), st.2.push (a, c14n i))) ({}, #[])
  r.2.toList

private theorem foldl_fast (L : List (BlankNode × Nat)) : ∀ (m : SwapMap)
    (arr : Array (BlankNode × BlankNode)), m.Represents arr.toList →
    let r := L.foldl (fun (st : SwapMap × Array (BlankNode × BlankNode)) (b, i) =>
      let a := st.1.apply b
      (st.1.push a (c14n i), st.2.push (a, c14n i))) (m, arr)
    r.1.Represents r.2.toList ∧
      r.2.toList = L.foldl (fun acc (b, i) => acc ++ [(applySwaps acc b, c14n i)]) arr.toList := by
  induction L with
  | nil => intro m arr h; exact ⟨h, rfl⟩
  | cons p L ih =>
    intro m arr h
    obtain ⟨b, i⟩ := p
    simp only [List.foldl_cons]
    have h' : (m.push (m.apply b) (c14n i)).Represents (arr.push (m.apply b, c14n i)).toList := by
      rw [Array.toList_push]
      exact SwapMap.represents_push h _ _
    obtain ⟨h1, h2⟩ := ih _ _ h'
    refine ⟨h1, ?_⟩
    rw [h2, Array.toList_push, h.1 b]

theorem swapsFor_eq_fast (order : List BlankNode) : swapsForFast order = swapsFor order :=
  (foldl_fast _ {} #[] SwapMap.represents_empty).2

/-- Compiled code runs `swapsForFast` for `swapsFor`. -/
@[csimp] theorem swapsFor_eq_swapsForFast : @swapsFor = @swapsForFast :=
  funext fun order => (swapsFor_eq_fast order).symm

/-- A canonical labeling: the canonical issue order and the relabeling it gives. -/
structure Labeling where
  order : List BlankNode
  swaps : List (BlankNode × BlankNode) := swapsFor order

/-- The relabeling of blank nodes. -/
def Labeling.rename (σ : Labeling) : BlankNode → BlankNode := applySwaps σ.swaps

/-- The relabeling as computed: `m.apply` for `m := SwapMap.ofList σ.swaps`, one lookup per
blank node instead of one step per swap. Bind the result once; each call builds the map. -/
def Labeling.renameFast (σ : Labeling) : BlankNode → BlankNode := (SwapMap.ofList σ.swaps).apply

theorem Labeling.renameFast_eq (σ : Labeling) : σ.renameFast = σ.rename :=
  funext (SwapMap.ofList_represents σ.swaps).1

/-- The labeling as a list from input label to canonical label, in issue order. -/
def Labeling.toList (σ : Labeling) : List (String × String) :=
  let m := SwapMap.ofList σ.swaps
  σ.order.map fun b => (b.label, (m.apply b).label)

/-- The default work limit: Hash N-Degree Quads calls and permutations together, for a dataset
with `n` blank nodes that share a first-degree hash. -/
def defaultLimit (n : Nat) : Nat := 10000 + 100 * n

/-! ## Steps 2 to 4 of §4.4.3 as pure functions

Step 2 maps each blank node to the quads that mention it (`bnodeQuads`), step 3 computes the
first-degree hashes (`firstDegreeHashes`) and groups the blank nodes by hash (`hashGroups`), and
step 4 issues canonical labels to the blank nodes whose hash no other blank node shares
(`uniqueByHash`). Each function has a lemma that states its result through `datasetBNodes`,
`firstDegreeSignature` and `firstDegreeHash`, which the canonicity theorems below read. -/

-- @tg: implements:: [[openspec:rdf-canonicalization#Canonicity fragment decision]]
/-- The blank nodes of a dataset, at any depth, each once, in order of first occurrence in
`toList`. -/
def datasetBNodes (d : Dataset) : List BlankNode := (d.toList.flatMap quadBNodes).eraseDups

/-- The string that Hash First Degree Quads (§4.6) hashes for `b`: the quads of `d` that mention
`b`, with `b` written `_:a` and every other blank node `_:z`, sorted and joined. -/
def firstDegreeSignature (d : Dataset) (b : BlankNode) : String :=
  String.join (sortStrings ((d.toList.filter (b ∈ quadBNodes ·)).map
    (quadWith fun x => if x = b then "a" else "z")))

/-- The first-degree hash of `b` in `d` (§4.6). -/
def firstDegreeHash (hash : HashFn) (d : Dataset) (b : BlankNode) : String :=
  hash (firstDegreeSignature d b)

/-- The blank node to quads map and the blank nodes in order of first occurrence. -/
abbrev BNodeQuads := Std.HashMap BlankNode (List Quad) × Array BlankNode

/-- Step 2 for one blank node `b` of a quad `q`: put `q` in front of the quads of `b`, and record
`b` when it is new. -/
def addBNode (q : Quad) : BNodeQuads → BlankNode → BNodeQuads
  | (quadsOf, nodes), b =>
    match quadsOf.get? b with
    | some qs => (quadsOf.insert b (q :: qs), nodes)
    | none => (quadsOf.insert b [q], nodes.push b)

/-- Step 2 for one quad, each of its blank nodes once. -/
def addQuadBNodes (st : BNodeQuads) (q : Quad) : BNodeQuads :=
  (quadBNodes q).eraseDups.foldl (addBNode q) st

/-- Step 2 (§4.4.3): the blank node to quads map, each quad once per blank node and newest first,
and the blank nodes in order of first occurrence. -/
def bnodeQuads (d : Dataset) : BNodeQuads :=
  d.toList.foldl addQuadBNodes ({}, #[])

/-- Step 3 (§4.4.3), first half: the first-degree hash of each blank node. -/
def firstDegreeHashes (hash : HashFn) (quadsOf : Std.HashMap BlankNode (List Quad))
    (nodes : Array BlankNode) : Std.HashMap BlankNode String :=
  nodes.foldl (fun m b => m.insert b (hashFirstDegree hash ((quadsOf.getD b []).reverse) b)) {}

/-- Step 3 for one blank node: append it to the group of its hash. The group is taken out of the
map before the push, so that the push does not copy it. -/
def addToGroup (firstDegree : Std.HashMap BlankNode String)
    (byHash : Std.HashMap String (Array BlankNode)) (b : BlankNode) :
    Std.HashMap String (Array BlankNode) :=
  let h := firstDegree.getD b ""
  let bs := byHash.getD h #[]
  (byHash.erase h).insert h (bs.push b)

/-- Step 3 (§4.4.3), second half: the blank nodes by first-degree hash, each group in the order
of `nodes`. -/
def hashGroups (firstDegree : Std.HashMap BlankNode String) (nodes : Array BlankNode) :
    Std.HashMap String (Array BlankNode) :=
  nodes.foldl (addToGroup firstDegree) {}

/-- Step 4 (§4.4.3): the blank nodes alone in their hash group, in the order of `hashes`. -/
def uniqueByHash (byHash : Std.HashMap String (Array BlankNode)) (hashes : List String) :
    List BlankNode :=
  hashes.filterMap fun h => let bs := byHash.getD h #[]; if bs.size = 1 then bs[0]? else none

/-- The hash groups of more than one blank node, in the order of `hashes`. -/
def sharedGroups (byHash : Std.HashMap String (Array BlankNode)) (hashes : List String) :
    List (Array BlankNode) :=
  hashes.filterMap fun h => let bs := byHash.getD h #[]; if bs.size > 1 then some bs else none

/-- Step 5 (§4.4.3): the shared hashes, in hash order, by N-degree hashing. -/
def issueShared (hash : HashFn) (limit : Nat) (quadsOf : Std.HashMap BlankNode (List Quad))
    (firstDegree : Std.HashMap BlankNode String) (shared : List (Array BlankNode))
    (canonical : Issuer) : Except String Issuer := do
  let mut canonical := canonical
  for bs in shared do
    let ctx : Ctx := { hash, quadsOf, firstDegree, canonical, limit }
    -- each result keeps only the blank nodes its issuer issued, newest first
    let mut results : Array (String × List BlankNode) := #[]
    let mut work : WorkState := {}
    for b in bs do
      if (canonical.find? b).isSome then continue
      let temp := (({ pfx := "b" } : Issuer).issue b).2
      let ctx := { ctx with canonical }
      let ((r, iss), w) ← (hashNDegree ctx b temp).run work
      work := w
      results := results.push (r, iss.issued)
    for (_, issued) in results.toList.mergeSort (fun a b => decide (a.1 ≤ b.1)) do
      for b in issued.reverse do
        canonical := (canonical.issue b).2
  return canonical

/-- Run RDFC-1.0 (§4.4.3) with a hash function and a work limit. -/
def canonicalLabelsWith (hash : HashFn) (limit : Nat → Nat) (d : Dataset) :
    Except String Labeling := do
  -- Step 2: the blank node to quads map, each quad once per blank node.
  let (quadsOf, nodes) := bnodeQuads d
  -- Step 3: first-degree hashes, and the hash to blank nodes map.
  let firstDegree := firstDegreeHashes hash quadsOf nodes
  let byHash := hashGroups firstDegree nodes
  -- Step 4: blank nodes with a unique first-degree hash, in hash order.
  let hashes := sortStrings (byHash.toList.map (·.1))
  let canonical := ({ pfx := "c14n" } : Issuer).issueFresh (uniqueByHash byHash hashes)
  -- Step 5: the shared hashes, in hash order, by N-degree hashing.
  let shared := sharedGroups byHash hashes
  let nShared := shared.foldl (· + ·.size) 0
  let canonical ← issueShared hash (limit nShared) quadsOf firstDegree shared canonical
  return { order := canonical.order }

-- @tg: implements:: [[openspec:rdf-canonicalization#Canonical labeling]]
-- @tg: implements:: [[openspec:rdf-canonicalization#Triple terms in canonicalization]]
/-- RDFC-1.0 with SHA-256 and the default work limit. -/
def canonicalLabels (d : Dataset) : Except String Labeling :=
  canonicalLabelsWith sha256 defaultLimit d

/-- The canonical dataset: the input relabeled by its canonical labeling. -/
def canonicalize (σ : Labeling) (d : Dataset) : Dataset :=
  let m := SwapMap.ofList σ.swaps
  d.renameBNodes m.apply

/-- A relabeled dataset as canonical N-Quads lines in code-point order. -/
def nquadsSorted (d : Dataset) : String :=
  String.join (sortStrings (d.toList.map (quadWith (·.label))))

-- @tg: implements:: [[openspec:rdf-canonicalization#Canonical N-Quads]]
/-- The canonical N-Quads of a dataset under a hash function (RDFC-1.0 §4.4.3 step 6). -/
def canonicalNQuadsWith (hash : HashFn) (d : Dataset) : Except String String := do
  let σ ← canonicalLabelsWith hash defaultLimit d
  return nquadsSorted (canonicalize σ d)

/-- The canonical N-Quads of a dataset: RDFC-1.0 with SHA-256. -/
def canonicalNQuads (d : Dataset) : Except String String :=
  canonicalNQuadsWith sha256 d

-- @tg: implements:: [[openspec:rdf-canonicalization#Canonical isomorphism]]
/-- Every canonical labeling is injective on blank nodes (indeed a bijection), in particular on
the blank nodes of its input. -/
theorem canonicalLabels_injective (σ : Labeling) :
    ∀ a b, σ.rename a = σ.rename b → a = b :=
  (applySwaps_bijective σ.swaps).1

-- @tg: implements:: [[openspec:rdf-canonicalization#Canonical isomorphism]]
/-- The canonical dataset is isomorphic to its input. -/
theorem canonical_iso (σ : Labeling) (d : Dataset) : Dataset.Iso d (canonicalize σ d) := by
  show Dataset.Iso d (d.renameBNodes σ.renameFast)
  rw [Labeling.renameFast_eq]
  exact Dataset.iso_renameBNodes (applySwaps_bijective σ.swaps) d

/-! ## Canonicity where first-degree hashes are distinct

The lemmas below state steps 2 to 4 through `datasetBNodes`, `firstDegreeSignature` and
`firstDegreeHash`, and prove that on the fragment `FirstDegreeDistinct` isomorphic datasets get
equal canonical N-Quads. No lemma unfolds `hashNDegree`. -/

/-! ### List lemmas -/

theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α) : l.eraseDups.Nodup := by
  match l with
  | [] => simp
  | a :: as =>
    rw [List.eraseDups_cons, List.nodup_cons]
    have : (as.filter fun b => !b == a).length < as.length + 1 :=
      Nat.lt_add_one_of_le (List.length_filter_le _ as)
    refine ⟨?_, nodup_eraseDups _⟩
    simp
termination_by l.length

theorem eraseDups_filter {α : Type} [BEq α] [LawfulBEq α] (p : α → Bool) (l : List α) :
    (l.filter p).eraseDups = l.eraseDups.filter p := by
  match l with
  | [] => simp
  | a :: as =>
    have hlt : (as.filter fun b => !b == a).length < as.length + 1 :=
      Nat.lt_add_one_of_le (List.length_filter_le _ as)
    rw [List.eraseDups_cons]
    by_cases hp : p a
    · rw [List.filter_cons_of_pos hp, List.eraseDups_cons, List.filter_cons_of_pos hp,
        List.filter_filter, ← eraseDups_filter p _, List.filter_filter]
      congr 2
      exact List.filter_congr fun x _ => Bool.and_comm _ _
    · rw [List.filter_cons_of_neg hp, List.filter_cons_of_neg hp, ← eraseDups_filter p _,
        List.filter_filter]
      congr 1
      refine List.filter_congr fun x _ => ?_
      by_cases hx : x = a
      · subst hx; simp [hp]
      · simp [hx]
termination_by l.length

theorem eq_of_map_eq {α β : Type} {k : α → β} {l₁ l₂ : List α} {s : List α}
    (h₁ : ∀ a ∈ l₁, a ∈ s) (h₂ : ∀ a ∈ l₂, a ∈ s) (hk : ∀ a ∈ s, ∀ b ∈ s, k a = k b → a = b)
    (h : l₁.map k = l₂.map k) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a l ih =>
    cases l₂ with
    | nil => simp at h
    | cons b m =>
      simp only [List.map_cons, List.cons.injEq] at h
      rw [hk a (h₁ a List.mem_cons_self) b (h₂ b List.mem_cons_self) h.1,
        ih (fun x hx => h₁ x (List.mem_cons_of_mem _ hx)) (fun x hx => h₂ x (List.mem_cons_of_mem _ hx)) h.2]

/-! ### Step 2 -/

theorem addBNode_fst (q : Quad) (st : BNodeQuads) (b : BlankNode) :
    (addBNode q st b).1 = st.1.insert b (q :: st.1.getD b []) := by
  obtain ⟨m, ns⟩ := st
  simp only [addBNode]
  split
  · next qs h => simp only [Std.HashMap.get?_eq_getElem?] at h; simp [Std.HashMap.getD_eq_getD_getElem?, h]
  · next h => simp only [Std.HashMap.get?_eq_getElem?] at h; simp [Std.HashMap.getD_eq_getD_getElem?, h]

theorem addBNode_snd (q : Quad) (st : BNodeQuads) (b : BlankNode) :
    (addBNode q st b).2 = if b ∈ st.1 then st.2 else st.2.push b := by
  obtain ⟨m, ns⟩ := st
  simp only [addBNode]
  split
  · next qs h =>
    simp only [Std.HashMap.get?_eq_getElem?] at h
    have : b ∈ m := Std.HashMap.mem_iff_isSome_getElem?.2 (by rw [h]; rfl)
    simp [this]
  · next h =>
    simp only [Std.HashMap.get?_eq_getElem?] at h
    have : b ∉ m := fun hm => by
      have := Std.HashMap.mem_iff_isSome_getElem?.1 hm; rw [h] at this; exact absurd this (by simp)
    simp [this]

theorem foldl_addBNode (q : Quad) (E : List BlankNode) (hE : E.Nodup) (st : BNodeQuads) :
    (∀ b, (E.foldl (addBNode q) st).1.getD b [] =
      if b ∈ E then q :: st.1.getD b [] else st.1.getD b []) ∧
    (∀ b, b ∈ (E.foldl (addBNode q) st).1 ↔ b ∈ st.1 ∨ b ∈ E) ∧
    (E.foldl (addBNode q) st).2.toList = st.2.toList ++ E.filter (fun b => b ∉ st.1) := by
  induction E generalizing st with
  | nil => simp
  | cons a E ih =>
    rw [List.nodup_cons] at hE
    obtain ⟨h1, h2, h3⟩ := ih hE.2 (addBNode q st a)
    simp only [List.foldl_cons]
    refine ⟨fun b => ?_, fun b => ?_, ?_⟩
    · rw [h1, addBNode_fst, Std.HashMap.getD_insert]
      by_cases hb : b = a
      · subst hb; simp [hE.1]
      · have : (a == b) = false := by simp; exact fun e => hb e.symm
        simp [hb, this]
    · rw [h2, addBNode_fst, Std.HashMap.mem_insert]
      simp only [beq_iff_eq, List.mem_cons]
      constructor
      · rintro ((e | h) | h)
        · exact .inr (.inl e.symm)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | e | h)
        · exact .inl (.inr h)
        · exact .inl (.inl e.symm)
        · exact .inr h
    · rw [h3, addBNode_snd, addBNode_fst]
      have hf : E.filter (fun b => decide (b ∉ st.1.insert a (q :: st.1.getD a []))) =
          E.filter (fun b => decide (b ∉ st.1)) := by
        refine List.filter_congr fun x hx => ?_
        have : x ≠ a := fun e => hE.1 (e ▸ hx)
        simp only [Std.HashMap.mem_insert, beq_iff_eq]
        simp [Ne.symm this]
      rw [hf]
      by_cases ha : a ∈ st.1
      · simp [ha]
      · simp [ha]


/-- What step 2 has computed after the quads `L`. -/
def BNodeQuadsOf (L : List Quad) (st : BNodeQuads) : Prop :=
  (∀ b, (st.1.getD b []).reverse = L.filter (b ∈ quadBNodes ·)) ∧
  (∀ b, b ∈ st.1 ↔ b ∈ L.flatMap quadBNodes) ∧
  st.2.toList = (L.flatMap quadBNodes).eraseDups

theorem addQuadBNodes_of {L : List Quad} {st : BNodeQuads} (h : BNodeQuadsOf L st) (q : Quad) :
    BNodeQuadsOf (L ++ [q]) (addQuadBNodes st q) := by
  obtain ⟨h1, h2, h3⟩ := foldl_addBNode q _ (nodup_eraseDups (quadBNodes q)) st
  obtain ⟨g1, g2, g3⟩ := h
  unfold addQuadBNodes
  refine ⟨fun b => ?_, fun b => ?_, ?_⟩
  · rw [h1, List.filter_append, ← g1]
    by_cases hb : b ∈ quadBNodes q
    · simp [hb]
    · simp [hb]
  · rw [h2, g2]; simp
  · rw [h3, g3, List.flatMap_append, List.eraseDups_append, List.flatMap_singleton,
      List.removeAll, eraseDups_filter]
    congr 1
    refine List.filter_congr fun x _ => ?_
    rw [List.elem_eq_mem, decide_not, Bool.not_inj_iff, decide_eq_decide]; exact g2 x

theorem foldl_addQuadBNodes (L₀ L : List Quad) (st : BNodeQuads) (h : BNodeQuadsOf L₀ st) :
    BNodeQuadsOf (L₀ ++ L) (L.foldl addQuadBNodes st) := by
  induction L generalizing L₀ st with
  | nil => simpa using h
  | cons q L ih =>
    have := ih (L₀ ++ [q]) _ (addQuadBNodes_of h q)
    simpa using this

theorem bnodeQuads_of (d : Dataset) : BNodeQuadsOf d.toList (bnodeQuads d) := by
  have := foldl_addQuadBNodes [] d.toList ({}, #[]) ⟨fun b => by simp, fun b => by simp, by simp⟩
  rw [List.nil_append] at this
  exact this

/-- Step 2 lists the blank nodes of `datasetBNodes`, and maps each to the quads that mention it,
newest first. -/
theorem bnodeQuads_spec (d : Dataset) :
    (bnodeQuads d).2.toList = datasetBNodes d ∧
      ∀ b, ((bnodeQuads d).1.getD b []).reverse = d.toList.filter (b ∈ quadBNodes ·) :=
  ⟨(bnodeQuads_of d).2.2, (bnodeQuads_of d).1⟩

theorem mem_datasetBNodes {d : Dataset} {b : BlankNode} :
    b ∈ datasetBNodes d ↔ ∃ q ∈ d, b ∈ quadBNodes q := by
  simp [datasetBNodes]

theorem nodup_datasetBNodes (d : Dataset) : (datasetBNodes d).Nodup := nodup_eraseDups _

/-! ### Step 3 -/

theorem foldl_insert_getD {α β : Type} [BEq α] [LawfulBEq α] [Hashable α] (F : α → β) (fb : β)
    (l : List α) (m : Std.HashMap α β) (x : α) :
    (l.foldl (fun m b => m.insert b (F b)) m).getD x fb = if x ∈ l then F x else m.getD x fb := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, Std.HashMap.getD_insert]
    by_cases hx : x ∈ l
    · simp [hx]
    · by_cases ha : x = a
      · subst ha; simp
      · have : (a == x) = false := by simp; exact fun e => ha e.symm
        simp [hx, ha, this]

theorem firstDegreeHash_eq (hash : HashFn) (d : Dataset) (b : BlankNode) :
    firstDegreeHash hash d b = hashFirstDegree hash (d.toList.filter (b ∈ quadBNodes ·)) b := rfl

/-- Step 3 computes `firstDegreeHash` for every blank node of the dataset. -/
theorem firstDegreeHashes_spec (hash : HashFn) (d : Dataset) {b : BlankNode}
    (hb : b ∈ datasetBNodes d) :
    (firstDegreeHashes hash (bnodeQuads d).1 (bnodeQuads d).2).getD b "" =
      firstDegreeHash hash d b := by
  unfold firstDegreeHashes
  rw [← Array.foldl_toList, foldl_insert_getD, (bnodeQuads_spec d).1]
  simp only [hb, ↓reduceIte]
  rw [(bnodeQuads_spec d).2, firstDegreeHash_eq]

theorem foldl_addToGroup (fd : Std.HashMap BlankNode String) (l : List BlankNode)
    (m : Std.HashMap String (Array BlankNode)) (h : String) :
    (l.foldl (addToGroup fd) m).getD h #[] =
      m.getD h #[] ++ (l.filter (fun b => fd.getD b "" == h)).toArray ∧
    (h ∈ l.foldl (addToGroup fd) m ↔ h ∈ m ∨ ∃ b ∈ l, fd.getD b "" = h) := by
  induction l generalizing m with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, (ih _).1, (ih _).2]
    simp only [addToGroup, Std.HashMap.getD_insert, Std.HashMap.getD_erase, Std.HashMap.mem_insert,
      Std.HashMap.mem_erase, beq_iff_eq]
    constructor
    · by_cases ha : fd.getD a "" = h
      · simp [ha]
      · simp [ha]
    · constructor
      · rintro ((e | ⟨-, hm⟩) | ⟨b, hb, e⟩)
        · exact .inr ⟨a, by simp, e⟩
        · exact .inl hm
        · exact .inr ⟨b, by simp [hb], e⟩
      · rintro (hm | ⟨b, hb, e⟩)
        · by_cases ha : fd.getD a "" = h
          · exact .inl (.inl ha)
          · exact .inl (.inr ⟨by simpa using ha, hm⟩)
        · rcases List.mem_cons.1 hb with rfl | hb
          · exact .inl (.inl e)
          · exact .inr ⟨b, hb, e⟩

/-- Step 3 groups the blank nodes of the dataset by `firstDegreeHash`, in the order of
`datasetBNodes`. -/
theorem hashGroups_spec (hash : HashFn) (d : Dataset) (h : String) :
    (hashGroups (firstDegreeHashes hash (bnodeQuads d).1 (bnodeQuads d).2) (bnodeQuads d).2).getD
        h #[] = ((datasetBNodes d).filter (firstDegreeHash hash d · == h)).toArray ∧
    (h ∈ hashGroups (firstDegreeHashes hash (bnodeQuads d).1 (bnodeQuads d).2) (bnodeQuads d).2 ↔
      ∃ b ∈ datasetBNodes d, firstDegreeHash hash d b = h) := by
  unfold hashGroups
  rw [← Array.foldl_toList, (foldl_addToGroup _ _ _ h).1, (foldl_addToGroup _ _ _ h).2,
    (bnodeQuads_spec d).1]
  constructor
  · simp only [Std.HashMap.getD_empty, Array.empty_append]
    congr 1
    exact List.filter_congr fun b hb => by rw [firstDegreeHashes_spec hash d hb]
  · simp only [Std.HashMap.not_mem_empty, false_or]
    constructor
    · rintro ⟨b, hb, e⟩; exact ⟨b, hb, by rw [← firstDegreeHashes_spec hash d hb, e]⟩
    · rintro ⟨b, hb, e⟩; exact ⟨b, hb, by rw [firstDegreeHashes_spec hash d hb, e]⟩


/-! ### The fragment -/

/-- Distinct blank nodes of `d` have distinct first-degree hashes: on such datasets RDFC-1.0
never runs Hash N-Degree Quads. -/
def FirstDegreeDistinct (hash : HashFn) (d : Dataset) : Prop :=
  ∀ b ∈ datasetBNodes d, ∀ c ∈ datasetBNodes d,
    firstDegreeHash hash d b = firstDegreeHash hash d c → b = c

-- @tg: implements:: [[openspec:rdf-canonicalization#Canonicity fragment decision]]
/-- Decide `FirstDegreeDistinct`: the first-degree hashes of the blank nodes have no duplicate. -/
def firstDegreeDistinct (hash : HashFn) (d : Dataset) : Bool :=
  decide ((datasetBNodes d).map (firstDegreeHash hash d)).Nodup

theorem nodup_map_iff {α β : Type} {f : α → β} {l : List α} (hl : l.Nodup) :
    (l.map f).Nodup ↔ ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.nodup_cons, List.mem_map, ih hl.2, List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩ a ha b hb e
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · rfl
      · exact absurd ⟨b, hb, e.symm⟩ h1
      · exact absurd ⟨a, ha, e⟩ h1
      · exact h2 a ha b hb e
    · intro h
      refine ⟨?_, fun a ha b hb e => h a (.inr ha) b (.inr hb) e⟩
      rintro ⟨a, ha, e⟩
      exact hl.1 (h a (.inr ha) x (.inl rfl) e ▸ ha)

theorem firstDegreeDistinct_iff (hash : HashFn) (d : Dataset) :
    firstDegreeDistinct hash d = true ↔ FirstDegreeDistinct hash d := by
  rw [firstDegreeDistinct, decide_eq_true_iff, nodup_map_iff (nodup_datasetBNodes d)]
  rfl

/-! ### Step 4 on the fragment -/

theorem filter_eq_singleton {α β : Type} [DecidableEq β] {k : α → β} {l : List α} (hl : l.Nodup)
    (hk : ∀ a ∈ l, ∀ b ∈ l, k a = k b → a = b) {b : α} (hb : b ∈ l) :
    l.filter (k · == k b) = [b] := by
  induction l with
  | nil => simp at hb
  | cons x l ih =>
    rw [List.nodup_cons] at hl
    rcases List.mem_cons.1 hb with rfl | hb'
    · rw [List.filter_cons_of_pos (by simp), List.filter_eq_nil_iff.2]
      intro a ha e
      have := hk a (.tail _ ha) b (.head _) (by simpa using e)
      exact hl.1 (this ▸ ha)
    · have hx : x ≠ b := fun e => hl.1 (e ▸ hb')
      rw [List.filter_cons_of_neg (by simpa using fun e => hx (hk x (.head _) b (.tail _ hb') e)),
        ih hl.2 (fun a ha c hc => hk a (.tail _ ha) c (.tail _ hc)) hb']

theorem filterMap_map_key {α β : Type} {F : α → Option β} {key : β → α} {hs : List α}
    (h : ∀ x ∈ hs, ∃ b, F x = some b ∧ key b = x) : (hs.filterMap F).map key = hs := by
  induction hs with
  | nil => rfl
  | cons x hs ih =>
    obtain ⟨b, hF, hk⟩ := h x (.head _)
    rw [List.filterMap_cons, hF]
    simp [hk, ih fun y hy => h y (.tail _ hy)]

/-- On the fragment, steps 2 to 4 issue every blank node, in code-point order of first-degree hash,
and leave no hash group for step 5. -/
theorem steps_distinct (hash : HashFn) (d : Dataset) (hd : FirstDegreeDistinct hash d) :
    let fd := firstDegreeHashes hash (bnodeQuads d).1 (bnodeQuads d).2
    let byHash := hashGroups fd (bnodeQuads d).2
    let hashes := sortStrings (byHash.toList.map (·.1))
    uniqueByHash byHash hashes = (datasetBNodes d).mergeSort
        (fun b c => decide (firstDegreeHash hash d b ≤ firstDegreeHash hash d c)) ∧
      sharedGroups byHash hashes = [] := by
  intro fd byHash hashes
  let N := datasetBNodes d
  let key := firstDegreeHash hash d
  have hN := nodup_datasetBNodes d
  have hget : ∀ b ∈ N, byHash.getD (key b) #[] = #[b] := fun b hb => by
    rw [(hashGroups_spec hash d (key b)).1, filter_eq_singleton hN hd hb]
  have hkeys : ∀ h ∈ hashes, ∃ b ∈ N, key b = h := fun h hh => by
    have : h ∈ byHash.toList.map (·.1) := (List.mergeSort_perm _ _).mem_iff.1 hh
    rw [Std.HashMap.map_fst_toList_eq_keys, Std.HashMap.mem_keys] at this
    exact (hashGroups_spec hash d h).2.1 this
  -- the hashes are the keys of the blank nodes, sorted
  have hperm : (byHash.toList.map (·.1)).Perm (N.map key) := by
    rw [Std.HashMap.map_fst_toList_eq_keys]
    refine (List.perm_ext_iff_of_nodup Std.HashMap.nodup_keys
      ((nodup_map_iff hN).2 hd)).2 fun h => ?_
    rw [Std.HashMap.mem_keys, (hashGroups_spec hash d h).2, List.mem_map]
  let M := N.mergeSort (fun b c => decide (key b ≤ key c))
  have hM : ∀ b ∈ M, b ∈ N := fun b hb => (List.mergeSort_perm _ _).mem_iff.1 hb
  have hhashes : hashes = M.map key := by
    refine eq_of_perm_of_pairwise ?_ (pairwise_sortStrings _) ?_
      (fun a _ b _ h1 h2 => Std.le_antisymm (of_decide_eq_true h1) (of_decide_eq_true h2))
    · exact ((List.mergeSort_perm _ _).trans hperm).trans ((List.mergeSort_perm _ _).map key).symm
    · exact List.pairwise_map.2 (pairwise_mergeSort_key key N)
  constructor
  · have hU : ∀ b ∈ uniqueByHash byHash hashes, b ∈ N := fun b hb => by
      obtain ⟨h, hh, e⟩ := List.mem_filterMap.1 hb
      obtain ⟨c, hc, rfl⟩ := hkeys h hh
      rw [hget c hc] at e
      cases e; exact hc
    refine eq_of_map_eq hU hM hd ?_
    rw [← hhashes]
    refine filterMap_map_key fun h hh => ?_
    obtain ⟨c, hc, rfl⟩ := hkeys h hh
    exact ⟨c, by simp [hget c hc], rfl⟩
  · refine List.filterMap_eq_nil_iff.2 fun h hh => ?_
    obtain ⟨c, hc, rfl⟩ := hkeys h hh
    simp [hget c hc]


theorem issueShared_nil (hash : HashFn) (limit : Nat) (quadsOf : Std.HashMap BlankNode (List Quad))
    (firstDegree : Std.HashMap BlankNode String) (canonical : Issuer) :
    issueShared hash limit quadsOf firstDegree [] canonical = .ok canonical := rfl

/-- On the fragment, RDFC-1.0 never runs Hash N-Degree Quads: it returns the blank nodes in
code-point order of their first-degree hashes, for every work limit. -/
theorem canonicalLabelsWith_distinct (hash : HashFn) (limit : Nat → Nat) (d : Dataset)
    (h : FirstDegreeDistinct hash d) :
    canonicalLabelsWith hash limit d =
      .ok { order := (datasetBNodes d).mergeSort
              (fun b c => decide (firstDegreeHash hash d b ≤ firstDegreeHash hash d c)) } := by
  obtain ⟨hU, hS⟩ := steps_distinct hash d h
  unfold canonicalLabelsWith
  simp only at hU hS ⊢
  rw [hS, issueShared_nil, hU]
  show (Except.ok ({ order := (Issuer.issueFresh _ _).order } : Labeling) : Except String Labeling) = _
  rw [Issuer.order_issueFresh]
  rfl


/-! ### Canonical labels -/

theorem c14n_injective {i j : Nat} (h : c14n i = c14n j) : i = j := by
  have h1 : "c14n" ++ toString i = "c14n" ++ toString j := congrArg BlankNode.label h
  have h2 := congrArg String.toList h1
  simp only [String.toList_append, List.append_cancel_left_eq] at h2
  rw [Nat.toString_eq_repr, Nat.toString_eq_repr, Nat.toList_repr, Nat.toList_repr] at h2
  rw [← @Nat.ofDigitChars_ten_toDigits i, ← @Nat.ofDigitChars_ten_toDigits j, h2]

theorem swapsFor_append (l : List BlankNode) (b : BlankNode) :
    swapsFor (l ++ [b]) = swapsFor l ++ [(applySwaps (swapsFor l) b, c14n l.length)] := by
  unfold swapsFor
  rw [List.length_append, List.length_singleton, List.range_succ,
    List.zip_append (by simp), List.foldl_append]
  rfl

private theorem swapsFor_apply_get_aux (n : Nat) : ∀ (order : List BlankNode),
    order.length = n → order.Nodup → ∀ (i : Nat) (hi : i < order.length),
    applySwaps (swapsFor order) order[i] = c14n i := by
  induction n with
  | zero => intro order hn _ i hi; omega
  | succ n ih =>
    intro order hn h i hi
    have hne : order ≠ [] := by intro e; subst e; simp at hn
    have hsplit := List.dropLast_concat_getLast hne
    generalize order.dropLast = l at hsplit
    generalize order.getLast hne = b at hsplit
    subst hsplit
    rw [List.nodup_append] at h
    have hb : b ∉ l := fun hb => h.2.2 b hb b (by simp) rfl
    rw [List.length_append, List.length_singleton] at hn
    rw [swapsFor_append, applySwaps_append]
    rw [List.length_append, List.length_singleton] at hi
    by_cases hil : i < l.length
    · rw [List.getElem_append_left hil, ih l (by omega) h.1 i hil]
      have h1 : c14n i ≠ applySwaps (swapsFor l) b := by
        rw [← ih l (by omega) h.1 i hil]
        intro e
        exact hb ((applySwaps_bijective _).1 _ _ e ▸ List.getElem_mem hil)
      have h2 : c14n i ≠ c14n l.length := fun e => Nat.ne_of_lt hil (c14n_injective e)
      simp [swapB, h1, h2]
    · have : i = l.length := by omega
      subst this
      simp [swapB]

/-- For an order without duplicates, the relabeling sends the `i`-th blank node to `c14n i`. -/
theorem swapsFor_apply_get (order : List BlankNode) (h : order.Nodup) (i : Nat)
    (hi : i < order.length) : applySwaps (swapsFor order) order[i] = c14n i :=
  swapsFor_apply_get_aux _ order rfl h i hi

/-- The canonical dataset is the input renamed by `Labeling.rename`. -/
theorem canonicalize_eq (σ : Labeling) (d : Dataset) :
    canonicalize σ d = d.renameBNodes σ.rename := by
  show d.renameBNodes σ.renameFast = _
  rw [Labeling.renameFast_eq]

/-! ### Isomorphic datasets -/

section Iso

variable {d e : Dataset} {f : BlankNode → BlankNode}

theorem mem_map_of_injective {l : List BlankNode} (hf : Bijective f) {b : BlankNode} :
    f b ∈ l.map f ↔ b ∈ l := by
  rw [List.mem_map]
  exact ⟨fun ⟨a, ha, e⟩ => hf.1 _ _ e ▸ ha, fun h => ⟨b, h, rfl⟩⟩

/-- The quads of `e` are a permutation of the images of those of `d`. -/
theorem toList_perm_iso (hf : Bijective f) (hi : ∀ q : Quad, q ∈ d ↔ q.renameBNodes f ∈ e) :
    e.toList.Perm (d.toList.map (Quad.renameBNodes f)) := by
  refine (List.perm_ext_iff_of_nodup (Dataset.nodup_toList e) ?_).2 fun q => ?_
  · exact (nodup_map_iff (Dataset.nodup_toList d)).2
      fun a _ b _ h => Quad.renameBNodes_injective hf.1 a b h
  · rw [Dataset.mem_toList, List.mem_map]
    constructor
    · intro hq
      obtain ⟨r, hr, rfl⟩ := Dataset.Iso.exists_of_mem hf hi hq
      exact ⟨r, Dataset.mem_toList.2 hr, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact (hi r).1 (Dataset.mem_toList.1 hr)

/-- An isomorphism keeps first-degree signatures: the quads that mention `f b` in `e` are the
images of those that mention `b` in `d`, written alike. -/
theorem firstDegreeSignature_iso (hf : Bijective f) (hi : ∀ q : Quad, q ∈ d ↔ q.renameBNodes f ∈ e)
    (b : BlankNode) : firstDegreeSignature e (f b) = firstDegreeSignature d b := by
  unfold firstDegreeSignature
  congr 1
  apply sortStrings_perm
  refine ((toList_perm_iso hf hi).filter _).map _ |>.trans ?_
  rw [List.filter_map, List.map_map]
  refine List.Perm.of_eq ?_
  congr 1
  · funext q
    simp only [Function.comp_apply, quadWith_renameBNodes]
    congr 1
    funext x
    simp only [Function.comp_apply]
    by_cases hx : x = b
    · simp [hx]
    · have : f x ≠ f b := fun e => hx (hf.1 _ _ e)
      simp [hx, this]
  · refine List.filter_congr fun q _ => ?_
    simp only [Function.comp_apply, quadBNodes_renameBNodes, mem_map_of_injective hf]

/-- An isomorphism keeps first-degree hashes, for every hash function. -/
theorem firstDegreeHash_iso (hash : HashFn) (hf : Bijective f)
    (hi : ∀ q : Quad, q ∈ d ↔ q.renameBNodes f ∈ e) (b : BlankNode) :
    firstDegreeHash hash e (f b) = firstDegreeHash hash d b := by
  unfold firstDegreeHash; rw [firstDegreeSignature_iso hf hi]

/-- The blank nodes of `e` are a permutation of the images of those of `d`. -/
theorem datasetBNodes_perm_iso (hf : Bijective f) (hi : ∀ q : Quad, q ∈ d ↔ q.renameBNodes f ∈ e) :
    (datasetBNodes e).Perm ((datasetBNodes d).map f) := by
  refine (List.perm_ext_iff_of_nodup (nodup_datasetBNodes e)
    ((nodup_map_iff (nodup_datasetBNodes d)).2 fun a _ b _ h => hf.1 a b h)).2 fun c => ?_
  rw [mem_datasetBNodes, List.mem_map]
  constructor
  · rintro ⟨q, hq, hc⟩
    obtain ⟨r, hr, rfl⟩ := Dataset.Iso.exists_of_mem hf hi hq
    rw [quadBNodes_renameBNodes, List.mem_map] at hc
    obtain ⟨b, hb, rfl⟩ := hc
    exact ⟨b, mem_datasetBNodes.2 ⟨r, hr, hb⟩, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨r, hr, hbr⟩ := mem_datasetBNodes.1 hb
    exact ⟨r.renameBNodes f, (hi r).1 hr, by
      rw [quadBNodes_renameBNodes]; exact List.mem_map_of_mem hbr⟩

theorem firstDegreeDistinct_of_iso (hash : HashFn) (hf : Bijective f)
    (hi : ∀ q : Quad, q ∈ d ↔ q.renameBNodes f ∈ e) (hd : FirstDegreeDistinct hash d) :
    FirstDegreeDistinct hash e := by
  intro b' hb' c' hc' h
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ((datasetBNodes_perm_iso hf hi).mem_iff.1 hb')
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ((datasetBNodes_perm_iso hf hi).mem_iff.1 hc')
  rw [firstDegreeHash_iso hash hf hi, firstDegreeHash_iso hash hf hi] at h
  rw [hd b hb c hc h]

end Iso

-- @tg: implements:: [[openspec:rdf-canonicalization#Canonicity fragment decision]]
/-- The fragment is closed under isomorphism, so it does not matter which dataset is tested. -/
theorem firstDegreeDistinct_iso (hash : HashFn) {d e : Dataset} (hi : Dataset.Iso d e) :
    FirstDegreeDistinct hash d ↔ FirstDegreeDistinct hash e := by
  constructor
  · obtain ⟨f, hf, h⟩ := hi; exact firstDegreeDistinct_of_iso hash hf h
  · obtain ⟨f, hf, h⟩ := hi.symm; exact firstDegreeDistinct_of_iso hash hf h

-- @tg: implements:: [[openspec:rdf-canonicalization#Canonicity for distinct first-degree hashes]]
/-- Isomorphic datasets whose blank nodes have distinct first-degree hashes get equal canonical
N-Quads, for every hash function. -/
theorem canonicalNQuadsWith_iso (hash : HashFn) {d e : Dataset} (hi : Dataset.Iso d e)
    (hd : FirstDegreeDistinct hash d) :
    canonicalNQuadsWith hash d = canonicalNQuadsWith hash e := by
  have he := (firstDegreeDistinct_iso hash hi).1 hd
  obtain ⟨f, hf, hmem⟩ := hi
  unfold canonicalNQuadsWith
  rw [canonicalLabelsWith_distinct _ _ _ hd, canonicalLabelsWith_distinct _ _ _ he]
  let O := (datasetBNodes d).mergeSort
    (fun b c => decide (firstDegreeHash hash d b ≤ firstDegreeHash hash d c))
  have horder : (datasetBNodes e).mergeSort
      (fun b c => decide (firstDegreeHash hash e b ≤ firstDegreeHash hash e c)) = O.map f := by
    rw [mergeSort_key_perm (firstDegreeHash hash e) (datasetBNodes_perm_iso hf hmem) he,
      List.map_mergeSort (s := fun b c => decide (firstDegreeHash hash e b ≤ firstDegreeHash hash e c))
        (fun a _ b _ => by
        rw [firstDegreeHash_iso hash hf hmem, firstDegreeHash_iso hash hf hmem])]
  rw [horder]
  have hO : O.Nodup := (List.mergeSort_perm _ _).nodup_iff.2 (nodup_datasetBNodes d)
  have hOf : (O.map f).Nodup := (nodup_map_iff hO).2 fun a _ b _ h => hf.1 a b h
  -- the relabeling of `e` after `f` agrees with the relabeling of `d` on the blank nodes of `d`
  have hagree : ∀ r ∈ d, (r.renameBNodes f).renameBNodes (applySwaps (swapsFor (O.map f))) =
      r.renameBNodes (applySwaps (swapsFor O)) := by
    intro r hr
    rw [Quad.renameBNodes_comp]
    refine Quad.renameBNodes_congr fun b hb => ?_
    have hbO : b ∈ O := (List.mergeSort_perm _ _).mem_iff.2 (mem_datasetBNodes.2 ⟨r, hr, hb⟩)
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hbO
    have := swapsFor_apply_get (O.map f) hOf i (by simpa using hi)
    simp only [List.getElem_map] at this
    simp only [Function.comp_apply, this, swapsFor_apply_get O hO i hi]
  show Except.ok _ = Except.ok _
  congr 1
  unfold nquadsSorted
  congr 1
  refine sortStrings_perm (List.Perm.map _ (Dataset.toList_perm_of_mem_iff fun q => ?_))
  rw [canonicalize_eq, canonicalize_eq, Dataset.mem_renameBNodes, Dataset.mem_renameBNodes]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r.renameBNodes f, (hmem r).1 hr, hagree r hr⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨r', hr', rfl⟩ := Dataset.Iso.exists_of_mem hf hmem hr
    exact ⟨r', hr', (hagree r' hr').symm⟩

-- @tg: implements:: [[openspec:rdf-canonicalization#Canonicity from distinct first-degree signatures]]
/-- Canonicity for distinct first-degree signatures, under the explicit hypothesis that `hash`
tells the signatures of the input apart. No hash is assumed injective anywhere else. -/
theorem canonicalNQuadsWith_iso_of_signatures (hash : HashFn) {d e : Dataset}
    (hi : Dataset.Iso d e)
    (hsig : ∀ b ∈ datasetBNodes d, ∀ c ∈ datasetBNodes d,
      firstDegreeSignature d b = firstDegreeSignature d c → b = c)
    (hinj : ∀ b ∈ datasetBNodes d, ∀ c ∈ datasetBNodes d,
      hash (firstDegreeSignature d b) = hash (firstDegreeSignature d c) →
        firstDegreeSignature d b = firstDegreeSignature d c) :
    canonicalNQuadsWith hash d = canonicalNQuadsWith hash e :=
  canonicalNQuadsWith_iso hash hi fun b hb c hc h => hsig b hb c hc (hinj b hb c hc h)

end LeanRDF.Canon
