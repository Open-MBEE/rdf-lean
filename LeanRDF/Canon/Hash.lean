module
public import Std.Data.HashMap
public import Lean.Data.PersistentHashMap
public import LeanRDF.Core.Dataset
public import LeanRDF.Parse.NTriples.Serializer
public import LeanRDF.Text.Hash
public import LeanRDF.Canon.Sha256

@[expose] public section

/-!
# RDFC-1.0 hashing

The hashing steps of RDFC-1.0 (W3C Recommendation, 21 May 2024):
- the identifier issuer (§4.5);
- Hash First Degree Quads (§4.6);
- Hash Related Blank Node (§4.7);
- Hash N-Degree Quads (§4.8), with a work limit (§4.4.3).

RDFC-1.0 predates RDF 1.2 triple terms. LeanRDF extends it as follows (*Triple terms in
canonicalization*):
- a blank node is mentioned by a quad when it occurs in it at any depth;
- the serialization for hashing replaces blank nodes at every depth;
- a blank node nested in a triple term is related through the position of the top-level term
  that contains it.

On datasets without triple terms the algorithm is RDFC-1.0 unchanged.
-/

namespace LeanRDF.Canon

/-- A hash function on strings, to lower-case hexadecimal: SHA-256 by default. -/
abbrev HashFn := String → String

/-- The blank nodes of a term, at any depth, in order of occurrence. -/
def termBNodes : Term → List BlankNode
  | .bnode b => [b]
  | .triple s p o => termBNodes s ++ termBNodes p ++ termBNodes o
  | _ => []

/-- The terms of a quad in the positions of RDFC-1.0: subject, predicate, object, graph. -/
def quadTerms (q : Quad) : List Term := [q.s, q.p, q.o] ++ q.g.toList

/-- The blank nodes of a quad, at any depth. -/
def quadBNodes (q : Quad) : List BlankNode := (quadTerms q).flatMap termBNodes

/-- A term in canonical N-Triples syntax with every blank node written as `_:` and its label
under `lab`, at any depth. -/
def termWith (lab : BlankNode → String) : Term → String
  | .bnode b => "_:" ++ lab b
  | .triple s p o => "<<( " ++ termWith lab s ++ " " ++ termWith lab p ++ " " ++ termWith lab o ++ " )>>"
  | t => t.toNTriples

/-- A quad as a canonical N-Quads line, ending in a line feed, blank nodes labeled by `lab`. -/
def quadWith (lab : BlankNode → String) (q : Quad) : String :=
  let g := match q.g with
    | some g => " " ++ termWith lab g
    | none => ""
  termWith lab q.s ++ " " ++ termWith lab q.p ++ " " ++ termWith lab q.o ++ g ++ " .\n"

/-- Sort strings in code-point order. -/
def sortStrings (l : List String) : List String :=
  l.mergeSort (fun a b => decide (a ≤ b))

/-! ## The identifier issuer (§4.5) -/

/-- An identifier issuer: a prefix and the blank nodes issued so far. The identifier of the
`i`-th issued blank node is the prefix followed by `i`. The issued nodes are kept newest first
and indexed in a persistent map, so the copies that Hash N-Degree Quads makes for every
permutation share their structure instead of copying it (§4.8.3 step 5.4.2). -/
structure Issuer where
  pfx : String
  /-- The issued blank nodes, the most recent first. -/
  issued : List BlankNode := []
  size : Nat := 0
  index : Lean.PersistentHashMap BlankNode Nat := {}
  deriving Inhabited

namespace Issuer

/-- The issued blank nodes in issue order. -/
def order (i : Issuer) : List BlankNode := i.issued.reverse

/-- The identifier issued for `b`, if any. -/
def find? (i : Issuer) (b : BlankNode) : Option String :=
  (i.index.find? b).map (i.pfx ++ toString ·)

/-- Issue an identifier for `b`: the existing one, or the next one. -/
def issue (i : Issuer) (b : BlankNode) : String × Issuer :=
  match i.index.find? b with
  | some n => (i.pfx ++ toString n, i)
  | none =>
    let n := i.size
    (i.pfx ++ toString n,
      { i with issued := b :: i.issued, size := n + 1, index := i.index.insert b n })

end Issuer

/-! ## Canonicalization state -/

/-- What the hashing steps read: the hash function, the blank node to quads map, the first-degree
hashes, the canonical issuer and the work limit. -/
structure Ctx where
  hash : HashFn
  quadsOf : Std.HashMap BlankNode (List Quad)
  firstDegree : Std.HashMap BlankNode String
  canonical : Issuer
  limit : Nat

/-- Hash First Degree Quads (§4.6): the reference blank node as `_:a`, every other blank node as
`_:z`, the lines sorted and joined, hashed. -/
def hashFirstDegree (hash : HashFn) (quads : List Quad) (n : BlankNode) : String :=
  hash (String.join (sortStrings (quads.map (quadWith fun b => if b = n then "a" else "z"))))

/-- The value of a predicate as RDFC-1.0 writes it between `<` and `>`: the IRI, or the term's
N-Triples form for a term that is not an IRI. -/
def predicateValue : Term → String
  | .iri i => i.val
  | t => t.toNTriples

/-- The string that Hash Related Blank Node (§4.7) hashes. -/
def relatedInput (c : Ctx) (related : BlankNode) (q : Quad) (issuer : Issuer) (pos : String) :
    String :=
  let input := pos ++ (if pos = "g" then "" else "<" ++ predicateValue q.p ++ ">")
  let ident := match c.canonical.find? related with
    | some s => "_:" ++ s
    | none => match issuer.find? related with
      | some s => "_:" ++ s
      | none => c.firstDegree.getD related ""
  input ++ ident

/-- Hash Related Blank Node (§4.7). -/
def hashRelated (c : Ctx) (related : BlankNode) (q : Quad) (issuer : Issuer) (pos : String) :
    String :=
  c.hash (relatedInput c related q issuer pos)

/-- The related blank nodes of a quad for `n` (§4.8.3 step 3): every other blank node of the
subject, object and graph name, at any depth, with the position of its top-level term. -/
def relatedOf (q : Quad) (n : BlankNode) : List (BlankNode × String) :=
  let at_ (t : Term) (pos : String) := (termBNodes t).filter (· ≠ n) |>.map (·, pos)
  at_ q.s "s" ++ at_ q.o "o" ++ (match q.g with | some g => at_ g "g" | none => [])

/-- All permutations of a list. This is the order in which Hash N-Degree Quads examines them; it
reads them one at a time with `nthPermutation`, because the list has `l.length !` elements. -/
def permutations {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (permutations xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ [x] ++ p.drop i

/-- The number of permutations of a list of `n` elements. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

/-- The `k`-th element of `permutations l`, for `k < factorial l.length`, without the others. -/
def nthPermutation {α : Type} : List α → Nat → List α
  | [], _ => []
  | x :: xs, k =>
    let p := nthPermutation xs (k / (xs.length + 1))
    let i := k % (xs.length + 1)
    p.take i ++ [x] ++ p.drop i

theorem length_nthPermutation {α : Type} (l : List α) (k : Nat) :
    (nthPermutation l k).length = l.length := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
    have := Nat.mod_lt k (Nat.succ_pos xs.length)
    simp only [nthPermutation, List.length_append, List.length_take, List.length_drop, ih,
      List.length_cons, List.length_nil]
    omega

/-- `nthPermutation l k` for `n = l.length`, without measuring each tail again. -/
def nthPermutationOfLength {α : Type} : List α → Nat → Nat → List α
  | [], _, _ => []
  | x :: xs, n, k =>
    let p := nthPermutationOfLength xs (n - 1) (k / n)
    let i := k % n
    p.take i ++ [x] ++ p.drop i

theorem nthPermutationOfLength_eq {α : Type} (l : List α) (k : Nat) :
    nthPermutationOfLength l l.length k = nthPermutation l k := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [nthPermutationOfLength, nthPermutation, List.length_cons, Nat.add_sub_cancel, ih]

/-- `min (factorial n) cap`, computed without the factorial: no product passes `n * cap`. -/
def factorialMin : Nat → Nat → Nat
  | 0, cap => min 1 cap
  | n + 1, cap => min ((n + 1) * factorialMin n cap) cap

theorem factorialMin_eq (n cap : Nat) : factorialMin n cap = min (factorial n) cap := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [factorialMin, ih, factorial]
    rcases Nat.le_total (factorial n) cap with h | h
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right h]
      have h₁ : cap ≤ (n + 1) * cap := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
      have h₂ : cap ≤ (n + 1) * factorial n := Nat.le_trans h₁ (Nat.mul_le_mul_left _ h)
      rw [Nat.min_eq_right h₁, Nat.min_eq_right h₂]

/-- A list read by index over `m * c` positions is its `m` blocks of `c` positions in turn. -/
private theorem map_range_mul {β : Type} (g : Nat → β) (m c : Nat) :
    (List.range (m * c)).map g =
      (List.range m).flatMap fun j => (List.range c).map fun i => g (j * c + i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, List.range_add, List.map_append, ih, List.range_succ, List.flatMap_append]
    simp [List.map_map, Function.comp_def]

/-- `permutations l` is its `nthPermutation`s in order, so reading them by index examines the
same permutations in the same order as the list. -/
theorem permutations_eq_map_nthPermutation {α : Type} (l : List α) :
    permutations l = (List.range (factorial l.length)).map (nthPermutation l) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [permutations, ih, List.length_cons, factorial, Nat.mul_comm, map_range_mul,
      List.flatMap_map]
    congr 1
    funext j
    rw [length_nthPermutation]
    refine List.map_congr_left fun i hi => ?_
    have hi : i < xs.length + 1 := List.mem_range.mp hi
    have hd : (j * (xs.length + 1) + i) / (xs.length + 1) = j := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos _), Nat.div_eq_of_lt hi, Nat.add_zero]
    have hm : (j * (xs.length + 1) + i) % (xs.length + 1) = i := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    simp only [nthPermutation, hd, hm]

/-- The state of N-degree hashing: the work counter (Hash N-Degree Quads calls and permutations
examined) and the hashes computed so far, by input, up to `memoLimit` of them. The hash function is pure, so reusing a hash is the same as recomputing it; on
symmetric blank-node structures most inputs repeat. -/
structure WorkState where
  ticks : Nat := 0
  memo : Std.HashMap String String := {}

/-- The work counter and the hash memo. -/
abbrev Work := StateT WorkState (Except String)

/-- Count one unit of work; fail once the limit is passed (RDFC-1.0 §4.4.3). -/
def tick (c : Ctx) : Work Unit := do
  if (← get).ticks ≥ c.limit then
    throw s!"RDFC-1.0 work limit of {c.limit} exceeded: the dataset needs too much N-degree hashing"
  modify fun s => { s with ticks := s.ticks + 1 }

/-- The most hashes the memo keeps. -/
def memoLimit : Nat := 65536

/-- `c.hash x`, from the memo when it was computed before. -/
def hashMemo (c : Ctx) (x : String) : Work String := do
  match (← get).memo.get? x with
  | some h => return h
  | none =>
    let h := c.hash x
    -- `modify` owns the state, so the insertion does not copy the table; the memo is bounded
    if (← get).memo.size < memoLimit then
      modify fun s => { s with memo := s.memo.insert x h }
    return h

/-- Hash N-Degree Quads (§4.8): the hash of the paths to the related blank nodes, with the
issuer that the chosen path leaves. -/
partial def hashNDegree (c : Ctx) (n : BlankNode) (issuer : Issuer) : Work (String × Issuer) := do
  tick c
  -- Step 2-3: related hashes to related blank nodes, in encounter order.
  let mut hn : Std.HashMap String (Array BlankNode) := {}
  for q in c.quadsOf.getD n [] do
    for (r, pos) in relatedOf q n do
      let h ← hashMemo c (relatedInput c r q issuer pos)
      let rs := hn.getD h #[]
      hn := hn.erase h
      hn := hn.insert h (rs.push r)
  let mut data := ""
  let mut issuer := issuer
  for h in sortStrings (hn.toList.map (·.1)) do
    data := data ++ h
    let mut chosenPath := ""
    let mut chosenIssuer : Option Issuer := none
    -- One permutation at a time: building `permutations group` would take `group.length !`
    -- lists before the work limit could stop it. Each turn counts one unit of work, so `tick`
    -- fails before turn `c.limit + 1`, and the number of turns need not be computed past it.
    let group := (hn.getD h #[]).toList
    let size := group.length
    for k in [0:factorialMin size (c.limit + 1)] do
      tick c
      let perm := nthPermutationOfLength group size k
      let mut copy := issuer
      let mut path := ""
      let mut recursion : Array BlankNode := #[]
      let mut skip := false
      for r in perm do
        match c.canonical.find? r with
        | some s => path := path ++ "_:" ++ s
        | none =>
          if (copy.find? r).isNone then recursion := recursion.push r
          let (s, copy') := copy.issue r
          copy := copy'
          path := path ++ "_:" ++ s
        if !chosenPath.isEmpty && path.length ≥ chosenPath.length && chosenPath < path then
          skip := true
          break
      if skip then continue
      for r in recursion do
        let (rh, rIssuer) ← hashNDegree c r copy
        let (s, copy') := copy.issue r
        copy := copy'
        path := path ++ "_:" ++ s ++ "<" ++ rh ++ ">"
        copy := rIssuer
        if !chosenPath.isEmpty && path.length ≥ chosenPath.length && chosenPath < path then
          skip := true
          break
      if skip then continue
      if chosenPath.isEmpty || path < chosenPath then
        chosenPath := path
        chosenIssuer := some copy
    data := data ++ chosenPath
    issuer := chosenIssuer.getD issuer
  return (← hashMemo c data, issuer)

end LeanRDF.Canon
