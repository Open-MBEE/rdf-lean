import LeanRDF

/-! Canonicity of RDFC-1.0 where first-degree hashes are distinct: scenarios of
`rdf-canonicalization`, checked at build time. `native_decide` appears only here, on
`firstDegreeDistinct`, never in `LeanRDF/`. -/

namespace LeanRDF.Tests.Canonicity

open LeanRDF.Canon

private def nq (src : String) : Dataset := (NQuads.parse src).toOption.getD (Dataset.ofList [])

/-- Three blank nodes, each with its own first-degree hash. -/
def three : Dataset := nq "
_:a <http://example.org/knows> _:b .
_:b <http://example.org/knows> _:c .
_:a <http://example.org/name> \"Ann\" .
_:c <http://example.org/name> \"Cy\" <http://example.org/g> .
"

/-- A relabeling: `_:a`, `_:b`, `_:c` become `_:n9`, `_:n1`, `_:n5`. -/
def relabel : BlankNode → BlankNode :=
  applySwaps [(⟨"a"⟩, ⟨"n9"⟩), (⟨"b"⟩, ⟨"n1"⟩), (⟨"c"⟩, ⟨"n5"⟩)]

/-- A dataset relabeled by a bijection and listed in reverse order. -/
def copyOf (f : BlankNode → BlankNode) (d : Dataset) : Dataset :=
  Dataset.ofList (d.toList.map (Quad.renameBNodes f)).reverse

theorem iso_copyOf {f : BlankNode → BlankNode} (hf : Bijective f) (d : Dataset) :
    Dataset.Iso d (copyOf f d) := by
  refine ⟨f, hf, fun q => ?_⟩
  simp only [copyOf, Dataset.mem_ofList, List.mem_reverse, List.mem_map, Dataset.mem_toList]
  exact ⟨fun h => ⟨q, h, rfl⟩, fun ⟨r, hr, e⟩ => Quad.renameBNodes_injective hf.1 r q e ▸ hr⟩

def threeCopy : Dataset := copyOf relabel three

-- the copy has other labels and another order
#guard (threeCopy.toList.map (quadWith (·.label))) != (three.toList.map (quadWith (·.label)))
#guard (threeCopy.toList.flatMap quadBNodes).all fun b => b.label.startsWith "n"

theorem three_distinct : FirstDegreeDistinct sha256 three :=
  -- native: hash-index
  (firstDegreeDistinct_iff sha256 three).1 (by native_decide)

-- @tg: verifies:: [[openspec:rdf-canonicalization#Canonicity for distinct first-degree hashes#No N-degree hashing in the fragment]] {level: unit}
/-- With a work limit of zero, so that any N-degree hashing would fail, RDFC-1.0 returns the
blank nodes in code-point order of their first-degree hashes. -/
theorem three_labels (limit : Nat → Nat) :
    canonicalLabelsWith sha256 limit three =
      .ok { order := (datasetBNodes three).mergeSort
              (fun b c => decide (firstDegreeHash sha256 three b ≤ firstDegreeHash sha256 three c)) } :=
  canonicalLabelsWith_distinct sha256 limit three three_distinct

#guard match canonicalLabelsWith sha256 (fun _ => 0) three with
  | .ok σ => σ.order.map (firstDegreeHash sha256 three) ==
      sortStrings ((datasetBNodes three).map (firstDegreeHash sha256 three))
  | .error _ => false

-- @tg: verifies:: [[openspec:rdf-canonicalization#Canonicity for distinct first-degree hashes#Isomorphic copies get equal digests by proof]] {level: unit}
/-- The digests of the dataset and of its relabeled, reordered copy are equal, by proof. -/
theorem three_digest : three.digest = threeCopy.digest :=
  Dataset.digest_iso (iso_copyOf (applySwaps_bijective _) three) three_distinct

#guard three.digest.toOption.isSome && three.digest.toOption == threeCopy.digest.toOption

/-- Two reifiers whose blank nodes occur only inside triple terms. -/
def reif : Dataset := nq "
<http://example.org/r> <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( _:x <http://example.org/p> <http://example.org/o> )>> .
<http://example.org/s> <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( _:y <http://example.org/q> <http://example.org/o> )>> .
"

def reifCopy : Dataset := copyOf (applySwaps [(⟨"x"⟩, ⟨"t1"⟩), (⟨"y"⟩, ⟨"t0"⟩)]) reif

-- @tg: verifies:: [[openspec:rdf-canonicalization#Canonicity for distinct first-degree hashes#Triple-term blank nodes are covered]] {level: unit}
theorem reif_canonical : canonicalNQuadsWith sha256 reif = canonicalNQuadsWith sha256 reifCopy :=
  canonicalNQuadsWith_iso sha256 (iso_copyOf (applySwaps_bijective _) reif)
    -- native: hash-index
    ((firstDegreeDistinct_iff sha256 reif).1 (by native_decide))

#guard (datasetBNodes reif).length == 2
#guard firstDegreeDistinct sha256 reif && firstDegreeDistinct sha256 reifCopy

-- @tg: verifies:: [[openspec:rdf-canonicalization#Canonicity for distinct first-degree hashes#Canonicity theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Canon.canonicalLabelsWith_distinct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonicalLabelsWith_distinct

/-- info: 'LeanRDF.Canon.firstDegreeSignature_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms firstDegreeSignature_iso

/-- info: 'LeanRDF.Canon.firstDegreeDistinct_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms firstDegreeDistinct_iso

/-- info: 'LeanRDF.Canon.canonicalNQuadsWith_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonicalNQuadsWith_iso

/-- info: 'LeanRDF.Dataset.digest_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dataset.digest_iso

/-- info: 'LeanRDF.Graph.digest_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Graph.digest_iso

-- @tg: verifies:: [[openspec:rdf-canonicalization#Canonicity from distinct first-degree signatures#Injectivity is a hypothesis]] {level: unit}
/--
info: LeanRDF.Canon.canonicalNQuadsWith_iso_of_signatures (hash : HashFn) {d e : Dataset} (hi : d.Iso e)
  (hsig :
    ∀ (b : BlankNode),
      b ∈ datasetBNodes d →
        ∀ (c : BlankNode), c ∈ datasetBNodes d → firstDegreeSignature d b = firstDegreeSignature d c → b = c)
  (hinj :
    ∀ (b : BlankNode),
      b ∈ datasetBNodes d →
        ∀ (c : BlankNode),
          c ∈ datasetBNodes d →
            hash (firstDegreeSignature d b) = hash (firstDegreeSignature d c) →
              firstDegreeSignature d b = firstDegreeSignature d c) :
  canonicalNQuadsWith hash d = canonicalNQuadsWith hash e
-/
#guard_msgs in
#check canonicalNQuadsWith_iso_of_signatures

/-- info: 'LeanRDF.Canon.canonicalNQuadsWith_iso_of_signatures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonicalNQuadsWith_iso_of_signatures

/-- Two blank nodes that look alike at first degree. -/
def things : Dataset := nq "
_:x <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/Thing> .
_:y <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/Thing> .
"

-- @tg: verifies:: [[openspec:rdf-canonicalization#Canonicity from distinct first-degree signatures#Equal signatures leave the fragment]] {level: unit}
#guard firstDegreeSignature things ⟨"x"⟩ == firstDegreeSignature things ⟨"y"⟩

/-- Neither theorem applies: the hashes are not distinct, nor are the signatures. -/
theorem things_outside : ¬ FirstDegreeDistinct sha256 things := by
  -- native: hash-index
  rw [← firstDegreeDistinct_iff]; native_decide

theorem things_signatures : ¬ ∀ b ∈ datasetBNodes things, ∀ c ∈ datasetBNodes things,
    firstDegreeSignature things b = firstDegreeSignature things c → b = c := by
  intro h
  -- native: hash-index
  have hx : (⟨"x"⟩ : BlankNode) ∈ datasetBNodes things := by native_decide
  -- native: hash-index
  have hy : (⟨"y"⟩ : BlankNode) ∈ datasetBNodes things := by native_decide
  -- native: hash-index
  have := h _ hx _ hy (by native_decide)
  simp at this

-- @tg: verifies:: [[openspec:rdf-canonicalization#Canonicity fragment decision#The decision is exact]] {level: unit}
#guard firstDegreeDistinct sha256 three && !firstDegreeDistinct sha256 things

-- Digests recorded with the loops of steps 2 to 4 before they became pure functions.
-- @tg: verifies:: [[openspec:rdf-canonicalization#Canonicity fragment decision#Digests are unchanged by the refactor]] {level: unit}
#guard three.digest.toOption ==
  some "sha256:04c126f5ab6b466174dbcb7732758210518b85bfda40788f082e407f30a2dc2b"
#guard (nq "_:x <http://example.org/p> _:y .\n_:y <http://example.org/q> <http://example.org/o> .\n").digest.toOption ==
  some "sha256:6548d99c92ec10003320392052cffe1a0819467e3157804caacf9bfbb24e28d8"

end LeanRDF.Tests.Canonicity
