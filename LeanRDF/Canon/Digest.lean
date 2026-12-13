module
public import LeanRDF.Canon.Rdfc

@[expose] public section

/-!
# Graph and dataset digests

The content identity of a dataset: `sha256:` and the lower-case hexadecimal SHA-256 of its
RDFC-1.0 canonical N-Quads, as in RDFC-1.0 §4 and W3C Verifiable Credentials Data Integrity. A
graph is a dataset with only a default graph. Two parties that hold isomorphic data compute the
same digest, whatever the triple order and blank-node labels of their files.
-/

namespace LeanRDF

-- @tg: implements:: [[openspec:rdf-canonicalization#Graph digests]]
/-- The digest of a dataset; an error only when RDFC-1.0 exceeds its work limit. -/
def Dataset.digest (d : Dataset) : Except String String := do
  return "sha256:" ++ Canon.sha256 (← Canon.canonicalNQuads d)

/-- The digest of a graph, as the default graph of a dataset. -/
def Graph.digest (g : Graph) : Except String String := (Dataset.ofGraph g).digest

-- @tg: implements:: [[openspec:rdf-canonicalization#Canonicity for distinct first-degree hashes]]
/-- Isomorphic datasets whose blank nodes have distinct first-degree SHA-256 hashes have equal
digests. -/
theorem Dataset.digest_iso {d e : Dataset} (hi : Dataset.Iso d e)
    (hd : Canon.FirstDegreeDistinct Canon.sha256 d) : d.digest = e.digest := by
  unfold Dataset.digest Canon.canonicalNQuads
  rw [Canon.canonicalNQuadsWith_iso Canon.sha256 hi hd]

/-- Isomorphic graphs give isomorphic datasets. -/
theorem Dataset.iso_ofGraph {g h : Graph} (hi : Graph.Iso g h) :
    Dataset.Iso (Dataset.ofGraph g) (Dataset.ofGraph h) := by
  obtain ⟨f, hf, hm⟩ := hi
  refine ⟨f, hf, fun q => ?_⟩
  obtain ⟨s, p, o, gr⟩ := q
  rw [Dataset.mem_ofGraph, Dataset.mem_ofGraph]
  cases gr with
  | none => exact and_congr Iff.rfl (hm _)
  | some n => simp [Quad.renameBNodes]

/-- Isomorphic graphs whose blank nodes have distinct first-degree SHA-256 hashes have equal
digests. -/
theorem Graph.digest_iso {g h : Graph} (hi : Graph.Iso g h)
    (hd : Canon.FirstDegreeDistinct Canon.sha256 (Dataset.ofGraph g)) : g.digest = h.digest :=
  Dataset.digest_iso (Dataset.iso_ofGraph hi) hd

end LeanRDF
