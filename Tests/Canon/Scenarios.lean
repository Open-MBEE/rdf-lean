import LeanRDF

/-! Scenarios of `rdf-canonicalization`, checked at build time. -/

namespace LeanRDF.Tests.Canon

open LeanRDF.Canon

private def nq (src : String) : Dataset := (NQuads.parse src).toOption.getD (Dataset.ofList [])
private def nt (src : String) : Graph := (NTriples.parse src).toOption.getD (Graph.ofList [])
private def out (d : Dataset) : String := (canonicalNQuads d).toOption.getD "error"

private def people := nq "
_:alice <http://xmlns.com/foaf/0.1/knows> _:bob .
_:bob <http://xmlns.com/foaf/0.1/knows> _:alice .
_:alice <http://xmlns.com/foaf/0.1/name> \"Alice\" .
"
private def peopleRenamed := nq "
_:n2 <http://xmlns.com/foaf/0.1/name> \"Alice\" .
_:n7 <http://xmlns.com/foaf/0.1/knows> _:n2 .
_:n2 <http://xmlns.com/foaf/0.1/knows> _:n7 .
"

-- @tg: verifies:: [[openspec:rdf-canonicalization#Canonical labeling#Two isomorphic graphs get the same labels]] {level: unit}
#guard out people == out peopleRenamed
#guard out people != "error"

-- @tg: verifies:: [[openspec:rdf-canonicalization#Canonical N-Quads#Output is sorted canonical N-Quads]] {level: unit}
/-- info: "_:c14n0 <http://xmlns.com/foaf/0.1/knows> _:c14n1 .\n_:c14n1 <http://xmlns.com/foaf/0.1/knows> _:c14n0 .\n_:c14n1 <http://xmlns.com/foaf/0.1/name> \"Alice\" .\n" -/
#guard_msgs in
#eval out people

/-- A 10-node clique of blank nodes, every node related to every other (W3C test074). -/
private def clique : Dataset := Id.run do
  let mut l : List Quad := []
  for i in List.range 10 do
    for j in List.range 10 do
      if i != j then
        l := ⟨.bnode ⟨s!"n{i}"⟩, .iri ⟨"http://example.org/p"⟩, .bnode ⟨s!"n{j}"⟩, none⟩ :: l
  return Dataset.ofList l

-- @tg: verifies:: [[openspec:rdf-canonicalization#Canonical labeling#Poison graphs are refused]] {level: unit}
/-- info: "RDFC-1.0 work limit of 11000 exceeded: the dataset needs too much N-degree hashing" -/
#guard_msgs in
#eval match canonicalNQuads clique with
  | .error e => e
  | .ok _ => "canonicalized"

/-- Two copies of a star, a blank hub with 13 blank leaves. The leaves are hashed first, and a hub
reached from one leaf has the 12 others as related blank nodes with one hash: 12! orders. -/
private def stars : Dataset := Dataset.ofList <| ["a", "b"].flatMap fun h =>
  (List.range 13).map fun i =>
    ⟨.bnode ⟨s!"hub{h}"⟩, .iri ⟨"http://example.org/p"⟩, .bnode ⟨s!"{h}{i}"⟩, none⟩

-- The limit stops the work before the 12! orders exist: listing them first takes more memory
-- than a build has.
-- @tg: verifies:: [[openspec:rdf-canonicalization#Canonical labeling#Poison graphs are refused]] {level: unit}
/-- info: "RDFC-1.0 work limit of 12800 exceeded: the dataset needs too much N-degree hashing" -/
#guard_msgs in
#eval match canonicalNQuads stars with
  | .error e => e
  | .ok _ => "canonicalized"

-- the orders are read by index, in the order of the list
#guard (List.range 24).map (nthPermutation [1, 2, 3, 4]) == permutations [1, 2, 3, 4]
#guard (List.range 24).map (nthPermutationOfLength [1, 2, 3, 4] 4) == permutations [1, 2, 3, 4]
-- the number of orders is not computed past the limit
#guard factorialMin 4 100 == 24 && factorialMin 100000 12801 == 12801

private def reif (b : String) := nq s!"
<http://example.org/r> <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( _:{b} <http://example.org/p> <http://example.org/o> )>> .
"

-- @tg: verifies:: [[openspec:rdf-canonicalization#Triple terms in canonicalization#A blank node only inside a triple term is labeled]] {level: unit}
/-- info: "<http://example.org/r> <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( _:c14n0 <http://example.org/p> <http://example.org/o> )>> .\n" -/
#guard_msgs in
#eval out (reif "x")
#guard out (reif "x") == out (reif "y")

private def petsA := nt "
_:d <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/Dog> .
<http://example.org/alice> <http://example.org/hasDog> _:d .
_:d <http://example.org/name> \"Rex\" .
"
private def petsB := nt "
_:pet <http://example.org/name> \"Rex\" .
<http://example.org/alice> <http://example.org/hasDog> _:pet .
_:pet <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/Dog> .
"
private def petsC := nt "
_:pet <http://example.org/name> \"Rex\" .
<http://example.org/alice> <http://example.org/hasDog> _:pet .
_:pet <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/Dog> .
<http://example.org/alice> <http://example.org/name> \"Alice\" .
"

-- @tg: verifies:: [[openspec:rdf-canonicalization#Graph digests#Digests ignore blank-node labels and order]] {level: unit}
#guard petsA.digest.toOption == petsB.digest.toOption
#guard petsA.digest.toOption != petsC.digest.toOption
#guard (petsA.digest.toOption.map (·.startsWith "sha256:")) == some true
#guard (petsA.digest.toOption.map (·.length)) == some (7 + 64)

/-- W3C rdf-canon test022: two blank nodes that are next and previous of each other. Swapping them
is an automorphism, so their first-degree hashes are equal and the dataset is outside the
proven fragment. -/
private def test022 := nq "
_:e0 <http://example.org/vocab#next> _:e1 .
_:e0 <http://example.org/vocab#prev> _:e1 .
_:e1 <http://example.org/vocab#next> _:e0 .
_:e1 <http://example.org/vocab#prev> _:e0 .
"
private def test022a := nq "
_:q <http://example.org/vocab#prev> _:p .
_:p <http://example.org/vocab#prev> _:q .
_:q <http://example.org/vocab#next> _:p .
_:p <http://example.org/vocab#next> _:q .
"
private def test022b := nq "
_:z9 <http://example.org/vocab#next> _:b1 .
_:b1 <http://example.org/vocab#next> _:z9 .
_:b1 <http://example.org/vocab#prev> _:z9 .
_:z9 <http://example.org/vocab#prev> _:b1 .
"
/-- The expected output of the suite, `test022-rdfc10.nq`. -/
private def test022Expected :=
  "_:c14n0 <http://example.org/vocab#next> _:c14n1 .\n" ++
  "_:c14n0 <http://example.org/vocab#prev> _:c14n1 .\n" ++
  "_:c14n1 <http://example.org/vocab#next> _:c14n0 .\n" ++
  "_:c14n1 <http://example.org/vocab#prev> _:c14n0 .\n"

-- @tg: verifies:: [[openspec:rdf-canonicalization#Canonical isomorphism#Canonicity beyond the fragment is tested]] {level: unit}
#guard !firstDegreeDistinct sha256 test022 && !firstDegreeDistinct sha256 test022a
#guard out test022 == test022Expected
#guard out test022a == test022Expected && out test022b == test022Expected

-- @tg: verifies:: [[openspec:rdf-canonicalization#Canonical isomorphism#Isomorphism theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Canon.canonicalLabels_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms canonicalLabels_injective

/-- info: 'LeanRDF.Canon.canonical_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonical_iso

end LeanRDF.Tests.Canon
