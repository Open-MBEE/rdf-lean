import LeanRDFOwl

/-! Scenarios of `owl-rl`: certificates using OWL 2 RL rules are checked under `owlRules`, and
the soundness theorems give OWL entailment. -/

namespace LeanRDF.Owl.Tests.Rules

open Vocab LeanRDF.Cert

private def ex (n : String) : Term := .iri ⟨"http://example.org/" ++ n⟩
private def T (s p o : Term) : Triple := ⟨s, p, o⟩

private def familyL : List Triple :=
  [T (ex "a") (ex "hasChild") (ex "b"), T (ex "hasChild") (.iri inverseOf) (ex "hasParent")]
private def family : Graph := Graph.ofList familyL

/-- `ex:b ex:hasParent ex:a` by prp-inv1. -/
private def invCert : Certificate :=
  { nodes := [ ⟨0, T (ex "hasChild") (.iri inverseOf) (ex "hasParent"), "fact", []⟩,
               ⟨1, T (ex "a") (ex "hasChild") (ex "b"), "fact", []⟩,
               ⟨2, T (ex "b") (ex "hasParent") (ex "a"), "prp-inv1", [0, 1]⟩ ]
    goals := [2] }

-- @tg: verifies:: [[openspec:owl-rl#OWL 2 RL rules#Inverse and symmetric properties derive]] {level: unit}
#guard (check owlRules family invCert).toOption == some (T (ex "b") (ex "hasParent") (ex "a"))
#guard (check RDFS.rdfsRules family invCert).toOption.isNone

-- @tg: verifies:: [[openspec:kernel-check#Kernel proofs in tests]] {level: unit}
/-- The inverse triple is OWL-entailed. -/
theorem family_entails : family.OWLEntails (Graph.singleton (T (ex "b") (ex "hasParent") (ex "a"))) :=
  Derives.owl_sound (checkK_sound (gl := familyL) (c := invCert) (by decide +kernel))

private def same : Graph :=
  Graph.ofList [T (ex "a") (ex "p") (ex "c"), T (ex "a") (.iri sameAs) (ex "b")]

/-- `ex:b ex:p ex:c` by eq-rep-s. -/
private def sameCert : Certificate :=
  { nodes := [ ⟨0, T (ex "a") (.iri sameAs) (ex "b"), "fact", []⟩,
               ⟨1, T (ex "a") (ex "p") (ex "c"), "fact", []⟩,
               ⟨2, T (ex "b") (ex "p") (ex "c"), "eq-rep-s", [0, 1]⟩ ]
    goals := [2] }

-- @tg: verifies:: [[openspec:owl-rl#OWL 2 RL rules#sameAs rewriting]] {level: unit}
#guard (check owlRules same sameCert).toOption == some (T (ex "b") (ex "p") (ex "c"))

/- A tampered step (the wrong direction of sameAs rewriting) is rejected. -/
#guard (check owlRules same { sameCert with nodes := sameCert.nodes.map fun n =>
  if n.id == 2 then { n with conclusion := T (ex "c") (ex "p") (ex "b") } else n }).toOption.isNone

private def bn (l : String) : Term := .bnode ⟨l⟩

/-- A property chain of two properties, its list written with blank nodes. -/
private def chain : Graph :=
  Graph.ofList [T (ex "attributedTo") (.iri propertyChainAxiom) (bn "l1"),
    T (bn "l1") (.iri rdf.first) (ex "qualifiedAttribution"), T (bn "l1") (.iri rdf.rest) (bn "l2"),
    T (bn "l2") (.iri rdf.first) (ex "agent"), T (bn "l2") (.iri rdf.rest) (.iri rdf.nil),
    T (ex "e") (ex "qualifiedAttribution") (bn "q"), T (bn "q") (ex "agent") (ex "ag")]

/-- `ex:e ex:attributedTo ex:ag` by prp-spo2 for a chain of two. -/
private def chainCert : Certificate :=
  { nodes := [ ⟨0, T (ex "attributedTo") (.iri propertyChainAxiom) (bn "l1"), "fact", []⟩,
               ⟨1, T (bn "l1") (.iri rdf.first) (ex "qualifiedAttribution"), "fact", []⟩,
               ⟨2, T (bn "l1") (.iri rdf.rest) (bn "l2"), "fact", []⟩,
               ⟨3, T (bn "l2") (.iri rdf.first) (ex "agent"), "fact", []⟩,
               ⟨4, T (bn "l2") (.iri rdf.rest) (.iri rdf.nil), "fact", []⟩,
               ⟨5, T (ex "e") (ex "qualifiedAttribution") (bn "q"), "fact", []⟩,
               ⟨6, T (bn "q") (ex "agent") (ex "ag"), "fact", []⟩,
               ⟨7, T (ex "e") (ex "attributedTo") (ex "ag"), "prp-spo2-2", [0, 1, 2, 3, 4, 5, 6]⟩ ]
    goals := [7] }

-- @tg: verifies:: [[openspec:owl-rl#Property chains#A chain of two properties derives]] {level: unit}
#guard (check owlRules chain chainCert).toOption == some (T (ex "e") (ex "attributedTo") (ex "ag"))

/- The chain in the other order is rejected. -/
#guard (check owlRules chain { chainCert with nodes := chainCert.nodes.map fun n =>
  if n.id == 7 then { n with conclusion := T (ex "ag") (ex "attributedTo") (ex "e") } else n }).toOption.isNone

/-- A property chain of three distinct properties. -/
private def chain3 : Graph :=
  Graph.ofList [T (ex "uncleInLaw") (.iri propertyChainAxiom) (bn "l1"),
    T (bn "l1") (.iri rdf.first) (ex "spouse"), T (bn "l1") (.iri rdf.rest) (bn "l2"),
    T (bn "l2") (.iri rdf.first) (ex "parent"), T (bn "l2") (.iri rdf.rest) (bn "l3"),
    T (bn "l3") (.iri rdf.first) (ex "brother"), T (bn "l3") (.iri rdf.rest) (.iri rdf.nil),
    T (ex "a") (ex "spouse") (ex "b"), T (ex "b") (ex "parent") (ex "c"),
    T (ex "c") (ex "brother") (ex "d"),
    -- the same properties in another order, from `a` to `g`
    T (ex "a") (ex "parent") (ex "e"), T (ex "e") (ex "spouse") (ex "f"),
    T (ex "f") (ex "brother") (ex "g")]

/-- A certificate over `chain3`: the seven list facts, three steps, then `concl` by `rule` from the
premises `prem`. -/
private def chain3With (steps : List Triple) (concl : Triple) (rule : String)
    (prem : List Nat) : Certificate :=
  let facts := [T (ex "uncleInLaw") (.iri propertyChainAxiom) (bn "l1"),
    T (bn "l1") (.iri rdf.first) (ex "spouse"), T (bn "l1") (.iri rdf.rest) (bn "l2"),
    T (bn "l2") (.iri rdf.first) (ex "parent"), T (bn "l2") (.iri rdf.rest) (bn "l3"),
    T (bn "l3") (.iri rdf.first) (ex "brother"), T (bn "l3") (.iri rdf.rest) (.iri rdf.nil)] ++ steps
  { nodes := (facts.zipIdx.map fun (t, i) => ⟨i, t, "fact", []⟩) ++ [⟨10, concl, rule, prem⟩]
    goals := [10] }

private def steps3 : List Triple :=
  [T (ex "a") (ex "spouse") (ex "b"), T (ex "b") (ex "parent") (ex "c"),
   T (ex "c") (ex "brother") (ex "d")]

-- @tg: verifies:: [[openspec:owl-rl#Property chains#A chain of three properties derives]] {level: unit}
#guard (check owlRules chain3 (chain3With steps3 (T (ex "a") (ex "uncleInLaw") (ex "d")) "prp-spo2-3"
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])).toOption == some (T (ex "a") (ex "uncleInLaw") (ex "d"))

/- The steps must follow the order of the list: `parent`, `spouse`, `brother` does not derive, and
neither do the right steps given to the rule in another order. -/
#guard (check owlRules chain3 (chain3With [T (ex "a") (ex "parent") (ex "e"),
  T (ex "e") (ex "spouse") (ex "f"), T (ex "f") (ex "brother") (ex "g")]
  (T (ex "a") (ex "uncleInLaw") (ex "g")) "prp-spo2-3" [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])).toOption.isNone
#guard (check owlRules chain3 (chain3With steps3 (T (ex "a") (ex "uncleInLaw") (ex "d")) "prp-spo2-3"
  [0, 1, 2, 3, 4, 5, 6, 8, 7, 9])).toOption.isNone
#guard (check owlRules chain3 (chain3With steps3 (T (ex "a") (ex "uncleInLaw") (ex "d")) "prp-spo2-3"
  [0, 3, 2, 1, 4, 5, 6, 7, 8, 9])).toOption.isNone

/- The rule for two does not match a list of three: neither with all the premises, nor with the
first two properties and the list cut after them, nor to conclude after two steps. -/
#guard (check owlRules chain3 (chain3With steps3 (T (ex "a") (ex "uncleInLaw") (ex "d")) "prp-spo2-2"
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])).toOption.isNone
#guard (check owlRules chain3 (chain3With steps3 (T (ex "a") (ex "uncleInLaw") (ex "c")) "prp-spo2-2"
  [0, 1, 2, 3, 4, 7, 8])).toOption.isNone
#guard (check owlRules chain3 (chain3With steps3 (T (ex "a") (ex "uncleInLaw") (ex "c")) "prp-spo2-2"
  [0, 1, 2, 3, 6, 7, 8])).toOption.isNone

/- 51 derivation rules, 11 axiom rules, on top of the 67 RDFS rules. -/
#guard owlRules.length == 142

-- @tg: verifies:: [[openspec:certificates#CertifyingDatalog export#No rule is left out]] {level: unit}
/- Every OWL 2 RL and EL rule is exported to Datalog: the program of an export has one rule per
rule of the list. -/
#guard [owlRules, owlELRules].all fun rules => rules.all (·.datalogExportable) &&
  match (toDatalog rules (Graph.ofList []) { nodes := [], goals := [] }).getObjValD "program" with
  | .arr p => p.size == rules.length
  | _ => false

-- @tg: verifies:: [[openspec:rdfs-entailment#Datatype typing in every position#The base rule lists and their digests are unchanged]] {level: unit}
/- The rules digest of `owlRules` is the one bound in the recorded `owl` envelopes
(`examples/inconsistency/cats-clash.json`, `examples/write-gate/tom-clash.json`,
`check/CheckTests/data/cats-clash*.json`): the value guards of `add-datatype-rules` change no
rule of `rdfsRules`, nor the rendering of a base guard. -/
#guard rulesDigest owlRules == "sha256:17ee17baece622f8d5edde46606d4d8fa9916adcad803901df155ad31c41d07e"

end LeanRDF.Owl.Tests.Rules
