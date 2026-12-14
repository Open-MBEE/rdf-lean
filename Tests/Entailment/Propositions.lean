import LeanRDF

/-! Scenarios of the RDF 1.2 additions to `rdfs-entailment` and `certificates`: triple-term
patterns, the proposition rules (generalized rdfs14 and rdfs14a), and the simple and RDF regimes
with their checker theorems. -/

namespace LeanRDF.Tests.Propositions

open Vocab RDFS LeanRDF.Cert

private def ex (n : String) : Term := .iri ⟨"http://example.org/" ++ n⟩
private def T (s p o : Term) : Triple := ⟨s, p, o⟩
private def ty : Term := .iri rdf.type
private def prop : Term := .iri rdfs.Proposition
private def reifies : Term := .iri rdf.reifies
private def tt (s p o : Term) : Term := .triple s p o

/-! ## Triple-term patterns -/

private def pat : TPat := ⟨.var "x", .var "a", .triple (.var "s") (.var "p") (.var "o")⟩

-- @tg: verifies:: [[openspec:rdfs-entailment#Rule format#Triple-term patterns match inside triple terms]] {level: unit}
#guard
  let t := T (ex "r") reifies (tt (ex "a") (ex "p") (ex "b"))
  match matchTPat [] pat t with
  | some σ => σ.find? "s" == some (ex "a") && σ.find? "p" == some (ex "p") &&
      σ.find? "o" == some (ex "b") && pat.apply σ.toSubst == t
  | none => false

-- @tg: verifies:: [[openspec:rdfs-entailment#Rule format#Triple-term patterns do not match other terms]] {level: unit}
#guard (matchTPat [] pat (T (ex "r") (ex "q") (ex "b"))).isNone

/-! ## Proposition rules -/

private def gl1 : List Triple := [T (ex "r") reifies (tt (ex "a") (ex "p") (ex "b"))]
private def g1 : Graph := Graph.ofList gl1

private def cert1 : Certificate :=
  { nodes := [⟨0, T (ex "r") reifies (tt (ex "a") (ex "p") (ex "b")), "fact", []⟩,
              ⟨1, T (tt (ex "a") (ex "p") (ex "b")) ty prop, "Grdfs14-o", [0]⟩]
    goals := [1] }

-- @tg: verifies:: [[openspec:rdfs-entailment#Proposition rules#A reified triple term is a proposition]] {level: unit}
-- @tg: verifies:: [[openspec:kernel-check#Kernel proofs in tests]] {level: unit}
theorem reified_is_proposition : Derives rdfsRules g1 (T (tt (ex "a") (ex "p") (ex "b")) ty prop) :=
  checkK_sound (gl := gl1) (c := cert1) (by decide +kernel)

private def gl2 : List Triple := [T (ex "r") reifies (tt (ex "a") (ex "p") (tt (ex "c") (ex "q") (ex "d")))]
private def g2 : Graph := Graph.ofList gl2

private def cert2 : Certificate :=
  { nodes := [⟨0, T (ex "r") reifies (tt (ex "a") (ex "p") (tt (ex "c") (ex "q") (ex "d"))), "fact", []⟩,
              ⟨1, T (tt (ex "a") (ex "p") (tt (ex "c") (ex "q") (ex "d"))) ty prop, "Grdfs14-o", [0]⟩,
              ⟨2, T (tt (ex "c") (ex "q") (ex "d")) ty prop, "Grdfs14-in-o", [1]⟩]
    goals := [2] }

-- @tg: verifies:: [[openspec:rdfs-entailment#Proposition rules#Nested triple terms are propositions]] {level: unit}
theorem nested_is_proposition : Derives rdfsRules g2 (T (tt (ex "c") (ex "q") (ex "d")) ty prop) :=
  checkK_sound (gl := gl2) (c := cert2) (by decide +kernel)

/-- The rdfs14 query `_:n rdf:type rdfs:Proposition . ex:r rdf:reifies _:n .` -/
private def ql1 : List Triple := [T (.bnode ⟨"n"⟩) ty prop, T (ex "r") reifies (.bnode ⟨"n"⟩)]
private def q1 : Graph := Graph.ofList ql1

private def qcert1 : Certificate := { cert1 with goals := [1, 0], mapping := [(⟨"n"⟩, tt (ex "a") (ex "p") (ex "b"))] }

-- @tg: verifies:: [[openspec:rdfs-entailment#Proposition rules#rdfs14 as a graph query]] {level: unit}
theorem rdfs14_query : g1.RDFSEntails q1 :=
  checkQueryK_sound (gl := gl1) (ql := ql1) (c := qcert1) (by decide +kernel)

-- @tg: verifies:: [[openspec:certificates#Checker soundness#A proposition certificate gives RDFS entailment]] {level: unit}
example : g1.RDFSEntails q1 :=
  checkQuery_sound (c := qcert1) (checkQueryK_ok (gl := gl1) (ql := ql1) (by decide +kernel))

private def witness : Term := tt (.iri rdf.type) (.iri rdf.type) (.iri rdf.Property)

private def cert14a : Certificate :=
  { nodes := [⟨0, T witness ty prop, "rdfs14a", []⟩], goals := [0], mapping := [(⟨"n"⟩, witness)] }

-- @tg: verifies:: [[openspec:rdfs-entailment#Proposition rules#rdfs14a holds for the empty graph]] {level: unit}
theorem rdfs14a_empty : (∅ : Graph).RDFSEntails (Graph.ofList [T (.bnode ⟨"n"⟩) ty prop]) :=
  fun I hI ⟨A, hA, _⟩ => checkQueryK_sound (gl := []) (c := cert14a) (by decide +kernel) I hI
    ⟨A, hA, fun _ ht => absurd (Graph.mem_ofList.1 ht) List.not_mem_nil⟩

-- @tg: verifies:: [[openspec:kernel-check#Kernel proofs in tests#Proposition certificates are kernel-checked]] {level: unit}
/-- info: 'LeanRDF.Tests.Propositions.reified_is_proposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reified_is_proposition

/-- info: 'LeanRDF.Tests.Propositions.nested_is_proposition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nested_is_proposition

/-- info: 'LeanRDF.Tests.Propositions.rdfs14_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rdfs14_query

/-- info: 'LeanRDF.Tests.Propositions.rdfs14a_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rdfs14a_empty

/-! ## Regimes -/

private def gl3 : List Triple := [T (ex "a") (ex "p") (ex "b")]
private def g3 : Graph := Graph.ofList gl3

/-- Well-formedness of a literal query, from a Boolean check over its list. -/
private theorem wf_of_all {ql : List Triple} (h : (ql.all fun t => decide t.WellFormed) = true) :
    ∀ t ∈ Graph.ofList ql, t.WellFormed := fun t ht =>
  of_decide_eq_true (List.all_eq_true.1 h t (Graph.mem_ofList.1 ht))

private def ql3 : List Triple := [T (.bnode ⟨"x"⟩) (ex "p") (ex "b")]
private def q3 : Graph := Graph.ofList ql3

-- @tg: verifies:: [[openspec:rdfs-entailment#Regime rule sets#Simple entailment of an instance]] {level: unit}
theorem simple_instance : g3.SimpleEntails q3 :=
  Derives.sound_graph_simple (fun _ => ex "a") (wf_of_all (ql := ql3) (by decide +kernel)) fun t ht => by
    rw [q3, Graph.mem_ofList, ql3, List.mem_singleton] at ht
    subst ht
    rw [g3, Graph.mem_ofList]; decide

private def certD2 : Certificate :=
  { nodes := [⟨0, T (ex "a") (ex "p") (ex "b"), "fact", []⟩, ⟨1, T (ex "p") ty (.iri rdf.Property), "rdfD2", [0]⟩]
    goals := [1] }

-- @tg: verifies:: [[openspec:rdfs-entailment#Regime rule sets#RDF entailment by rdfD2]] {level: unit}
theorem rdf_rdfD2 : g3.RDFEntails (Graph.ofList [T (ex "p") ty (.iri rdf.Property)]) :=
  checkQueryK_sound_rdf (gl := gl3) (ql := [T (ex "p") ty (.iri rdf.Property)]) (c := certD2) (by decide +kernel)

-- @tg: verifies:: [[openspec:rdfs-entailment#Regime rule sets#RDF rules do not use RDFS conditions]] {level: unit}
#guard
  let iris (p : Pat) : List IRI := match p with | .const (.iri i) => [i] | _ => []
  rdfRules.all fun r => (r.head :: r.body).all fun b =>
    ([b.s, b.p, b.o].flatMap iris).all fun i => !i.val.startsWith rdfsNS

private def certSimple : Certificate :=
  { nodes := [⟨0, T (ex "a") (ex "p") (ex "b"), "fact", []⟩], goals := [0], mapping := [(⟨"x"⟩, ex "a")] }

-- @tg: verifies:: [[openspec:certificates#Checker soundness#Regime certificates give their entailment]] {level: unit}
example : g3.SimpleEntails q3 ∧ g3.RDFEntails (Graph.ofList [T (ex "p") ty (.iri rdf.Property)]) :=
  ⟨checkQuery_sound_simple (wf_of_all (ql := ql3) (by decide +kernel)) (c := certSimple)
    (checkQueryK_ok (gl := gl3) (ql := ql3) (by decide +kernel)),
   rdf_rdfD2⟩

end LeanRDF.Tests.Propositions
