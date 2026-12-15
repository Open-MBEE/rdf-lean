import LeanRDF

/-! Minimal certificates and faithful explanations (add-faithful-explanations): minimization of a
certificate with irrelevant nodes, its acceptance, the reachability of every kept node, the
explanation read off it, and the axioms of the theorems. -/

namespace LeanRDF.Tests.Minimize

open Vocab LeanRDF.Cert RDFS

private def ex (n : String) : Term := .iri ⟨"http://example.org/" ++ n⟩
private def T (s p o : Term) : Triple := ⟨s, p, o⟩
private def sc : Term := .iri rdfs.subClassOf
private def ty : Term := .iri rdf.type

private def gl : List Triple :=
  [T (ex "A") sc (ex "B"), T (ex "B") sc (ex "C"), T (ex "x") ty (ex "A"), T (ex "y") ty (ex "B")]
private def g : Graph := Graph.ofList gl
private def ql : List Triple := [T (.bnode ⟨"who"⟩) ty (ex "C")]
private def q : Graph := Graph.ofList ql

/-- `_:who rdf:type ex:C` with `_:who ↦ ex:x`, padded with nodes no goal uses: a fact about `ex:y`
(node 3), `ex:x rdf:type ex:B` (node 5) and `ex:y rdf:type ex:C` (node 7). -/
private def padded : Certificate :=
  { nodes := [ ⟨0, T (ex "A") sc (ex "B"), "fact", []⟩, ⟨1, T (ex "B") sc (ex "C"), "fact", []⟩,
               ⟨2, T (ex "x") ty (ex "A"), "fact", []⟩, ⟨3, T (ex "y") ty (ex "B"), "fact", []⟩,
               ⟨4, T (ex "A") sc (ex "C"), "rdfs11", [0, 1]⟩,
               ⟨5, T (ex "x") ty (ex "B"), "rdfs9", [0, 2]⟩,
               ⟨6, T (ex "x") ty (ex "C"), "rdfs9", [4, 2]⟩,
               ⟨7, T (ex "y") ty (ex "C"), "rdfs9", [1, 3]⟩ ]
    goals := [6]
    mapping := [(⟨"who"⟩, ex "x")] }

private def small : Certificate := padded.minimize q

-- @tg: verifies:: [[openspec:certificates#Minimal certificates#Irrelevant nodes are dropped]] {level: unit}
-- @tg: verifies:: [[openspec:certificates#Minimal certificates#The theorems of minimization]] {level: unit}
#guard checkQueryB rdfsRules g q padded
#guard small.nodes.length == 5
#guard checkQueryB rdfsRules g q small
#guard small.nodes.map (·.id) == [0, 1, 2, 3, 4]
#guard small.nodes.map (·.premises) == [[], [], [], [0, 1], [3, 2]]
#guard small.goals == [4]
#guard small.mapping == padded.mapping

-- @tg: verifies:: [[openspec:certificates#Minimal certificates#Every kept node is used]] {level: unit}
/-- Every node is a goal or a premise of a later node. -/
private def usedB (c : Certificate) : Bool :=
  c.nodes.all fun n => c.goals.contains n.id || c.nodes.any fun m => n.id < m.id && m.premises.contains n.id
#guard usedB small
#guard !usedB { padded with goals := [6] }
-- minimization is idempotent on this example
#guard (small.minimize q).nodes == small.nodes

-- @tg: verifies:: [[openspec:certificates#Minimal certificates#Minimization keeps acceptance]] {level: unit}
/-- The kernel accepts the padded certificate; its minimization proves the entailment through
`minimize_accepted` and the unchanged `checkQuery_sound`, with no evaluation of `minimize`. -/
theorem small_entails : g.RDFSEntails q :=
  checkQuery_sound (minimize_accepted (checkQueryK_ok (gl := gl) (ql := ql) (c := padded) (by decide +kernel)))

/-- info: 'LeanRDF.Tests.Minimize.small_entails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms small_entails

-- a query triple no node concludes: nothing is a root, and the certificate is not accepted
#guard (padded.minimize (Graph.ofList [T (ex "z") ty (ex "C")])).nodes.length == 0

/-! ## Explanations -/

private def e : Explanation := explanationOf [] q small

-- @tg: verifies:: [[openspec:certificates#Faithful explanations#Steps are the certificate's nodes]] {level: unit}
#guard e.steps.map (·.conclusion) == small.nodes.map (·.conclusion)
#guard e.steps.map (·.kind) == [.fact, .fact, .fact, .rule, .rule]
#guard e.goals.map (·.step) == [some 4]
#guard e.goals.map (·.triple) == [T (ex "x") ty (ex "C")]
#guard e.assumptions == []

-- @tg: verifies:: [[openspec:certificates#Faithful explanations#Domain rules are assumptions]] {level: unit}
/-- A domain rule `ab`: every `ex:A` is an `ex:D`. -/
private def ab : Rule :=
  { name := "ab", body := [⟨.var "x", .const ty, .const (ex "A")⟩], head := ⟨.var "x", .const ty, .const (ex "D")⟩ }
private def qd : Graph := Graph.ofList [T (ex "x") ty (ex "D")]
private def dcert : Certificate :=
  { nodes := [⟨0, T (ex "x") ty (ex "A"), "fact", []⟩, ⟨1, T (ex "x") ty (ex "D"), "ab", [0]⟩], goals := [1] }
#guard checkQueryB (rdfsRules ++ [ab]) g qd dcert
#guard (explanationOf ["ab"] qd (dcert.minimize qd)).steps.map (·.kind) == [.fact, .domainRule]
#guard (explanationOf ["ab"] qd (dcert.minimize qd)).assumptions == ["ab"]

/-! ## Axioms -/

-- @tg: verifies:: [[openspec:certificates#Minimal certificates#Minimization theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Cert.minimize_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minimize_accepted

/-- info: 'LeanRDF.Cert.minimize_accepted_clash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minimize_accepted_clash

/-- info: 'LeanRDF.Cert.minimize_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minimize_length_le

/-- info: 'LeanRDF.Cert.minimize_node' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minimize_node

/-- info: 'LeanRDF.Cert.minimize_used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms minimize_used

-- @tg: verifies:: [[openspec:certificates#Faithful explanations#Faithfulness theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Cert.explain_faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms explain_faithful

/-- info: 'LeanRDF.Cert.explain_faithful_clash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms explain_faithful_clash

end LeanRDF.Tests.Minimize
