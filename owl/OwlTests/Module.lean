module
public import LeanRDFOwl
meta import LeanRDFOwl.Templates

/-! A module can import the OWL package: the vocabulary unfolds and the soundness theorem
applies, and a rule and the rule sets unfold. The build fails if a file of the package stops being a module. -/

namespace OwlTests.Module

open LeanRDF LeanRDF.Owl

example : inverseOf = ⟨"http://www.w3.org/2002/07/owl#inverseOf"⟩ := rfl

example {g : Graph} {t : Triple} (h : Derives owlRules g t) : g.OWLEntails (Graph.singleton t) :=
  h.owl_sound

-- @tg: verifies:: [[openspec:owl-rl#OWL 2 RL rules#Rules unfold in an importing module]] {level: unit}
example : prpSpo2Two ∈ owlRules := by simp [owlRules, owlRLRules, owlRLDerivationRules]

-- @tg: verifies:: [[openspec:owl-rl#OWL 2 RL rules#Rules unfold in an importing module]] {level: unit}
example : prpSpo2Two.body.length = 7 ∧ prpSpo2Two.name = "prp-spo2-2" := ⟨rfl, rfl⟩

-- @tg: verifies:: [[openspec:owl-rl#OWL 2 RL rules#Rules unfold in an importing module]] {level: unit}
example : elIntE1 ∈ owlELRules := by simp [owlELRules, elRules]

-- @tg: verifies:: [[openspec:owl-rl#OWL 2 RL rules#Rules unfold in an importing module]] {level: unit}
example : elIntE1.body.length = 6 ∧ elIntE1.name = "el-int-e1" := ⟨rfl, rfl⟩

-- @tg: verifies:: [[openspec:owl-rl#OWL 2 RL rules#Rules unfold in an importing module]] {level: unit}
example : elEx.body.length = 6 ∧ elIntI3.body.length = 10 := ⟨rfl, rfl⟩

-- @tg: verifies:: [[openspec:owl-rl#OWL 2 RL rules#Rules unfold in an importing module]] {level: unit}
example : eqDiff1 ∈ owlClashRules := by simp [owlClashRules]

-- @tg: verifies:: [[openspec:owl-rl#OWL 2 RL rules#Rules unfold in an importing module]] {level: unit}
example : eqDiff1.body.length = 2 ∧ eqDiff1.name = "eq-diff1" := ⟨rfl, rfl⟩

-- @tg: verifies:: [[openspec:owl-el#EL completion rules#Intersection patterns with caller-chosen list nodes]] {level: unit}
/-- `int2` with its own node names: every pattern, the `rdf:rest` links included. -/
example : Build.int2 "y" "d" "e" "m" "m2" =
    [⟨.var "y", .const (.iri intersectionOf), .var "m"⟩,
     ⟨.var "m", .const (.iri Vocab.rdf.first), .var "d"⟩,
     ⟨.var "m", .const (.iri Vocab.rdf.rest), .var "m2"⟩,
     ⟨.var "m2", .const (.iri Vocab.rdf.first), .var "e"⟩,
     ⟨.var "m2", .const (.iri Vocab.rdf.rest), .const (.iri Vocab.rdf.nil)⟩] := rfl

-- @tg: verifies:: [[openspec:owl-el#EL completion rules#Intersection patterns with caller-chosen list nodes]] {level: unit}
/-- `int3` with its own node names. -/
example : Build.int3 "y" "d" "e" "f" "m" "m2" "m3" =
    [⟨.var "y", .const (.iri intersectionOf), .var "m"⟩,
     ⟨.var "m", .const (.iri Vocab.rdf.first), .var "d"⟩,
     ⟨.var "m", .const (.iri Vocab.rdf.rest), .var "m2"⟩,
     ⟨.var "m2", .const (.iri Vocab.rdf.first), .var "e"⟩,
     ⟨.var "m2", .const (.iri Vocab.rdf.rest), .var "m3"⟩,
     ⟨.var "m3", .const (.iri Vocab.rdf.first), .var "f"⟩,
     ⟨.var "m3", .const (.iri Vocab.rdf.rest), .const (.iri Vocab.rdf.nil)⟩] := rfl

-- @tg: verifies:: [[openspec:owl-el#EL completion rules#Two intersection patterns share no variable]] {level: unit}
/-- Two intersection patterns with different node names share no variable. -/
example : ((Build.int2 "x" "a" "b" "l" "l2").flatMap TPat.vars).all
    (fun n => !((Build.int2 "y" "d" "e" "m" "m2").flatMap TPat.vars).contains n) = true := by decide

/-- A 0.7.0-style constructor of the rule conditions migrated by `OWLConds.ofNoLists`: the old
fields go in `OWLConds.Base`, and an empty list vocabulary gives the seven list fields. -/
example {I : SimpleInterp} (h : OWLConds.Base I) (hn : NoListVocab I) : OWLConds I :=
  OWLConds.ofNoLists { h with sameAs := h.sameAs } hn

private def iri (n : String) : Term := .iri ⟨"http://example.org/" ++ n⟩

/-- `ex:p owl:propertyChainAxiom (ex:q1 ex:q2 ex:q3 ex:q4)`. -/
private def chain4 : Graph := Graph.ofList
  ([⟨iri "p", .iri propertyChainAxiom, iri "l1"⟩] ++ (List.range 4).flatMap fun i =>
    [⟨iri ("l" ++ toString (i + 1)), .iri Vocab.rdf.first, iri ("q" ++ toString (i + 1))⟩,
     ⟨iri ("l" ++ toString (i + 1)), .iri Vocab.rdf.rest,
       if i = 3 then .iri Vocab.rdf.nil else iri ("l" ++ toString (i + 2))⟩])

-- `Graph` is opaque (a hash set), so `listLengths` of a concrete graph does not reduce
-- native: hash-index
private theorem chain4_lengths : listLengths chain4 = [4] := by native_decide

/-- The instance of `prp-spo2` at 4 is in the OWL rule list of a graph with a chain of four. -/
example : prpSpo2T.instance 4 .whole ∈ owlRulesFor chain4 := by
  apply List.mem_append_right
  rw [listRules, chain4_lengths]
  exact List.mem_flatMap.2 ⟨prpSpo2T, List.mem_cons_self .., List.mem_flatMap.2
    ⟨4, List.mem_filter.2 ⟨List.mem_singleton_self _, by decide⟩, List.mem_singleton_self _⟩⟩

end OwlTests.Module
