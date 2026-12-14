import LeanRDF

/-! Scenarios of `rdfs-entailment#Value comparison guards`: comparison guards over the values of
recognized datatypes, checked at build time, and a domain rule with a comparison guard in a
certificate checked modulo values. -/

namespace LeanRDF.Tests.EntailmentComparisons

open Vocab LeanRDF.Cert RDFS Xsd

private def ex (n : String) : Term := .iri ⟨"http://example.org/" ++ n⟩
private def T (s p o : Term) : Triple := ⟨s, p, o⟩
private def typedL (lex : String) (d : DType) : Literal := .typed lex d.iri
private def typed (lex : String) (d : DType) : Term := .lit (typedL lex d)
private def ty : Term := .iri rdf.type
/-- The substitution that maps every variable to `t`. -/
private def at1 (t : Term) : Subst := fun _ => t

private def adultGuard : Guard := .valueCompare .ge (.var "a") (.lit (typedL "18" .integer))

-- @tg: verifies:: [[openspec:rdfs-entailment#Value comparison guards#Comparisons use values]] {level: unit}
#guard adultGuard.check (at1 (typed "18.0" .decimal))
#guard !adultGuard.check (at1 (typed "17" .integer))
#guard adultGuard.check (at1 (typed "042" .integer))
-- every operator, on 1 and 2
#guard [CmpOp.lt, .le, .eq, .ne, .ge, .gt].map (fun op =>
    (Guard.valueCompare op (.lit (typedL "1" .integer)) (.lit (typedL "2.0" .decimal))).check (at1 (ex "x"))) ==
  [true, true, false, true, false, false]
example : adultGuard.Holds (at1 (typed "18.0" .decimal)) := Guard.check_sound (by decide +kernel)
example : ¬ adultGuard.Holds (at1 (typed "17" .integer)) := fun h =>
  absurd (Guard.check_complete h) (by decide +kernel)

-- @tg: verifies:: [[openspec:rdfs-entailment#Value comparison guards#A value-less side never compares]] {level: unit}
private def neGuard : Guard := .valueCompare .ne (.var "x") (.lit (typedL "1" .integer))
#guard !neGuard.check (at1 (ex "a"))
#guard !neGuard.check (at1 (typed "c" .integer))
#guard neGuard.check (at1 (typed "2" .integer))
-- a datatype that is not recognized has no value
#guard !neGuard.check (at1 (.lit (.typed "2" ⟨"http://www.w3.org/2001/XMLSchema#int"⟩)))
example : ¬ neGuard.Holds (at1 (ex "a")) := fun ⟨_, _, h, _⟩ => nomatch h

-- @tg: verifies:: [[openspec:rdfs-entailment#Value comparison guards#A domain rule with a comparison is sound]] {level: unit}
/-- A domain rule: whoever has an age of at least 18 is an adult. -/
private def adult : Rule :=
  { name := "ex-adult", body := [⟨.var "p", .const (ex "age"), .var "a"⟩],
    head := ⟨.var "p", .const ty, .const (ex "Adult")⟩, guards := [adultGuard] }
private def bob : Graph := Graph.ofList [T (ex "bob") (ex "age") (typed "042" .integer)]
private def bobAdult : Graph := Graph.ofList [T (ex "bob") ty (ex "Adult")]
/-- The certificate is about the value normalization of the data: `"042"` becomes `"42"`. -/
private def bobCert : Certificate :=
  { nodes := [ ⟨0, T (ex "bob") (ex "age") (typed "42" .integer), "fact", []⟩,
               ⟨1, T (ex "bob") ty (ex "Adult"), "ex-adult", [0]⟩ ]
    goals := [1] }
#guard checkQueryOverB [.integer] (rdfsRulesOver [.integer] ++ [adult]) bob bobAdult bobCert
-- a younger person is not an adult
#guard !checkQueryOverB [.integer] (rdfsRulesOver [.integer] ++ [adult])
  (Graph.ofList [T (ex "bob") (ex "age") (typed "017" .integer)]) bobAdult
  { bobCert with nodes := [ ⟨0, T (ex "bob") (ex "age") (typed "17" .integer), "fact", []⟩,
                            ⟨1, T (ex "bob") ty (ex "Adult"), "ex-adult", [0]⟩ ] }
-- the rules digest binds the comparison
#guard rulesDigest (rdfsRulesOver [.integer] ++ [adult]) !=
  rulesDigest (rdfsRulesOver [.integer] ++ [{ adult with guards := [.valueCompare .gt (.var "a") (.lit (typedL "18" .integer))] }])

/-- The domain statement of the rule: in the interpretations where it holds, the rule is sound
by definition; `checkQueryOver_sound_with` puts it next to the RDFS rules over `[integer]`. -/
private def AdultTheory (I : SimpleInterp) : Prop :=
  ∀ (A : BlankNode → I.Dom) (σ : Subst), (∀ gd ∈ adult.guards, gd.Holds σ) →
    (∀ b ∈ adult.body, I.Holds A (b.apply σ)) → I.Holds A (adult.head.apply σ)

theorem bob_adult : ∀ I : XsdInterp [.integer], I.IsRDFS → AdultTheory I.toSimpleInterp →
    I.Satisfies bob → I.Satisfies bobAdult :=
  checkQueryOver_sound_with (C := AdultTheory) (extra := [adult])
    (fun r hr I hI => by simp only [List.mem_singleton] at hr; subst hr; exact hI.2)
    -- native: guard
    (c := bobCert) (checkQueryOverB_ok (by native_decide))

/-- `Guard.check_sound` gives the guard's meaning in every `XsdInterp [integer]`: the age
literal denotes, its value is at least 18, and it denotes the same element as `"18"` exactly
when the values are equal. -/
example (I : XsdInterp [.integer]) (hI : I.IsRDF) (σ : Subst) (l : Literal) (hl : σ "a" = .lit l)
    (hr : l.recognized [.integer] = true) (h : adultGuard.check σ = true) :
    ∃ x y xa xb, l.dvalue? = some x ∧ (typedL "18" .integer).dvalue? = some y ∧ (y.Lt x ∨ x = y) ∧
      I.IL l = some xa ∧ I.IL (typedL "18" .integer) = some xb ∧ (xa = xb ↔ x = y) :=
  Guard.valueCompare_denote hI.toCore (Guard.check_sound h) hl rfl hr (by decide +kernel)

-- no rule of the RDF and RDFS rule lists compares values
#guard (rdfsRulesOver DType.all ++ rdfRulesOver DType.all ++ rdfsRules ++ rdfRules).all fun r =>
  r.guards.all fun | .valueCompare .. => false | _ => true

end LeanRDF.Tests.EntailmentComparisons
