import LeanRDF

/-! Scenarios of `rdfs-entailment#Value guards`, `#Datatype rules over recognized datatypes` and
`#Datatype typing in every position`: the value guards, the rule lists over recognized
datatypes and their soundness, checked at build time. -/

namespace LeanRDF.Tests.EntailmentDatatypes

open Vocab LeanRDF.Cert RDFS Xsd

private def ex (n : String) : Term := .iri ⟨"http://example.org/" ++ n⟩
private def T (s p o : Term) : Triple := ⟨s, p, o⟩
private def typed (lex : String) (d : DType) : Term := .lit (.typed lex d.iri)
private def ty : Term := .iri rdf.type
/-- The substitution that maps every variable to `t`. -/
private def at1 (t : Term) : Subst := fun _ => t

-- @tg: verifies:: [[openspec:rdfs-entailment#Value guards#valueIn accepts well-typed literals of its datatype]] {level: unit}
#guard (Guard.valueIn "l" .integer).check (at1 (typed "7" .integer))
#guard !(Guard.valueIn "l" .integer).check (at1 (typed "c" .integer))
#guard !(Guard.valueIn "l" .integer).check (at1 (typed "7" .string))
#guard !(Guard.valueIn "l" .decimal).check (at1 (typed "7" .integer))
#guard (Guard.valueIn "l" .decimal).check (at1 (typed "7.5" .decimal))
#guard (Guard.valueIn "l" .boolean).check (at1 (typed "true" .boolean))
#guard (Guard.valueIn "l" .dateTime).check (at1 (typed "2026-12-12T10:00:00+02:00" .dateTime))
example : (Guard.valueIn "l" .integer).Holds (at1 (typed "7" .integer)) :=
  Guard.check_sound (by decide +kernel)

-- @tg: verifies:: [[openspec:rdfs-entailment#Value guards#containsIllTyped looks inside triple terms]] {level: unit}
private def inTT (l : Term) : Term := .triple (ex "a") (ex "b") l
#guard (Guard.containsIllTyped [.integer] "o").check (at1 (inTT (typed "c" .integer)))
#guard !(Guard.containsIllTyped [.integer] "o").check (at1 (inTT (typed "1" .integer)))
#guard (Guard.containsIllTyped [.integer] "o").check (at1 (.triple (ex "a") (ex "b") (inTT (typed "c" .integer))))
-- a datatype outside `ds` is not recognized, so its ill-typed literals do not count
#guard !(Guard.containsIllTyped [.decimal] "o").check (at1 (inTT (typed "c" .integer)))
example : (Guard.containsIllTyped [.integer] "o").Holds (at1 (inTT (typed "c" .integer))) :=
  .o (.lit (by decide +kernel) (by decide +kernel))

/-! ## Datatype rules over recognized datatypes -/

private def age : Graph := Graph.ofList [T (ex "a") (ex "age") (typed "42" .integer)]
private def ageCert : Certificate :=
  { nodes := [ ⟨0, T (ex "a") (ex "age") (typed "42" .integer), "fact", []⟩,
               ⟨1, T (typed "42" .integer) ty (.iri DType.integer.iri), "GrdfD1-value-integer", [0]⟩,
               ⟨2, T (typed "42" .integer) ty (.iri DType.decimal.iri), "GrdfD1-decimal-of-integer", [1]⟩ ]
    goals := [1, 2] }
private def ageTyped : Graph := Graph.ofList [T (typed "42" .integer) ty (.iri DType.integer.iri),
  T (typed "42" .integer) ty (.iri DType.decimal.iri)]

-- @tg: verifies:: [[openspec:rdfs-entailment#Datatype rules over recognized datatypes#An integer literal is typed]] {level: unit}
#guard checkQueryB (rdfRulesOver [.integer, .decimal]) age ageTyped ageCert
-- without `xsd:decimal`, the decimal typing has no rule
#guard !checkQueryB (rdfRulesOver [.integer]) age ageTyped ageCert
theorem age_typed : age.RDFEntailsOver [.integer, .decimal] ageTyped :=
  -- native: guard
  checkQueryOver_sound_rdf (c := ageCert) (checkQueryOverB_ok (by native_decide))

-- the rule lists over `ds` depend on the set `ds` only, and their names are unique
/-- Every sublist of a list. -/
private def subs : List DType → List (List DType)
  | [] => [[]]
  | d :: ds => (subs ds).flatMap fun s => [s, d :: s]
#guard rulesDigest (rdfsRulesOver [.decimal, .integer, .integer]) == rulesDigest (rdfsRulesOver [.integer, .decimal])
#guard (subs DType.all).length == 32 && (subs DType.all).all fun ds => decide (Rule.UniqueNames (rdfsRulesOver ds)) &&
  decide (Rule.UniqueNames (rdfRulesOver ds))
#guard (rdfsRulesOver DType.all).all fun r => decide r.RangeRestricted
#guard (datatypeRulesOver DType.all).length == 11 && (propositionDatatypeRulesOver DType.all).length == 10 &&
  (datatypeAxiomsOver DType.all).length == 4

-- @tg: verifies:: [[openspec:rdfs-entailment#Datatype rules over recognized datatypes#Datatype rule sets are sound]] {level: unit}
/-- info: 'LeanRDF.rdfRulesOver_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rdfRulesOver_sound
/-- info: 'LeanRDF.rdfsRulesOver_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms rdfsRulesOver_sound

/-! ## Datatype typing in every position -/

private def lit : Term := .lit (.lang "x" "en")
private def prop : Term := .triple (ex "a") (ex "p") lit
private def reif : Graph := Graph.ofList [T (ex "r") (.iri rdf.reifies) prop]
private def reifCert : Certificate :=
  { nodes := [ ⟨0, T (ex "r") (.iri rdf.reifies) prop, "fact", []⟩,
               ⟨1, T prop ty (.iri rdfs.Proposition), "Grdfs14-o", [0]⟩,
               ⟨2, T lit ty (.iri rdf.langString), "GrdfD1-langString-in-o", [1]⟩ ]
    goals := [2] }
private def litTyped : Graph := Graph.ofList [T lit ty (.iri rdf.langString)]

-- @tg: verifies:: [[openspec:rdfs-entailment#Datatype typing in every position#A literal inside a triple term is typed under RDFS over D₀]] {level: unit}
#guard checkQueryB (rdfsRulesOver []) reif litTyped reifCert
-- the default regime keeps the position simplification
#guard !checkQueryB rdfsRules reif litTyped reifCert
theorem lit_typed : reif.RDFSEntailsOver [] litTyped :=
  -- native: guard
  checkQueryOver_sound (c := reifCert) (checkQueryOverB_ok (by native_decide))
-- a literal in subject position, under RDFS over D₀
#guard checkQueryB (rdfsRulesOver [])
  (Graph.ofList [T lit (ex "p") (ex "o")]) litTyped
  { nodes := [⟨0, T lit (ex "p") (ex "o"), "fact", []⟩,
              ⟨1, T lit ty (.iri rdf.langString), "GrdfD1-langString-s", [0]⟩], goals := [1] }

-- @tg: verifies:: [[openspec:rdfs-entailment#Datatype typing in every position#The base rule lists and their digests are unchanged]] {level: unit}
-- The digests bound in the recorded `rdfs` envelopes (`examples/`, `check/CheckTests/data/`);
-- `rdfRules` has no recorded envelope, and its digest is the one before this change. The
-- `owlRules` digest is pinned in `leanrdf-owl`'s tests.
#guard rulesDigest rdfsRules == "sha256:3f141744e87a45ff3f53143c7ec7108de3bd0f6393c030b72d5b1bb1c3a3e9d0"
#guard rulesDigest rdfRules == "sha256:ead120fbbb4803fc2bed88bef7e8a4f0e2cd3d31e5587ab94d8c3d78c85e57e2"
#guard rdfsRules.length == 80 && rdfRules.length == 14
#guard rulesDigest (rdfsRulesOver []) != rulesDigest rdfsRules &&
  rulesDigest (rdfRulesOver []) == rulesDigest rdfRules
example : ∀ r ∈ rdfsRules, r.Sound := rdfsRules_sound

/-- info: 'LeanRDF.baseDatatypePositionRules_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms baseDatatypePositionRules_sound

end LeanRDF.Tests.EntailmentDatatypes
