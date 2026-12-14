import LeanRDF

/-! Scenarios of `countermodels` in the core, on countermodels recorded from the finder of
`leanrdf-elpi` (`Tests/data/model/`): presentations, their interpretations, the lifting lemmas,
the model checker and its soundness, and the JSON form. -/

namespace LeanRDF.Tests.Countermodels

open Vocab LeanRDF.Model Presentation

private def ex (n : String) : IRI := ⟨"http://example.org/" ++ n⟩
private def T (s p o : IRI) : Triple := ⟨.iri s, .iri p, .iri o⟩
private def load (src : String) : Presentation := ((Countermodel.parse src).toOption.map (·.model)).getD default

private def subclassM := load (include_str "../data/model/subclass-not-symmetric.json")
private def typeM := load (include_str "../data/model/type-not-transferred.json")
private def domainM := load (include_str "../data/model/domain-needs-property.json")
private def petsM := load (include_str "../data/model/pets-tom-dog.json")
private def membersSrc := include_str "../data/model/members.json"
private def membersM := load membersSrc

private def petsG : Graph := (NTriples.parse "
<http://example.org/Dog> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <http://example.org/Mammal> .
<http://example.org/Cat> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <http://example.org/Mammal> .
<http://example.org/Mammal> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <http://example.org/Animal> .
<http://example.org/hasPet> <http://www.w3.org/2000/01/rdf-schema#domain> <http://example.org/Person> .
<http://example.org/hasPet> <http://www.w3.org/2000/01/rdf-schema#range> <http://example.org/Animal> .
<http://example.org/hasDog> <http://www.w3.org/2000/01/rdf-schema#subPropertyOf> <http://example.org/hasPet> .
<http://example.org/hasDog> <http://www.w3.org/2000/01/rdf-schema#range> <http://example.org/Dog> .
<http://example.org/alice> <http://example.org/hasDog> <http://example.org/rex> .
<http://example.org/bob> <http://example.org/hasPet> <http://example.org/tom> .
<http://example.org/tom> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/Cat> .
<http://example.org/rex> <http://www.w3.org/2000/01/rdf-schema#label> \"Rex\"@en .
").toOption.getD (Graph.ofList [])
private def tomDog : Graph := Graph.ofList [T (ex "tom") rdf.type (ex "Dog")]

private def failure (r : CRegime) (g q : Graph) (P : Presentation) (budget : Nat := 1000000) : String :=
  (countermodelFailure r g q P budget).getD "accepted"

/-! ## Presentations -/

-- @tg: verifies:: [[openspec:countermodels#Model presentations#A well-formed presentation is accepted]] {level: unit}
#guard failed? petsM.wfChecks == none
#guard decide petsM.WellFormed

-- @tg: verifies:: [[openspec:countermodels#Model presentations#Impure kinds are rejected]] {level: unit}
private def someOverride : Literal × Nat := (petsM.overrides.head?).getD default
#guard failed? { petsM with overrides := (someOverride.1, 0) :: petsM.overrides.tail }.wfChecks ==
  some "overrides are values in resource sorts of their kind"
#guard failed? { petsM with strSort := petsM.langSort }.wfChecks ==
  some "literal default sorts have their kinds and are resources"
private def extraStringSort : Presentation :=
  { petsM with kinds := petsM.kinds.push .string, ir := petsM.ir.push true, ip := petsM.ip.push false }
#guard failed? extraStringSort.wfChecks == some "every literal sort is a default or an override sort"

/-! ## Interpretations -/

-- @tg: verifies:: [[openspec:countermodels#Presentation interpretations#IT is injective by construction]] {level: unit}
example (P : Presentation) (hw : P.WellFormed) (x y z x' y' z' : CDom)
    (h : (P.interp hw).IT x y z = (P.interp hw).IT x' y' z') : x = x' ∧ y = y' ∧ z = z' := by
  cases h; exact ⟨rfl, rfl, rfl⟩

-- @tg: verifies:: [[openspec:countermodels#Presentation interpretations#Literal values are injective]] {level: unit}
example (P : Presentation) (hw : P.WellFormed) : ∀ s t s' t',
    (P.dinterp hw).langVal s t = (P.dinterp hw).langVal s' t' → s = s' ∧ t = t' :=
  (P.dinterp hw).langVal_inj

-- @tg: verifies:: [[openspec:countermodels#Presentation interpretations#Presentation string values follow the lexical space]] {level: unit}
example (P : Presentation) (hw : P.WellFormed) :
    (P.dinterp hw).strVal "ab" = some (.lit (.typed "ab" xsd.string)) ∧
      (P.dinterp hw).strVal "a\x00b" = none :=
  ⟨by have h : Xsd.isStringLexical "ab" = true := (by simp [Xsd.isStringLexical, Xsd.isXmlChar])
      show (if Xsd.isStringLexical "ab" then _ else _) = _
      simp only [h]; rfl,
   (P.dinterp hw).strVal_lex _ (by simp [Xsd.isStringLexical, Xsd.isXmlChar])⟩

/-! ## Lifting -/

-- @tg: verifies:: [[openspec:countermodels#Lifting lemmas#The rdf:_n axioms lift]] {level: unit}
#guard membersM.iris.any (·.1 == rdf.member 1) && membersM.iris.any (·.1 == rdf.member 2)
#guard failed? membersM.rdfChecks == none

-- @tg: verifies:: [[openspec:countermodels#Lifting lemmas#Datatype classes lift through kind purity]] {level: unit}
-- The sort-level string_class holds on the pets model, so `isRDF_of` gives `string_class` for every
-- element; the pets model is accepted under `rdf` below.
#guard failed? petsM.rdfChecks == none

-- @tg: verifies:: [[openspec:countermodels#Lifting lemmas#A violated sort-level condition is detected]] {level: unit}
private def noRexMammal : Presentation :=
  { petsM with ext := petsM.ext.filter (· != (petsM.sI rdf.type, petsM.sI (ex "rex"), petsM.sI (ex "Mammal"))) }
#guard failed? noRexMammal.rdfsChecks == some "RDFS: rdfs:subClassOf includes class extensions"

/-! ## The model checker -/

-- @tg: verifies:: [[openspec:countermodels#Model checker#subClassOf is not symmetric]] {level: unit}
#guard failure .rdfs (Graph.ofList [T (ex "A") rdfs.subClassOf (ex "B")])
  (Graph.ofList [T (ex "B") rdfs.subClassOf (ex "A")]) subclassM == "accepted"

-- @tg: verifies:: [[openspec:countermodels#Model checker#A model of q is rejected]] {level: unit}
#guard (failure .rdfs petsG (Graph.ofList [⟨.bnode ⟨"x"⟩, .iri rdf.type, .iri (ex "Mammal")⟩]) petsM).startsWith
  "the query holds under the assignment [_:x↦"

-- @tg: verifies:: [[openspec:countermodels#Model checker#A model that misses g is rejected]] {level: unit}
private def noAliceRex : Presentation :=
  { petsM with ext := petsM.ext.filter (· != (petsM.sI (ex "hasDog"), petsM.sI (ex "alice"), petsM.sI (ex "rex"))) }
#guard failure .rdfs petsG tomDog noAliceRex ==
  "a data triple does not hold: <http://example.org/alice> <http://example.org/hasDog> <http://example.org/rex>"

-- @tg: verifies:: [[openspec:countermodels#Presentation interpretations#A graph with an ill-typed string has no countermodel]] {level: unit}
private def illTypedG : Graph :=
  Graph.ofList (⟨.iri (ex "alice"), .iri (ex "p"), .lit (.typed "a\x00b" xsd.string)⟩ :: petsG.toList)
#guard (failure .rdfs illTypedG tomDog petsM).startsWith
  "a data triple does not hold: <http://example.org/alice> <http://example.org/p> "

-- @tg: verifies:: [[openspec:countermodels#Model checker#Budget exhaustion is not acceptance]] {level: unit}
#guard (failure .rdfs petsG (Graph.ofList [⟨.bnode ⟨"x"⟩, .iri rdf.type, .iri (ex "Dog")⟩]) petsM 3).startsWith
  "the query search needs"

/-! ## The indexed checker -/

/- `countermodelFailure` decides the conditions through hash indexes; it gives the result of
the list definitions, `countermodelFailureSpec`, on every model and regime here. -/
private def agrees (g q : Graph) (P : Presentation) (budget : Nat := 1000000) : Bool :=
  [CRegime.simple, .rdf, .rdfs].all fun r =>
    countermodelFailure r g q P budget == countermodelFailureSpec r g q P budget
#guard agrees petsG tomDog petsM && agrees petsG tomDog noAliceRex &&
  agrees petsG (Graph.ofList [⟨.bnode ⟨"x"⟩, .iri rdf.type, .iri (ex "Mammal")⟩]) petsM &&
  agrees petsG (Graph.ofList [⟨.bnode ⟨"x"⟩, .iri rdf.type, .iri (ex "Dog")⟩]) petsM 3 &&
  agrees (Graph.ofList [T (ex "A") rdfs.subClassOf (ex "B")])
    (Graph.ofList [T (ex "B") rdfs.subClassOf (ex "A")]) subclassM &&
  agrees petsG tomDog subclassM && agrees petsG tomDog typeM && agrees petsG tomDog domainM &&
  agrees petsG tomDog membersM

/- A rejection does not echo a deeply nested data term in full. -/
private def deepTerm : Nat → Term
  | 0 => .iri (ex "o")
  | n + 1 => .triple (.iri (ex "s")) (.iri (ex "p")) (deepTerm n)
#guard failure .rdfs (Graph.ofList [⟨.iri (ex "x"), .iri (ex "q"), deepTerm 100⟩]) tomDog petsM ==
  "a data triple does not hold: <http://example.org/x> <http://example.org/q> <<( … )>>"

/-- info: 'LeanRDF.Model.countermodelFailure_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms countermodelFailure_eq_spec

/-! ## Soundness -/

-- @tg: verifies:: [[openspec:countermodels#Countermodel soundness#An accepted countermodel gives non-entailment]] {level: unit}
theorem pets_not_tom_dog : ¬ petsG.RDFSEntails tomDog :=
  -- native: hash-index
  checkCountermodel_sound_rdfs (P := petsM) (budget := 1000000) (checkCountermodelB_ok (by native_decide))

-- @tg: verifies:: [[openspec:countermodels#Countermodel soundness#Refuting RDFS refutes the weaker regimes]] {level: unit}
theorem pets_not_tom_dog_rdf : ¬ petsG.RDFEntails tomDog := fun h => pets_not_tom_dog h.toRDFS
theorem pets_not_tom_dog_simple : ¬ petsG.SimpleEntails tomDog :=
  fun h => pets_not_tom_dog h.toD.toRDF.toRDFS

-- @tg: verifies:: [[openspec:countermodels#Countermodel soundness#The hand-built vacuity countermodels are reproduced]] {level: unit}
theorem subClassOf_not_symmetric :
    ¬ (Graph.ofList [T (ex "A") rdfs.subClassOf (ex "B")]).RDFSEntails
      (Graph.ofList [T (ex "B") rdfs.subClassOf (ex "A")]) :=
  -- native: hash-index
  checkCountermodel_sound_rdfs (P := subclassM) (budget := 1000000) (checkCountermodelB_ok (by native_decide))

theorem type_not_transferred :
    ¬ (Graph.ofList [T (ex "x") rdf.type (ex "C")]).RDFSEntails
      (Graph.ofList [T (ex "x") rdf.type (ex "D")]) :=
  -- native: hash-index
  checkCountermodel_sound_rdfs (P := typeM) (budget := 1000000) (checkCountermodelB_ok (by native_decide))

theorem domain_needs_its_property :
    ¬ (Graph.ofList [T (ex "p") rdfs.domain (ex "C"), T (ex "x") (ex "q") (ex "y")]).RDFSEntails
      (Graph.ofList [T (ex "x") rdf.type (ex "C")]) :=
  -- native: hash-index
  checkCountermodel_sound_rdfs (P := domainM) (budget := 1000000) (checkCountermodelB_ok (by native_decide))

-- @tg: verifies:: [[openspec:countermodels#Countermodel soundness#Countermodel theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Model.checkCountermodel_sound_rdfs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkCountermodel_sound_rdfs

/-- info: 'LeanRDF.Model.checkCountermodel_sound_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkCountermodel_sound_rdf

/-- info: 'LeanRDF.Model.checkCountermodel_sound_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkCountermodel_sound_simple

/-- info: 'LeanRDF.Model.checkCountermodel_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkCountermodel_consistent

/-! ## Triple-term sorts -/

/-- `P` with a new triple sort for `key`: a copy of the default triple sort, with its `IEXT`
rows, listed in the table. -/
private def withTripleSort (P : Presentation) (key : Nat × Nat × Nat) : Presentation :=
  let k := P.n
  let d := P.tripleSort
  let sw := fun x => if x == d then k else x
  { P with kinds := P.kinds.push .triple, ir := P.ir.push true, ip := P.ip.push false,
           tripleSorts := P.tripleSorts ++ [(key, k)],
           ext := P.ext ++ (P.ext.filter fun e => e.2.1 == d || e.2.2 == d).map
             fun e => (e.1, sw e.2.1, sw e.2.2) }

private def tomDogKey : Nat × Nat × Nat :=
  (petsM.sI (ex "tom"), petsM.sI rdf.type, petsM.sI (ex "Dog"))
private def ttM := withTripleSort petsM tomDogKey
private def tt (s p o : IRI) : Term := .triple (.iri s) (.iri p) (.iri o)

#guard failed? ttM.wfChecks == none && failed? ttM.rdfChecks == none &&
  failed? ttM.rdfsChecks == none

-- @tg: verifies:: [[openspec:countermodels#Triple-term sort table#Different components give different sorts]] {level: unit}
#guard petsM.sI (ex "Dog") != petsM.sI (ex "Cat") &&
  ttM.sden (fun _ => 0) (tt (ex "tom") rdf.type (ex "Dog")) == some petsM.n &&
  ttM.sden (fun _ => 0) (tt (ex "tom") rdf.type (ex "Cat")) == some ttM.tripleSort

-- @tg: verifies:: [[openspec:countermodels#Triple-term sort table#Nested triple terms are keyed recursively]] {level: unit}
private def nestedKey : Nat × Nat × Nat := (ttM.sI (ex "alice"), ttM.sI rdf.type, petsM.n)
private def nestedM := withTripleSort ttM nestedKey
#guard nestedM.sden (fun _ => 0)
    (.triple (.iri (ex "alice")) (.iri rdf.type) (tt (ex "tom") rdf.type (ex "Dog"))) ==
  some (petsM.n + 1)
example (P : Presentation) (x y z w : CDom) :
    P.sortOf (.tt x y (.tt z w z)) =
      P.ttSort (P.sortOf x) (P.sortOf y) (P.ttSort (P.sortOf z) (P.sortOf w) (P.sortOf z)) := by
  rw [sortOf_tt, sortOf_tt]

-- @tg: verifies:: [[openspec:countermodels#Triple-term sort table#The lemma about triple-term sorts is axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Model.Presentation.sortOf_tt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Presentation.sortOf_tt

-- @tg: verifies:: [[openspec:countermodels#Model presentations#A bad triple-sort table is rejected]] {level: unit}
private def badTable (P : Presentation) : Option String := failed? P.wfChecks
#guard badTable { ttM with tripleSorts := [((ttM.n, 0, 0), petsM.n)] } ==
  some "triple-sort keys are in range and listed once"
#guard badTable { ttM with tripleSorts := [(tomDogKey, 0)] } ==
  some "triple sorts have kind triple and are resources"
#guard badTable { ttM with ir := ttM.ir.set! petsM.n false } ==
  some "triple sorts have kind triple and are resources"
#guard badTable { ttM with tripleSorts := ttM.tripleSorts ++ ttM.tripleSorts } ==
  some "triple-sort keys are in range and listed once"

-- @tg: verifies:: [[openspec:countermodels#Lifting lemmas#Every triple sort must be a proposition]] {level: unit}
private def notProposition : Presentation :=
  let row := (ttM.sI rdf.type, petsM.n, ttM.sI rdfs.Proposition)
  { ttM with ext := ttM.ext.filter (· != row) }
#guard failed? notProposition.wfChecks == none && failed? notProposition.rdfChecks == none &&
  failed? notProposition.rdfsChecks == some "RDFS: triple terms are rdfs:Proposition"

/-! ## JSON -/

-- @tg: verifies:: [[openspec:countermodels#Countermodel format#Countermodel JSON round-trips]] {level: unit}
#guard match Countermodel.parse membersSrc with
  | .ok c => c.model.overrides.any (fun (l, _) => match l with | .dirLang _ _ _ => true | _ => false) &&
      !c.model.assign.isEmpty && (Countermodel.parse c.render).toOption == some c
  | .error _ => false

-- @tg: verifies:: [[openspec:countermodels#Countermodel format#A table of triple sorts round-trips]] {level: unit}
#guard nestedM.tripleSorts.length == 2 &&
  let c : Countermodel := { regime := .rdfs, model := nestedM }
  (Countermodel.parse c.render).toOption == some c &&
    failure .rdfs petsG tomDog nestedM == failure .rdfs petsG tomDog petsM

-- @tg: verifies:: [[openspec:countermodels#Countermodel format#Recorded countermodels keep their verdict]] {level: unit}
private def recorded : List String :=
  [include_str "../data/model/subclass-not-symmetric.json",
   include_str "../data/model/type-not-transferred.json",
   include_str "../data/model/domain-needs-property.json",
   include_str "../data/model/pets-tom-dog.json", membersSrc,
   include_str "../../examples/countermodels/tom-dog.json",
   include_str "../../examples/countermodels/tom-dog-forged.json",
   include_str "../../examples/write-gate/ada-model.json"]
-- each reads with an empty table, and renders without one, as it was written
#guard recorded.all fun src => match Countermodel.parse src with
  | .ok c => c.model.tripleSorts.isEmpty && !((c.render.splitOn "tripleSorts").length > 1)
  | .error _ => false
-- the examples keep their verdicts: accepted, and the forged one rejected (the four models of
-- `Tests/data/model` are accepted by the theorems above)
private def exPets : Graph :=
  (NTriples.parse (include_str "../../examples/countermodels/pets.nt")).toOption.getD (Graph.ofList [])
private def exQuery : Graph :=
  (NTriples.parse (include_str "../../examples/countermodels/query-tom-dog.nt")).toOption.getD (Graph.ofList [])
#guard failure .rdfs exPets exQuery (load (include_str "../../examples/countermodels/tom-dog.json")) == "accepted"
#guard failure .rdfs exPets exQuery (load (include_str "../../examples/countermodels/tom-dog-forged.json")) ==
  "the query holds under the assignment []"


/-! ## Over recognized datatypes

The two countermodels of `Tests/data/model/integer-*.json` were recorded from
`findCountermodelOver` of `leanrdf-elpi` under `rdf`. -/

private def xsdI (n : String) : IRI := ⟨"http://www.w3.org/2001/XMLSchema#" ++ n⟩
private def litT (o : Literal) : Graph := Graph.ofList [⟨.iri (ex "a"), .iri (ex "p"), .lit o⟩]
private def int1 : Graph := litT (.typed "1" (xsdI "integer"))
private def int2 : Graph := litT (.typed "2" (xsdI "integer"))
private def int042 : Graph := litT (.typed "042" (xsdI "integer"))
private def int42 : Graph := litT (.typed "42" (xsdI "integer"))
private def dec15 : Graph := litT (.typed "1.5" (xsdI "decimal"))
private def intSrc := include_str "../data/model/integer-different-values.json"
private def intC : Countermodel := (Countermodel.parse intSrc).toOption.getD default
private def intM := intC.model
private def intDecM := load (include_str "../data/model/integer-decimal-query.json")

-- @tg: verifies:: [[openspec:countermodels#Countermodels over recognized datatypes#Different integer values are refuted]] {level: unit}
theorem int1_not_int2_over : ¬ int1.RDFEntailsOver [.integer] int2 :=
  checkCountermodelOver_sound_rdf (P := intM) (budget := 1000000)
    -- native: hash-index
    (checkCountermodelOverB_ok (by native_decide))
theorem int1_not_int2 : ¬ int1.RDFEntails int2 := fun e => int1_not_int2_over (Graph.RDFEntails.over e)

-- @tg: verifies:: [[openspec:countermodels#Countermodels over recognized datatypes#Equal values are never refuted]] {level: unit}
/-- `"042"` and `"42"` have one value: the normalized graphs are equal, so the entailment holds
over `[integer]` and the checker accepts no presentation at all, under any regime. -/
theorem int042_entails_int42 : int042.DEntailsOver [.integer] int42 := by
  intro I ⟨A, hA, hs⟩
  have e : I.IL (.typed "042" (xsdI "integer")) = I.IL (.typed "42" (xsdI "integer")) :=
    -- native: string-op
    (I.IL_xsd_eq _ _ (.num 42) (.num 42) (by native_decide) (by native_decide) (by native_decide)
      -- native: string-op
      (by native_decide)).2 rfl
  refine ⟨A, hA, fun t ht => ?_⟩
  simp only [int42, litT, Graph.mem_ofList, List.mem_singleton] at ht
  subst ht
  obtain ⟨s, p, o, h1, h2, h3, h4⟩ :=
    hs ⟨.iri (ex "a"), .iri (ex "p"), .lit (.typed "042" (xsdI "integer"))⟩ (by simp [int042, litT])
  have h3 : I.IL (.typed "042" (xsdI "integer")) = some o := h3
  exact ⟨s, p, o, h1, h2, (show I.IL _ = some o by rw [← e]; exact h3), h4⟩
theorem int042_never_refuted (r : CRegime) (P : Presentation) (b : Nat) :
    checkCountermodelOver [.integer] r int042 int42 P b ≠ .ok () := by
  intro h
  cases r with
  | simple => exact checkCountermodelOver_sound_simple h int042_entails_int42
  | rdf => exact checkCountermodelOver_sound_rdf h int042_entails_int42.toRDF
  | rdfs => exact checkCountermodelOver_sound_rdfs h int042_entails_int42.toRDF.toRDFS
-- and the finder's candidate under `simple` (whose closure is the data with the representatives)
-- is rejected
#guard (countermodelFailureOver [.integer] .simple int042 int42
  (Canonical.buildOver [.integer] ((int042.vnorm [.integer]).toList ++
    Canonical.repTriplesOver [.integer] (int42.vnorm [.integer]))) 1000000).isSome

-- @tg: verifies:: [[openspec:countermodels#Countermodels over recognized datatypes#The finder separates query literals]] {level: unit}
#guard intDecM.sortOfOver [.integer, .decimal] (.lit (.typed "1.5" (xsdI "decimal"))) ∉
    intDecM.litDefaultsOver [.integer, .decimal] &&
  intDecM.kind (intDecM.sortOfOver [.integer, .decimal] (.lit (.typed "1.5" (xsdI "decimal")))) == .decimal &&
  (checkCountermodelOver [.integer, .decimal] .rdf int1 dec15 intDecM).toBool

-- @tg: verifies:: [[openspec:countermodels#Countermodels over recognized datatypes#Datatype countermodel theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Model.checkCountermodelOver_sound_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkCountermodelOver_sound_simple

/-- info: 'LeanRDF.Model.checkCountermodelOver_sound_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkCountermodelOver_sound_rdf

/-- info: 'LeanRDF.Model.checkCountermodelOver_sound_rdfs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkCountermodelOver_sound_rdfs

/-- info: 'LeanRDF.Model.checkCountermodelOver_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkCountermodelOver_consistent

/-- info: 'LeanRDF.Model.countermodelFailureOver_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms countermodelFailureOver_eq_spec

/-! ### Presentations over recognized datatypes -/

/-- `P` with one more literal sort of kind `k` and the override `(l, k)`. -/
private def withOverride (P : Presentation) (l : Literal) (k : SortKind) : Presentation :=
  { P with kinds := P.kinds.push k, ir := P.ir.push true, ip := P.ip.push false,
           overrides := (l, P.n) :: P.overrides }

-- @tg: verifies:: [[openspec:countermodels#Model presentations#A non-canonical literal cannot be overridden over its datatype]] {level: unit}
#guard failed? (intM.wfChecksOver [.integer]) == none &&
  failed? ((withOverride intM (.typed "042" (xsdI "integer")) .integer).wfChecksOver [.integer]) ==
    some "overrides are values in resource sorts of their kind" &&
  !decide ((withOverride intM (.typed "042" (xsdI "integer")) .integer).WellFormedOver [.integer])

-- @tg: verifies:: [[openspec:countermodels#Model presentations#Without its datatype a literal keeps its old kind]] {level: unit}
#guard decide (withOverride petsM (.typed "042" (xsdI "integer")) .other).WellFormed &&
  failed? (withOverride petsM (.typed "042" (xsdI "integer")) .other).wfChecks == none

/-! ### JSON over recognized datatypes -/

-- @tg: verifies:: [[openspec:countermodels#Countermodel format over recognized datatypes#A countermodel over datatypes round-trips]] {level: unit}
#guard intC.datatypes == [.integer] && intM.intSort != 0 &&
  (Countermodel.parse intC.render).toOption == some intC &&
  (checkCountermodelOver intC.datatypes .rdf int1 int2 intM).toBool ==
    (checkCountermodelOver intC.datatypes .rdf int1 int2
      ((Countermodel.parse intC.render).toOption.getD default).model).toBool

-- @tg: verifies:: [[openspec:countermodels#Countermodel format over recognized datatypes#Recorded countermodels read over D₀]] {level: unit}
private def recordedAll : List String := recorded ++
  [include_str "../../check/CheckTests/data/pets-tom-dog-countermodel.json",
   include_str "../../check/CheckTests/data/pets-tom-dog-countermodel-forged.json"]
#guard recordedAll.all fun src => match Countermodel.parse src with
  | .ok c => c.datatypes.isEmpty && c.model.intSort == 0 && c.model.decSort == 0 &&
      c.model.boolSort == 0 && c.model.dtSort == 0 &&
      !((c.render.splitOn "datatypes").length > 1)
  | .error _ => false
-- the verdicts are those of before: see `Recorded countermodels keep their verdict` and the
-- soundness theorems above, which read the same files
#guard failure .rdfs exPets exQuery (load (include_str "../../examples/countermodels/tom-dog.json")) == "accepted"
#guard failure .rdfs petsG tomDog petsM == "accepted"

end LeanRDF.Tests.Countermodels
