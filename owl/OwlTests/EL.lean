import LeanRDFOwl

/-! Scenarios of `owl-el`: the intersection condition for two classes, and a certificate using
`el-ex` checked under `owlELRules`. -/

namespace LeanRDF.Owl.Tests.EL

open Vocab LeanRDF.Cert

-- @tg: verifies:: [[openspec:owl-el#Intersection condition#Two-element intersection]] {level: unit}
/-- `ICEXT(x) = ICEXT(a) ∩ ICEXT(b)` when `x owl:intersectionOf (a b)`. -/
example {I : SimpleInterp} (hI : OWLConds I) {x l a b : I.Dom}
    (h : I.IEXT (I.IS intersectionOf) x l) (hl : ListOf I l [a, b]) (y : I.Dom) (hy : I.IR y) :
    I.InClass y x ↔ I.InClass y a ∧ I.InClass y b :=
  (intersection_two hI h hl).2.2.2 y hy

private def ex (n : String) : Term := .iri ⟨"http://example.org/el#" ++ n⟩
private def T (s p o : Term) : Triple := ⟨s, p, o⟩
private def sc : Term := .iri rdfs.subClassOf

/-- `:Hand ⊑ ∃:hasPart.:Thumb`, `:Thumb ⊑ :Finger`, and `:R2 = ∃:hasPart.:Finger`. -/
private def handsL : List Triple :=
  [T (ex "Hand") sc (ex "R1"), T (ex "R1") (.iri someValuesFrom) (ex "Thumb"),
   T (ex "R1") (.iri onProperty) (ex "hasPart"), T (ex "Thumb") sc (ex "Finger"),
   T (ex "R2") (.iri someValuesFrom) (ex "Finger"), T (ex "R2") (.iri onProperty) (ex "hasPart")]
private def hands : Graph := Graph.ofList handsL

/-- `:Hand ⊑ :R2` by `el-ex`, its premises in the rule's order. -/
private def exCert : Certificate :=
  { nodes := [ ⟨0, T (ex "Hand") sc (ex "R1"), "fact", []⟩,
               ⟨1, T (ex "R1") (.iri someValuesFrom) (ex "Thumb"), "fact", []⟩,
               ⟨2, T (ex "R1") (.iri onProperty) (ex "hasPart"), "fact", []⟩,
               ⟨3, T (ex "Thumb") sc (ex "Finger"), "fact", []⟩,
               ⟨4, T (ex "R2") (.iri someValuesFrom) (ex "Finger"), "fact", []⟩,
               ⟨5, T (ex "R2") (.iri onProperty) (ex "hasPart"), "fact", []⟩,
               ⟨6, T (ex "Hand") sc (ex "R2"), "el-ex", [0, 1, 2, 3, 4, 5]⟩ ]
    goals := [6] }

-- @tg: verifies:: [[openspec:owl-el#EL completion rules#Existential monotonicity]] {level: unit}
#guard (check owlELRules hands exCert).toOption == some (T (ex "Hand") sc (ex "R2"))
#guard (check owlRules hands exCert).toOption.isNone

-- @tg: verifies:: [[openspec:kernel-check#Kernel proofs in tests]] {level: unit}
/-- The subsumption is OWL-entailed. -/
theorem hand_r2 : hands.OWLEntails (Graph.singleton (T (ex "Hand") sc (ex "R2"))) :=
  Derives.el_sound (checkK_sound (gl := handsL) (c := exCert) (by decide +kernel))

/- 10 EL rules on top of the 127 RDFS and OWL 2 RL rules. -/
#guard elRules.length == 10 && owlELRules.length == 152

/-! ## Intersections of any length -/

/-- The facts `ts` as nodes `0 … m-1`, then `t` by `rule` from all of them, as the only goal. -/
private def ruleCert (ts : List Triple) (rule : String) (t : Triple) : Certificate :=
  { nodes := (ts.zip (List.range ts.length)).map (fun (u, i) => ⟨i, u, "fact", []⟩) ++
      [⟨ts.length, t, rule, List.range ts.length⟩], goals := [ts.length] }

private def accepts (rules : List Rule) (g : Graph) (c : Certificate) (t : Triple) : Bool :=
  (checkQuery rules g (Graph.ofList [t]) c).toBool

/-- `:Q owl:intersectionOf (:A :B :C :D)`, its list nodes `:q1 … :q4`. -/
private def quad : List Triple :=
  [T (ex "Q") (.iri intersectionOf) (ex "q1"),
   T (ex "q1") (.iri rdf.first) (ex "A"), T (ex "q1") (.iri rdf.rest) (ex "q2"),
   T (ex "q2") (.iri rdf.first) (ex "B"), T (ex "q2") (.iri rdf.rest) (ex "q3"),
   T (ex "q3") (.iri rdf.first) (ex "C"), T (ex "q3") (.iri rdf.rest) (ex "q4"),
   T (ex "q4") (.iri rdf.first) (ex "D"), T (ex "q4") (.iri rdf.rest) (.iri rdf.nil)]

private def conjuncts : List Term := [ex "A", ex "B", ex "C", ex "D"]

/-- `:X ⊑ :A`, `:X ⊑ :B`, `:X ⊑ :C` and `:X ⊑ :D`. -/
private def introG : Graph := Graph.ofList (quad ++ conjuncts.map (T (ex "X") sc ·))

-- @tg: verifies:: [[openspec:owl-el#Intersections of any length#A four-way intersection classifies]] {level: unit}
#guard (elListRules introG).any (·.name == "el-int-i-4") &&
  accepts (owlELRulesFor introG) introG
    (ruleCert (quad ++ conjuncts.map (T (ex "X") sc ·)) "el-int-i-4" (T (ex "X") sc (ex "Q")))
    (T (ex "X") sc (ex "Q")) &&
  !accepts owlELRules introG
    (ruleCert (quad ++ conjuncts.map (T (ex "X") sc ·)) "el-int-i-4" (T (ex "X") sc (ex "Q")))
    (T (ex "X") sc (ex "Q"))

/-- `:X ⊑ :Q`. -/
private def elimFacts : List Triple := T (ex "X") sc (ex "Q") :: quad
private def elimG : Graph := Graph.ofList elimFacts

-- @tg: verifies:: [[openspec:owl-el#Intersections of any length#Elimination from a four-way intersection]] {level: unit}
#guard ((List.range 4).zip conjuncts).all fun (i, d) =>
  accepts (owlELRulesFor elimG) elimG
    (ruleCert elimFacts ("el-int-e-4-" ++ toString (i + 1)) (T (ex "X") sc d)) (T (ex "X") sc d)

/-- The subsumption through the four-way intersection is OWL-entailed. -/
theorem x_q : introG.OWLEntails (Graph.ofList [T (ex "X") sc (ex "Q")]) :=
  Derives.elFor_sound_graph _ (checkQuery_derives (checkQueryB_ok
    (c := ruleCert (quad ++ conjuncts.map (T (ex "X") sc ·)) "el-int-i-4" (T (ex "X") sc (ex "Q")))
    -- native: hash-index
    (by native_decide)))

/-- Intersections of two and three classes. -/
private def smallG : Graph := Graph.ofList
  [T (ex "P") (.iri intersectionOf) (ex "p1"), T (ex "p1") (.iri rdf.first) (ex "A"),
   T (ex "p1") (.iri rdf.rest) (ex "p2"), T (ex "p2") (.iri rdf.first) (ex "B"),
   T (ex "p2") (.iri rdf.rest) (.iri rdf.nil),
   T (ex "R") (.iri intersectionOf) (ex "r1"), T (ex "r1") (.iri rdf.first) (ex "A"),
   T (ex "r1") (.iri rdf.rest) (ex "r2"), T (ex "r2") (.iri rdf.first) (ex "B"),
   T (ex "r2") (.iri rdf.rest) (ex "r3"), T (ex "r3") (.iri rdf.first) (ex "C"),
   T (ex "r3") (.iri rdf.rest) (.iri rdf.nil)]

-- @tg: verifies:: [[openspec:owl-el#Intersections of any length#The ten static EL rules stay]] {level: unit}
#guard elRules.map (·.name) == ["el-int-e1", "el-int-e2", "el-int-e1-3", "el-int-e2-3", "el-int-e3",
    "el-int-i2", "el-int-i3", "el-ex", "el-ex-sub", "el-ex-bot"] &&
  listLengths smallG == [2, 3] && (elListRules smallG).isEmpty

end LeanRDF.Owl.Tests.EL
