import LeanRDFShacl

/-! Scenarios of recursive shapes: schemas read with `readSchema`, the polarity of shape
references and `stratify?`, the typing of `Fixpoint.lean` computed by `typingB` (equal to
`Typing` by `typingB_eq`), and `validateSchema`'s report. -/

namespace LeanRDF.Shacl.Tests.Recursion

open LeanRDF Shacl Vocab

private def pre : String :=
  "@prefix ex: <http://example.org/> .\n@prefix sh: <http://www.w3.org/ns/shacl#> .\n" ++
  "@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .\n"

private def ttl (src : String) : Graph := ((Turtle.parse (pre ++ src)).toOption).getD (Graph.ofList [])

private def ex (n : String) : Term := .iri ⟨"http://example.org/" ++ n⟩

private def schemaOf (g : Graph) : Schema := (readSchema g).toOption.getD ⟨#[]⟩

/-- The index of the shape with node `n`. -/
private def idxOf (σ : Schema) (n : Term) : Nat := (σ.shapes.toList.findIdx? (·.id == n)).getD σ.size

/-- The typing of `x` against the shape with node `n`. -/
private def typingAt (g : Graph) (σ : Schema) (x n : Term) : Truth3 := typingB g σ x (idxOf σ n)

/-! ## Shape schemas -/

private def mutualRefs : Graph := ttl "ex:S a sh:NodeShape ; sh:targetNode ex:a ; sh:node ex:T .
  ex:T sh:node ex:S ."

-- @tg: verifies:: [[openspec:shacl-core#Shape schemas#A self-referencing shape is read]] {level: unit}
#guard let σ := schemaOf mutualRefs
  σ.size == 2 &&
  (match (σ.get 0).comps, (σ.get 1).comps with
    | [.node j], [.node k] => j == 1 && k == 0
    | _, _ => false) &&
  (σ.get 0).id == ex "S" && (σ.get 1).id == ex "T"

-- @tg: verifies:: [[openspec:shacl-core#Shape schemas#An ill-formed shape is still an error]] {level: unit}
#guard match readSchema (ttl "ex:S sh:targetNode ex:a ; sh:minCount \"two\" .") with
  | .error e => (e.splitOn "two").length > 1
  | .ok _ => false

/-! ## Polarity -/

-- @tg: verifies:: [[openspec:shacl-core#Shape reference polarity#Positive recursion is stratified]] {level: unit}
#guard (schemaOf (ttl "ex:PersonShape a sh:NodeShape ; sh:targetNode ex:a ;
    sh:property [ sh:path ex:knows ; sh:node ex:PersonShape ] .")).stratify?.isSome

-- @tg: verifies:: [[openspec:shacl-core#Shape reference polarity#Recursion through negation is not stratified]] {level: unit}
#guard (schemaOf (ttl "ex:S sh:targetNode ex:a ; sh:not ex:S .")).stratify?.isNone

private def qualified : Schema := schemaOf (ttl "ex:S sh:targetNode ex:a ;
  sh:property [ sh:path ex:p ; sh:qualifiedValueShapesDisjoint true ;
                sh:qualifiedValueShape ex:Q ; sh:qualifiedMaxCount 1 ] ;
  sh:property [ sh:path ex:p ; sh:qualifiedValueShapesDisjoint true ;
                sh:qualifiedValueShape ex:S ; sh:qualifiedMinCount 0 ] .
  ex:Q sh:datatype rdfs:Literal .")

-- @tg: verifies:: [[openspec:shacl-core#Shape reference polarity#Siblings under a qualified maximum are positive]] {level: unit}
#guard let σ := qualified
  let s := idxOf σ (ex "S")
  let q := idxOf σ (ex "Q")
  let refs := σ.refs
  let toS := refs.filter (·.2.1 == s)
  let toQ := refs.filter (·.2.1 == q)
  -- `ex:S` → its two property shapes, and each property shape → `ex:S`
  toS.length == 2 && toS.all (fun (_, _, p) => p == .pos) &&
  toQ.length == 2 && toQ.all (fun (_, _, p) => p == .neg) &&
  σ.stratify?.isSome

-- @tg: verifies:: [[openspec:shacl-core#Shape reference polarity#Recursion through xone is not stratified]] {level: unit}
#guard let σ := schemaOf (ttl "ex:S sh:targetNode ex:a ; sh:xone ( ex:S ex:T ) .
    ex:T sh:datatype rdfs:Literal .")
  let s := idxOf σ (ex "S")
  -- one mixed edge, which `PosEdge` and `NegEdge` both read
  (σ.refs.filter (fun (i, j, _) => i == s && j == s)).map (·.2.2) == [.mixed] &&
  σ.stratify?.isNone

/-- A mixed edge is both a positive and a negative edge. -/
example (σ : Schema) (i j : Nat) (h : (i, j, Polarity.mixed) ∈ σ.refs) :
    σ.PosEdge i j ∧ σ.NegEdge i j := ⟨.inr h, .inr h⟩

/-! ## The typing -/

private def cycleShapes : Graph := ttl "ex:PersonShape a sh:NodeShape ; sh:targetNode ex:a ;
  sh:property [ sh:path ex:name ; sh:minCount 1 ] ;
  sh:property [ sh:path ex:knows ; sh:node ex:PersonShape ] ."

private def cycle : Graph := ttl "ex:a ex:knows ex:b . ex:b ex:knows ex:a .
  ex:a ex:name \"A\" . ex:b ex:name \"B\" ."

private def brokenCycle : Graph := ttl "ex:a ex:knows ex:b . ex:b ex:knows ex:a .
  ex:a ex:name \"A\" ."

-- @tg: verifies:: [[openspec:shacl-core#Recursive shape semantics#Positive cycles conform]] {level: unit}
#guard let σ := schemaOf cycleShapes
  typingAt cycle σ (ex "a") (ex "PersonShape") == .conforms &&
  typingAt cycle σ (ex "b") (ex "PersonShape") == .conforms

-- @tg: verifies:: [[openspec:shacl-core#Recursive shape semantics#A violation propagates along a cycle]] {level: unit}
#guard let σ := schemaOf cycleShapes
  typingAt brokenCycle σ (ex "b") (ex "PersonShape") == .violates &&
  typingAt brokenCycle σ (ex "a") (ex "PersonShape") == .violates

private def selfNot : Graph := ttl "ex:S sh:targetNode ex:a ; sh:not ex:S ."

-- @tg: verifies:: [[openspec:shacl-core#Recursive shape semantics#Self-negation is undetermined]] {level: unit}
#guard typingAt (ttl "ex:a ex:p ex:b .") (schemaOf selfNot) (ex "a") (ex "S") == .undetermined

private def stratified : Graph := ttl "ex:S1 sh:node ex:S1 .
  ex:S2 sh:targetNode ex:x ; sh:not ex:S1 ."

-- @tg: verifies:: [[openspec:shacl-core#Recursive shape semantics#Maximal typing under stratified negation]] {level: unit}
#guard let g := ttl "ex:x ex:p ex:y ."
  let σ := schemaOf stratified
  typingAt g σ (ex "x") (ex "S1") == .conforms && typingAt g σ (ex "x") (ex "S2") == .violates

/-! ## The schema validator -/

-- @tg: verifies:: [[openspec:shacl-core#Proven schema validator#A recursive violation is reported at the focus node]] {level: unit}
#guard let rep := validateSchema brokenCycle (schemaOf cycleShapes)
  !rep.conforms && rep.undetermined.isEmpty &&
  match rep.results with
    | [r] => r.component == cc "Node" && r.focus == ex "a" &&
      r.path == some (.pred ⟨"http://example.org/knows"⟩) && r.value == some (ex "b")
    | _ => false

-- @tg: verifies:: [[openspec:shacl-core#Proven schema validator#The theorem is obtained for a recursive example]] {level: unit}
/-- The positive cycle conforms to its recursive schema, as a theorem. -/
theorem cycle_conforms : SchemaConforms cycle (schemaOf cycleShapes) :=
  -- native: hash-index
  (validateSchema_conforms _ _).1 (by native_decide)

/-- The broken cycle does not conform, as a theorem. -/
theorem brokenCycle_not_conforms : ¬ SchemaConforms brokenCycle (schemaOf cycleShapes) := fun h =>
  -- native: hash-index
  absurd ((validateSchema_conforms _ _).2 h) (by native_decide)

end LeanRDF.Shacl.Tests.Recursion
