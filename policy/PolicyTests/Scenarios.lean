import LeanRDFPolicy

/-! Scenarios of `policy-decisions`, checked at build time on the pure functions. The
command-line scenarios run in `PolicyTestsMain`; the example's theorem is in
`PolicyTests.Example`. -/

namespace LeanRDF.Policy.Tests

open Cert Model Decide

private def exS (n : String) : String := "http://example.org/" ++ n
private def ex (n : String) : IRI := ⟨exS n⟩
private def exT (n : String) : Term := .iri (ex n)
private def ty : Term := .iri Vocab.rdf.type
private def ttl (src : String) : Graph := (Turtle.parse src).toOption.getD (Graph.ofList [])

private def prefixes : String := "
@prefix pol: <https://volland.github.io/rdf-lean/ns/policy#> .
@prefix ex: <http://example.org/> .
@prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
"

private def p1 : String := "
ex:p1 a pol:Permission ; pol:assignee ex:Staff ; pol:action ex:Read ; pol:target ex:DesignDoc ;
  pol:purpose pol:AnyPurpose .
"

private def cleared : String := "
ex:Cleared a pol:ValueClass ; pol:onProperty ex:clearance ; pol:operator pol:ge ; pol:value 3 .
"

/-- The objects of `s p` in a graph. -/
private def objects (g : Graph) (s : Term) (p : IRI) : List Term :=
  (g.toList.filter fun t => t.s == s && t.p == .iri p).map (·.o)

/-- The subjects typed with a class. -/
private def typed (g : Graph) (c : IRI) : List Term :=
  (g.toList.filter fun t => t.p == ty && t.o == .iri c).map (·.s)

-- @tg: verifies:: [[openspec:policy-decisions#Policy vocabulary#A permission in the vocabulary]] {level: unit}
#guard
  let g := ttl (prefixes ++ p1)
  typed g Permission == [exT "p1"] && typed g Prohibition == [] &&
    objects g (exT "p1") assignee == [exT "Staff"] && objects g (exT "p1") action == [exT "Read"] &&
    objects g (exT "p1") target == [exT "DesignDoc"] &&
    objects g (exT "p1") purpose == [.iri AnyPurpose]

-- @tg: verifies:: [[openspec:policy-decisions#Value class vocabulary#A value class in the vocabulary]] {level: unit}
#guard
  valueClasses (ttl (prefixes ++ cleared)) ==
    [{ cls := ex "Cleared", prop := ex "clearance", op := .ge,
       value := .typed "3" ⟨"http://www.w3.org/2001/XMLSchema#integer"⟩ }]

/-! ## Decision graphs and value facts -/

private def ada : Request := ⟨ex "ada", ex "read", ex "spec42", ex "review"⟩

private def hierarchy : String := "
ex:ada a ex:Lecturer . ex:Lecturer rdfs:subClassOf ex:Staff .
ex:read a ex:Read . ex:spec42 a ex:DesignDoc .
"

-- @tg: verifies:: [[openspec:policy-decisions#Requests and decision graphs#The decision graph types the purpose]] {level: unit}
#guard (decisionGraph (ttl (prefixes ++ p1)) (ttl (prefixes ++ hierarchy)) ada).toList.contains
  ⟨exT "review", ty, .iri AnyPurpose⟩

/-- The value facts of `ex:Cleared` over some data. -/
private def clearedIn (data : String) : List Term :=
  typed (decisionGraph (ttl (prefixes ++ cleared)) (ttl (prefixes ++ data)) ada) (ex "Cleared")

-- @tg: verifies:: [[openspec:policy-decisions#Value constraints#A clearance level makes an agent cleared]] {level: unit}
#guard clearedIn "ex:bob ex:clearance 4 . ex:ada ex:clearance 2 ." == [exT "bob"]

-- @tg: verifies:: [[openspec:policy-decisions#Value constraints#Numbers compare by value]] {level: unit}
#guard
  let g := decisionGraph (ttl (prefixes ++
      "ex:Adult pol:onProperty ex:age ; pol:operator pol:ge ; pol:value 18 .")) (ttl (prefixes ++
      "ex:cy ex:age \"18.0\"^^xsd:decimal . ex:dee ex:age 17.5 .")) ada
  typed g (ex "Adult") == [exT "cy"]

-- @tg: verifies:: [[openspec:policy-decisions#Value constraints#A dateTime constraint]] {level: unit}
#guard
  let g := decisionGraph (ttl (prefixes ++
      "ex:Valid pol:onProperty ex:validUntil ; pol:operator pol:gt ; pol:value \"2026-12-01T00:00:00Z\"^^xsd:dateTime .")) (ttl (prefixes ++
      "ex:key1 ex:validUntil \"2027-01-01T00:00:00Z\"^^xsd:dateTime . ex:key2 ex:validUntil \"2026-06-01T00:00:00Z\"^^xsd:dateTime .")) ada
  typed g (ex "Valid") == [exT "key1"]

-- @tg: verifies:: [[openspec:policy-decisions#Value constraints#A literal without a value is never compared]] {level: unit}
#guard clearedIn "ex:dan ex:clearance \"high\"^^xsd:integer ." == []

/-! ## Patterns and decisions, with the evidence `leanrdf-decide` finds -/

private def G₁ : Graph := decisionGraph (ttl (prefixes ++ p1)) (ttl (prefixes ++ hierarchy)) ada

/-- The certificate the decision procedure finds for a pattern, if it proves it. -/
private def certFor (G q : Graph) : Option Certificate :=
  match decideEntailment .rdfs G q with
  | .proven c => some c
  | _ => none

/-- The countermodel the decision procedure finds for a pattern, if it refutes it. -/
private def modelFor (G q : Graph) : Option Countermodel :=
  match decideEntailment .rdfs G q with
  | .refuted P => some ⟨.rdfs, P, none, []⟩
  | _ => none

-- @tg: verifies:: [[openspec:policy-decisions#Match patterns#A permission applies through a class hierarchy]] {level: unit}
#guard match certFor G₁ (pattern .permission ada) with
  | some c => (checkQuery RDFS.rdfsRules G₁ (pattern .permission ada) c).toBool
  | none => false

-- @tg: verifies:: [[openspec:policy-decisions#Decision function#Permit with a countermodel]] {level: unit}
#guard
  let ev : Evidence := { permit := certFor G₁ (pattern .permission ada),
                         absence := modelFor G₁ (pattern .prohibition ada) }
  decideOn G₁ ada ev == .permit

private def contractor : String := "
ex:n1 a pol:Prohibition ; pol:assignee ex:Contractor ; pol:action ex:Read ; pol:target ex:DesignDoc ;
  pol:purpose pol:AnyPurpose .
"

private def G₂ : Graph := decisionGraph (ttl (prefixes ++ p1 ++ contractor))
  (ttl (prefixes ++ hierarchy ++ "ex:ada a ex:Contractor .")) ada

-- @tg: verifies:: [[openspec:policy-decisions#Decision function#Prohibition overrides permission]] {level: unit}
#guard
  let ev : Evidence := { permit := certFor G₂ (pattern .permission ada),
                         deny := certFor G₂ (pattern .prohibition ada) }
  ev.permit.isSome && ev.deny.isSome && decideOn G₂ ada ev == .deny

-- @tg: verifies:: [[openspec:policy-decisions#Decision function#Missing absence evidence is not a permit]] {level: unit}
#guard
  let ev : Evidence := { permit := certFor G₁ (pattern .permission ada) }
  decideOn G₁ ada ev == .notDecided [.missing "countermodel for the prohibition pattern"]

-- @tg: verifies:: [[openspec:policy-decisions#Evidence envelopes#Evidence for another graph is rejected]] {level: unit}
#guard
  let other := ttl (prefixes ++ p1 ++ hierarchy)
  match certFor G₁ (pattern .permission ada) with
  | none => false
  | some c =>
    match Envelope.build other (pattern .permission ada) "rdfs" RDFS.rdfsRules "rdfs"
        "checkQuery_sound" "test" with
    | .error _ => false
    | .ok e =>
      let ev : Evidence := { permit := some { c with version := 2, envelope := some e },
                             absence := modelFor G₁ (pattern .prohibition ada) }
      decideOn G₁ ada ev == .notDecided [.rejected "certificate for the permission pattern" "envelope: graph digest mismatch"]

end LeanRDF.Policy.Tests
