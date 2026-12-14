import LeanRDFDecide

/-! Scenarios of `entailment-decision`, checked at build time. The command-line scenarios, the
recorded Elpi closure and the cycle run in `DecideTestsMain`. -/

namespace LeanRDF.Decide.Tests

open Cert Model

def nt (src : String) : Graph := (NTriples.parse src).toOption.getD (Graph.ofList [])

def ex (s : String) : Term := .iri ⟨"http://example.org/" ++ s⟩

/-- The pet ontology of `elpi/examples/pets.nt`. -/
def pets : Graph := nt "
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
"

def tomDog : Graph := nt "<http://example.org/tom> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/Dog> .\n"
def tomAnimal : Graph := nt "<http://example.org/tom> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/Animal> .\n"
def someAnimal : Graph := nt "_:x <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/Animal> .\n"
def petAnimal : Graph := nt "<http://example.org/bob> <http://example.org/hasPet> _:x .\n_:x <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/Animal> .\n"

def isProven : Outcome → Bool | .proven _ => true | _ => false
def isRefuted : Outcome → Bool | .refuted _ => true | _ => false
def clashRule? : Outcome → Option String | .inconsistent c => c.clash.map (·.rule) | _ => none

/-! ## Lean saturation -/

-- @tg: verifies:: [[openspec:entailment-decision#Lean saturation#The pet ontology saturates]] {level: unit, note: "the recorded Elpi closure is compared in DecideTestsMain"}
#guard (saturate RDFS.rdfsRules pets).concl.contains ⟨ex "tom", .iri Vocab.rdf.type, ex "Animal"⟩

/-! ## Certificates from the closure -/

def petTrace : Trace := saturate RDFS.rdfsRules pets

-- @tg: verifies:: [[openspec:entailment-decision#Certificates from the closure#A built certificate is accepted]] {level: unit}
#guard match findInstance petTrace.concl someAnimal with
  | some σ =>
    let c := certifyQueryP RDFS.rdfsRules pets petTrace someAnimal σ
    (checkQuery RDFS.rdfsRules pets someAnimal c).toBool &&
      c.mapping.any fun (b, t) => b.label == "x" &&
        petTrace.concl.contains ⟨t, .iri Vocab.rdf.type, ex "Animal"⟩
  | none => false

-- @tg: verifies:: [[openspec:entailment-decision#Certificates from the closure#No instance means none exists]] {level: unit}
example : ¬ ∃ μ, ∀ t ∈ tomDog, t.instantiate μ ∈ petTrace.concl :=
  -- native: parsed-data
  findInstance_none (by native_decide)

/-! ## Decision function -/

-- @tg: verifies:: [[openspec:entailment-decision#Decision function#A missing type is refuted]] {level: unit}
#guard match decideRDFS pets tomDog with
  | .refuted P => (checkCountermodel .rdfs pets tomDog P (P.searchSize tomDog)).toBool
  | _ => false

-- @tg: verifies:: [[openspec:entailment-decision#Decision function#A derived type is proven]] {level: unit}
#guard match decideRDFS pets tomAnimal with
  | .proven c => (checkQuery RDFS.rdfsRules pets tomAnimal c).toBool
  | _ => false

def badFFFF : Graph := Graph.ofList [⟨ex "a", ex "p", .lit (.typed "￿" Vocab.xsd.string)⟩]
def badNul : Graph := Graph.ofList [⟨ex "a", ex "p", .lit (.typed "a\u0000b" Vocab.xsd.string)⟩]

-- @tg: verifies:: [[openspec:entailment-decision#Decision function#An ill-typed string is inconsistent]] {level: unit}
#guard clashRule? (decideRDFS badFFFF tomDog) == some "d-clash-string"

-- @tg: verifies:: [[openspec:entailment-decision#Decision function#An ill-typed string is inconsistent under RDF]] {level: unit}
#guard match decideEntailment .rdf badNul tomDog with
  | .inconsistent c => c.clash.map (·.rule) == some "d-clash-string" &&
      (checkClash RDFS.rdfRules rdfsClashRules badNul c).toBool
  | _ => false

def memberSub : Graph := nt "<http://www.w3.org/2000/01/rdf-schema#member> <http://www.w3.org/2000/01/rdf-schema#subPropertyOf> <http://example.org/p> .\n"
def abP : Graph := nt "_:a <http://example.org/p> _:b .\n"

-- @tg: verifies:: [[openspec:entailment-decision#Decision function#Seeds keep the container sort empty]] {level: unit}
#guard match decideRDFS memberSub abP with
  | .refuted P => P.ext.all fun (p, _, _) => p != P.defaultCmp
  | _ => false

/-! ## Decision soundness -/

-- @tg: verifies:: [[openspec:entailment-decision#Decision soundness#A refutation is a theorem about the example]] {level: unit}
theorem pets_not_tomDog : ¬ pets.RDFSEntails tomDog := by
  -- native: parsed-data
  have h : isRefuted (decideEntailment .rdfs pets tomDog) = true := by native_decide
  revert h
  cases hd : decideEntailment .rdfs pets tomDog <;> simp [isRefuted]
  exact decideEntailment_refuted hd

/-! ## Decidable fragment -/

def reif : Graph := nt "<http://example.org/r> <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> <<( <http://example.org/s> <http://example.org/p> <http://example.org/o> )>> .\n"
def langB : Graph := nt "_:b <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://www.w3.org/1999/02/22-rdf-syntax-ns#langString> .\n"

def failsOn (r : CRegime) (g q : Graph) (d : String) : Bool :=
  (fragmentFailure r g q).any (·.startsWith (d ++ ":"))

-- @tg: verifies:: [[openspec:entailment-decision#Decidable fragment#A triple term leaves the fragment]] {level: unit}
#guard !fragment? .rdfs reif (Graph.ofList []) && failsOn .rdfs reif (Graph.ofList []) "D2"

-- @tg: verifies:: [[openspec:entailment-decision#Decidable fragment#An unanchored blank node leaves the fragment]] {level: unit}
#guard !fragment? .rdfs (Graph.ofList []) langB && failsOn .rdfs (Graph.ofList []) langB "D9"

-- @tg: verifies:: [[openspec:entailment-decision#Decidable fragment#An ill-typed string leaves the simple fragment]] {level: unit}
#guard failsOn .simple badNul tomDog "D10" && !failsOn .rdf badNul tomDog "D10"

-- @tg: verifies:: [[openspec:entailment-decision#Decidable fragment#The pet ontology is in the fragment]] {level: unit}
#guard fragment? .rdfs pets petAnimal

-- @tg: verifies:: [[openspec:entailment-decision#Decidable fragment#Outside the fragment the procedure still runs]] {level: unit}
#guard failsOn .rdfs pets someAnimal "D9" && isProven (decideRDFS pets someAnimal)

end LeanRDF.Decide.Tests
