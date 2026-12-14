import LeanRDFPolicy.Value

/-!
# Requests and decision graphs

A request is an agent, an action, a target and a purpose, each an IRI. Its decision graph is
`B ∪ valueFacts B`, where `B` is the policy base, the data and `purpose rdf:type pol:AnyPurpose`.
Every decision is about this graph. The data may not mention a `pol:` IRI (`polMentions`), so
rules and value classes come from the validated policy base only.
-/

namespace LeanRDF.Policy

-- @tg: implements:: [[openspec:policy-decisions#Requests and decision graphs]]
/-- A tool call to decide. -/
structure Request where
  agent : IRI
  action : IRI
  target : IRI
  purpose : IRI
  deriving DecidableEq, Repr, Inhabited

/-- `purpose rdf:type pol:AnyPurpose`. -/
def Request.purposeTriple (R : Request) : Triple :=
  ⟨.iri R.purpose, .iri Vocab.rdf.type, .iri AnyPurpose⟩

/-- The policy base, the data and the purpose triple. -/
def baseGraph (policies data : Graph) (R : Request) : Graph :=
  policies ∪ data ∪ Graph.ofList [R.purposeTriple]

/-- The decision graph of a request: the base graph and its value facts. -/
def decisionGraph (policies data : Graph) (R : Request) : Graph :=
  let b := baseGraph policies data R
  b ∪ Graph.ofList (valueFacts b)

theorem purpose_mem_decisionGraph (policies data : Graph) (R : Request) :
    R.purposeTriple ∈ decisionGraph policies data R := by
  simp [decisionGraph, baseGraph]

theorem mem_decisionGraph {policies data : Graph} {R : Request} {t : Triple} :
    t ∈ decisionGraph policies data R ↔
      t ∈ policies ∨ t ∈ data ∨ t = R.purposeTriple ∨ t ∈ valueFacts (baseGraph policies data R) := by
  simp only [decisionGraph, baseGraph, Graph.mem_union, Graph.mem_ofList, List.mem_singleton]
  constructor
  · rintro ((((h | h) | h)) | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h))
  · rintro (h | h | h | h)
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr h

/-- The triples of the data that mention a policy IRI. -/
def polMentions (data : Graph) : List Triple :=
  data.toList.filter fun t => mentionsPol t.s || mentionsPol t.p || mentionsPol t.o

end LeanRDF.Policy
