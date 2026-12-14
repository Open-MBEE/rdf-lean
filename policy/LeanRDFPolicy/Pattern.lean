import LeanRDFPolicy.Request

/-!
# Match patterns

For a rule kind `K` and a request `(a, x, t, u)`, the match pattern is the query graph

```
_:r rdf:type K .
_:r pol:assignee _:ca .  a rdf:type _:ca .
_:r pol:action   _:cx .  x rdf:type _:cx .
_:r pol:target   _:ct .  t rdf:type _:ct .
_:r pol:purpose  _:cu .  u rdf:type _:cu .
```

A rule of kind `K` applies when the decision graph RDFS-entails it (`Applies`); a request is
`Allowed` when a permission applies and no prohibition does.
-/

namespace LeanRDF.Policy

private def bn (l : String) : Term := .bnode ⟨l⟩

private def ty : Term := .iri Vocab.rdf.type

/-- The nine triples of the match pattern. -/
def patternTriples (K : Kind) (R : Request) : List Triple :=
  [⟨bn "r", ty, .iri K.iri⟩,
   ⟨bn "r", .iri assignee, bn "ca"⟩, ⟨.iri R.agent, ty, bn "ca"⟩,
   ⟨bn "r", .iri action, bn "cx"⟩, ⟨.iri R.action, ty, bn "cx"⟩,
   ⟨bn "r", .iri target, bn "ct"⟩, ⟨.iri R.target, ty, bn "ct"⟩,
   ⟨bn "r", .iri purpose, bn "cu"⟩, ⟨.iri R.purpose, ty, bn "cu"⟩]

-- @tg: implements:: [[openspec:policy-decisions#Match patterns]]
/-- The match pattern of a rule kind for a request. -/
def pattern (K : Kind) (R : Request) : Graph := Graph.ofList (patternTriples K R)

/-- A rule of kind `K` applies to the request: the decision graph RDFS-entails its pattern. -/
def Applies (G : Graph) (K : Kind) (R : Request) : Prop := G.RDFSEntails (pattern K R)

/-- The request is allowed: a permission applies and no prohibition does. -/
def Allowed (G : Graph) (R : Request) : Prop :=
  Applies G .permission R ∧ ¬ Applies G .prohibition R

end LeanRDF.Policy
