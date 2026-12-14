import LeanRDF

/-!
# The policy vocabulary

`pol:` = `https://volland.github.io/rdf-lean/ns/policy#`. A rule is a `pol:Permission` or a
`pol:Prohibition` with one class for each of `pol:assignee`, `pol:action`, `pol:target` and
`pol:purpose`; `pol:AnyPurpose` is the class of every purpose. A value class
(`pol:onProperty`, `pol:operator`, `pol:value`) is the class of the subjects of an attribute
whose value compares with a constant, by one of the six operators of `CmpOp`. The Turtle
declaration is `policy/vocab.ttl`.
-/

namespace LeanRDF.Policy

/-- The namespace of the policy vocabulary. -/
def ns : String := "https://volland.github.io/rdf-lean/ns/policy#"

/-- The IRI of a local name in the policy namespace. -/
def pol (local_ : String) : IRI := ⟨ns ++ local_⟩

-- @tg: implements:: [[openspec:policy-decisions#Policy vocabulary]]
def Permission : IRI := pol "Permission"
def Prohibition : IRI := pol "Prohibition"
def assignee : IRI := pol "assignee"
def action : IRI := pol "action"
def target : IRI := pol "target"
def purpose : IRI := pol "purpose"
def AnyPurpose : IRI := pol "AnyPurpose"

-- @tg: implements:: [[openspec:policy-decisions#Value class vocabulary]]
def ValueClassIri : IRI := pol "ValueClass"
def onProperty : IRI := pol "onProperty"
def operator : IRI := pol "operator"
def value : IRI := pol "value"

/-- The operators, with the comparisons of `Guard.valueCompare` they name. -/
def operators : List (IRI × CmpOp) :=
  [(pol "lt", .lt), (pol "le", .le), (pol "eq", .eq), (pol "ne", .ne), (pol "ge", .ge),
   (pol "gt", .gt)]

/-- The comparison an operator IRI names. -/
def opOf? (i : IRI) : Option CmpOp := (operators.find? (·.1 == i)).map (·.2)

/-- The rule kinds. -/
inductive Kind where
  | permission | prohibition
  deriving DecidableEq, Repr, Inhabited

/-- The class of a rule kind. -/
def Kind.iri : Kind → IRI
  | .permission => Permission
  | .prohibition => Prohibition

def Kind.name : Kind → String
  | .permission => "permission"
  | .prohibition => "prohibition"

/-- An IRI of the policy namespace. -/
def isPolIri (i : IRI) : Bool := i.val.startsWith ns

/-- A term mentions a policy IRI, inside triple terms too. -/
def mentionsPol : Term → Bool
  | .iri i => isPolIri i
  | .triple s p o => mentionsPol s || mentionsPol p || mentionsPol o
  | _ => false

-- @tg: implements:: [[openspec:policy-decisions#ODRL mapping]] {note: "the table is in site/content/docs/policy.md; lake test checks it names these pairs"}
/-- Each `pol:` term with its ODRL 2.2 counterpart, as the mapping table in
`site/content/docs/policy.md` lists them. -/
def odrlMapping : List (String × String) :=
  [("pol:Permission", "odrl:Permission"), ("pol:Prohibition", "odrl:Prohibition"),
   ("pol:assignee", "odrl:assignee"), ("pol:action", "odrl:action"), ("pol:target", "odrl:target"),
   ("pol:purpose", "odrl:purpose"), ("pol:ValueClass", "odrl:Constraint")]

/-- The ODRL 2.2 features the vocabulary does not cover. -/
def odrlNotCovered : List String :=
  ["duties", "refinements", "logical constraints", "conflict strategies",
   "constraints other than purpose and the comparison of an asserted attribute"]

end LeanRDF.Policy
