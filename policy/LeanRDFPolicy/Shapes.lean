import LeanRDFShacl
import LeanRDFPolicy.Value

/-!
# Well-formed policies

The policy shapes (`policy/policy-shapes.ttl`, compiled in): every rule has exactly one IRI for
each of `pol:assignee`, `pol:action`, `pol:target` and `pol:purpose`; every value class has
exactly one IRI `pol:onProperty`, one of the six operators and one literal `pol:value`; and no
`pol:` property is the subject or the object of `rdfs:subPropertyOf`. A policy base is checked
with the proven validator `validate` before every decision; `checkPolicies` also requires every
constant of a value class to have a value in a recognized datatype.
-/

namespace LeanRDF.Policy

open Shacl

/-- The Turtle text of the policy shapes. -/
def shapesText : String := include_str "../policy-shapes.ttl"

-- @tg: implements:: [[openspec:policy-decisions#Well-formed policies]]
-- @tg: implements:: [[openspec:policy-decisions#Well-formed value classes]]
/-- The policy shapes. -/
def policyShapes : Except String (List Shape) := do
  let g ← match Turtle.parse shapesText with
    | .ok g => pure g
    | .error e => throw s!"policy shapes: {e}"
  readShapes g

/-- Why a policy base is not well-formed: the SHACL report when it does not conform, or the value
classes whose constant has no value. -/
inductive PolicyError where
  | shapes (msg : String)
  | report (r : Shacl.Report)
  | valueless (vcs : List ValueClass)

/-- Validate a policy base. -/
def checkPolicies (policies : Graph) : Except PolicyError Unit := do
  let shapes ← match policyShapes with
    | .ok s => pure s
    | .error e => throw (.shapes e)
  let r := validate policies shapes
  unless r.conforms do throw (.report r)
  match valuelessConstants policies with
  | [] => pure ()
  | vcs => throw (.valueless vcs)

/-- A policy base that passes `checkPolicies` conforms to the policy shapes. -/
theorem checkPolicies_conforms {policies : Graph} (h : checkPolicies policies = .ok ()) :
    ∃ S, policyShapes = .ok S ∧ DataConforms policies S := by
  unfold checkPolicies at h
  cases hs : policyShapes with
  | error e => simp only [hs, bind, Except.bind] at h; cases h
  | ok S =>
    refine ⟨S, rfl, (validate_conforms policies S).1 ?_⟩
    cases hc : (validate policies S).conforms
    · simp [hs, bind, Except.bind, pure, Except.pure, hc] at h
    · rfl

end LeanRDF.Policy
