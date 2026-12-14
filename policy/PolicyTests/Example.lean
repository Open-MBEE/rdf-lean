import LeanRDFPolicy

/-! The guard example of `examples/policy-guard/`, in Lean: its permit is a theorem, and its
requests are decided within the fragment of `leanrdf-decide`. -/

namespace LeanRDF.Policy.Tests

open Decide

/-- The example's policy base. -/
def examplePolicies : Graph :=
  (Turtle.parse (include_str "../../examples/policy-guard/policies.ttl")).toOption.getD (Graph.ofList [])

/-- The example's data. -/
def exampleData : Graph :=
  (NTriples.parse (include_str "../../examples/policy-guard/data.nt")).toOption.getD (Graph.ofList [])

private def ex (n : String) : IRI := ⟨"http://example.org/" ++ n⟩

/-- `ex:ada` reads `ex:spec42`. -/
def adaReadsSpec : Request := ⟨ex "ada", ex "read", ex "spec42", ex "review"⟩

/-- The decision graph of that request. -/
def exampleGraph : Graph := decisionGraph examplePolicies exampleData adaReadsSpec

-- @tg: verifies:: [[openspec:policy-decisions#Decision soundness#A permit is a theorem about the example]] {level: unit}
/-- The example's permit, checked with `native_decide` on the evidence the decision procedure
finds, is the theorem that `ex:ada` may read `ex:spec42`. -/
theorem example_allowed : Allowed exampleGraph adaReadsSpec :=
  -- native: hash-index
  decideOn_permit_sound (ev := findEvidence exampleGraph adaReadsSpec) (by native_decide)

/-- The requests of the recorded runs, and their outcomes. -/
def exampleRuns : List (Request × Decision) :=
  [(adaReadsSpec, .permit),
   (⟨ex "ada", ex "read", ex "payroll", ex "review"⟩, .deny),
   (⟨ex "ada", ex "write", ex "spec42", ex "review"⟩,
    .notDecided [.missing "certificate for the permission pattern"]),
   (⟨ex "bob", ex "read", ex "q3", ex "audit"⟩, .permit)]

-- @tg: verifies:: [[openspec:policy-decisions#Evidence from the decision procedure#The example's requests are decided]] {level: unit}
#guard exampleRuns.all fun (R, d) =>
  let G := decisionGraph examplePolicies exampleData R
  fragment? .rdfs G (pattern .permission R) && fragment? .rdfs G (pattern .prohibition R) &&
    decideAuto G R == d

end LeanRDF.Policy.Tests
