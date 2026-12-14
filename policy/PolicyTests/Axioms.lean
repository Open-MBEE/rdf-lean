import LeanRDFPolicy

/-! The axioms of the theorems of `policy-decisions`, pinned: only `propext`, `Classical.choice`
and `Quot.sound`. `#guard_msgs` fails the build when they change. -/

namespace LeanRDF.Policy.Tests

-- @tg: verifies:: [[openspec:policy-decisions#Decision soundness#Decision theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Policy.decide_permit_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decide_permit_sound
/-- info: 'LeanRDF.Policy.decide_deny_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decide_deny_sound
/-- info: 'LeanRDF.Policy.permit_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms permit_consistent
/-- info: 'LeanRDF.Policy.decide_inconsistent_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decide_inconsistent_sound

-- @tg: verifies:: [[openspec:policy-decisions#Decisions within the fragment#The decision is total in the fragment]] {level: unit}
/-- info: 'LeanRDF.Policy.decideAuto_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decideAuto_total
/-- info: 'LeanRDF.Policy.allowed_iff_permit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms allowed_iff_permit

/-- info: 'LeanRDF.Policy.mem_valueFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mem_valueFacts
/-- info: 'LeanRDF.Policy.checkPolicies_conforms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkPolicies_conforms

-- The pruned query search: the checker stays equal to its specification.
/-- info: 'LeanRDF.Model.countermodelFailure_eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Model.countermodelFailure_eq_spec

-- @tg: verifies:: [[openspec:domain-rules#Policy decisions under domain rules#Decision theorems under domain rules are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Policy.decide_permit_sound_under' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decide_permit_sound_under
/-- info: 'LeanRDF.Policy.decide_deny_sound_under' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decide_deny_sound_under
/-- info: 'LeanRDF.Policy.permit_consistent_under' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms permit_consistent_under
/-- info: 'LeanRDF.Policy.decide_inconsistent_sound_under' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decide_inconsistent_sound_under

end LeanRDF.Policy.Tests
