import LeanRDFDecide

/-! The axioms of the theorems of `entailment-decision`, pinned. -/

namespace LeanRDF.Decide.Tests

open Cert

-- @tg: verifies:: [[openspec:entailment-decision#Lean saturation#Saturation theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Decide.saturate_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms saturate_sound
/-- info: 'LeanRDF.Decide.saturate_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms saturate_closed
/-- info: 'LeanRDF.Decide.saturate_fixpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms saturate_fixpoint
/-- info: 'LeanRDF.Decide.certifyQuery_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms certifyQuery_accepted
/-- info: 'LeanRDF.Decide.certifyClash_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms certifyClash_accepted
/-- info: 'LeanRDF.Decide.findInstance_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms findInstance_none

-- @tg: verifies:: [[openspec:entailment-decision#Decision soundness#Soundness theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Decide.decideEntailment_proven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decideEntailment_proven
/-- info: 'LeanRDF.Decide.decideEntailment_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decideEntailment_refuted
/-- info: 'LeanRDF.Decide.decideEntailment_inconsistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decideEntailment_inconsistent
/-- info: 'LeanRDF.Decide.decideEntailment_inconsistent_entails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decideEntailment_inconsistent_entails
/-- info: 'LeanRDF.Decide.dClashString_sound_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dClashString_sound_rdf
/-- info: 'LeanRDF.Decide.checkClash_sound_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkClash_sound_rdf

-- @tg: verifies:: [[openspec:entailment-decision#Decision completeness#Completeness theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Decide.decideEntailment_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decideEntailment_complete
/-- info: 'LeanRDF.Decide.entails_iff_proven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms entails_iff_proven
/-- info: 'LeanRDF.Decide.candidate_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms candidate_accepted
/-- info: 'LeanRDF.Decide.queryFails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms queryFails
/-- info: 'LeanRDF.Decide.checkCountermodel_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checkCountermodel_ok

-- @tg: verifies:: [[openspec:domain-rules#Deciding under domain rules#Decision theorems under domain rules are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Decide.decideUnderWithin_proven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decideUnderWithin_proven
/-- info: 'LeanRDF.Decide.decideUnderWithin_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decideUnderWithin_refuted
/-- info: 'LeanRDF.Decide.decideUnderWithin_inconsistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decideUnderWithin_inconsistent

end LeanRDF.Decide.Tests
