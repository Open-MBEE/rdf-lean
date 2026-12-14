import OwlTests.Model
import OwlTests.FullModel

/-! The OWL theorems use only Lean's standard axioms. -/

-- @tg: verifies:: [[openspec:owl-rl#OWL conditions#sameAs is identity]] {level: unit}
/-- info: 'LeanRDF.Owl.sameAs_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanRDF.Owl.sameAs_iff

-- @tg: verifies:: [[openspec:owl-rl#OWL soundness#Soundness theorem]] {level: unit}
/-- info: 'LeanRDF.Owl.owlRules_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Owl.owlRules_sound

/-- info: 'LeanRDF.Derives.owl_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Derives.owl_sound

/-- info: 'LeanRDF.Owl.Tests.Model.inverse_not_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Owl.Tests.Model.inverse_not_equivalent

/-- info: 'LeanRDF.Owl.Tests.Model.type_not_sameAs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Owl.Tests.Model.type_not_sameAs

-- @tg: verifies:: [[openspec:owl-el#EL soundness#Soundness theorem]] {level: unit}
/-- info: 'LeanRDF.Owl.elRules_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Owl.elRules_sound

/-- info: 'LeanRDF.Derives.el_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Derives.el_sound

-- @tg: verifies:: [[openspec:owl-rl#Full conditions imply the rule conditions#Full-condition theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Owl.OWLCondsFull.toOWLConds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Owl.OWLCondsFull.toOWLConds

/-- info: 'LeanRDF.DInterp.IsOWLFull.toIsOWL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.DInterp.IsOWLFull.toIsOWL

/-- info: 'LeanRDF.Graph.OWLEntails.toFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Graph.OWLEntails.toFull

/-- info: 'LeanRDF.Owl.Tests.FullModel.fullModel_isOWLFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Owl.Tests.FullModel.fullModel_isOWLFull

/-- info: 'LeanRDF.Owl.Tests.FullModel.fullModel_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Owl.Tests.FullModel.fullModel_sample

/-- info: 'LeanRDF.Owl.Tests.FullModel.not_full_entails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Owl.Tests.FullModel.not_full_entails

-- @tg: verifies:: [[openspec:owl-rl#List rule soundness#List theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.ListTemplate.instance_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.ListTemplate.instance_sound

/-- info: 'LeanRDF.ListClashTemplate.instance_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.ListClashTemplate.instance_sound

/-- info: 'LeanRDF.Owl.listRules_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Owl.listRules_sound

/-- info: 'LeanRDF.Owl.elListRules_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Owl.elListRules_sound

/-- info: 'LeanRDF.Owl.listClashRules_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Owl.listClashRules_sound

/-- info: 'LeanRDF.Derives.owlFor_sound_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Derives.owlFor_sound_graph

/-- info: 'LeanRDF.Derives.elFor_sound_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Derives.elFor_sound_graph

/-- info: 'LeanRDF.Cert.checkClash_sound_owlFor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.checkClash_sound_owlFor

/-- info: 'LeanRDF.Cert.checkClash_sound_elFor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.checkClash_sound_elFor
