import LeanRDFGate

/-! The admission theorems are axiom-clean: they use only `propext`, `Quot.sound` and
`Classical.choice`. `#guard_msgs` fails the build when their axioms change. -/

-- @tg: verifies:: [[openspec:write-gate#Admission soundness#Admission theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Gate.admit_conforms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Gate.admit_conforms

/-- info: 'LeanRDF.Gate.admit_derived' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Gate.admit_derived

/-- info: 'LeanRDF.Gate.admit_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Gate.admit_consistent

/-- info: 'LeanRDF.Gate.reject_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Gate.reject_sound

/-- info: 'LeanRDF.Gate.checkModel_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Gate.checkModel_sound

/-- info: 'LeanRDF.Gate.admit_conforms_shapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Gate.admit_conforms_shapes

/-- info: 'LeanRDF.Gate.violationR_ofShapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Gate.violationR_ofShapes
