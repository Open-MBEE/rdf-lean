import LeanRDFShacl

/-! The validator theorems use only Lean's standard axioms. -/

-- @tg: verifies:: [[openspec:shacl-core#Proven validator#Correctness theorems]] {level: unit}
/-- info: 'LeanRDF.Shacl.validate_conforms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Shacl.validate_conforms

/-- info: 'LeanRDF.Shacl.validate_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Shacl.validate_sound

/-- info: 'LeanRDF.Shacl.valueNodes_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Shacl.valueNodes_iff

/-- info: 'LeanRDF.Shacl.results_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Shacl.results_nil

/-! The recursive semantics, its agreement with the tree semantics, and the schema validator. -/

-- @tg: verifies:: [[openspec:shacl-core#Agreement with the tree semantics#Agreement theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Shacl.violOp_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Shacl.violOp_mono

/-- info: 'LeanRDF.Shacl.violOp_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Shacl.violOp_anti

/-- info: 'LeanRDF.Shacl.typing_ofShapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Shacl.typing_ofShapes

/-- info: 'LeanRDF.Shacl.schemaConforms_ofShapes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Shacl.schemaConforms_ofShapes

/-- info: 'LeanRDF.Shacl.typing_total_of_stratified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Shacl.typing_total_of_stratified

/-- info: 'LeanRDF.Shacl.typing_stratified_greatest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Shacl.typing_stratified_greatest

/-- info: 'LeanRDF.Shacl.typing_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Shacl.typing_supported

-- @tg: verifies:: [[openspec:shacl-core#Proven schema validator#Schema validator theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Shacl.typingB_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Shacl.typingB_eq

/-- info: 'LeanRDF.Shacl.validateSchema_conforms' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Shacl.validateSchema_conforms

/-- info: 'LeanRDF.Shacl.validateSchema_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Shacl.validateSchema_sound

/-- info: 'LeanRDF.Shacl.validateSchema_undetermined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Shacl.validateSchema_undetermined
