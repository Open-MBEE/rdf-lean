import LeanRDF

/-! The checker's soundness theorems are axiom-clean. -/

-- @tg: verifies:: [[openspec:certificates#Checker soundness#Checker theorems are axiom-clean]] {level: unit}
-- @tg: verifies:: [[openspec:kernel-check#Kernel checker soundness#The existing theorems are unchanged]] {level: unit}
/-- info: 'LeanRDF.Cert.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.check_sound

/-- info: 'LeanRDF.Cert.checkQuery_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.checkQuery_sound

/-! The regime theorems of RDF 1.2 (`add-rdf12-semantics`). -/

-- @tg: verifies:: [[openspec:certificates#Checker soundness#Regime certificates give their entailment]] {level: unit}
/-- info: 'LeanRDF.Cert.checkQuery_sound_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.checkQuery_sound_rdf

/-- info: 'LeanRDF.Cert.checkQuery_sound_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.checkQuery_sound_simple

/-- info: 'LeanRDF.rdfRules_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.rdfRules_sound

/-! The kernel checker (`shrink-trusted-base`): refinement and soundness. -/

-- @tg: verifies:: [[openspec:kernel-check#Kernel checker refines the checker#Refinement theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Cert.checkK_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.checkK_ok

/-- info: 'LeanRDF.Cert.checkQueryK_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.checkQueryK_ok

/-- info: 'LeanRDF.Cert.checkClashK_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.checkClashK_ok

-- @tg: verifies:: [[openspec:kernel-check#Kernel checker soundness#Kernel soundness theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Cert.checkK_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.checkK_sound

/-- info: 'LeanRDF.Cert.checkQueryK_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.checkQueryK_sound

/-- info: 'LeanRDF.Cert.checkQueryK_sound_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.checkQueryK_sound_rdf

/-- info: 'LeanRDF.Cert.checkQueryK_sound_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.checkQueryK_sound_simple
