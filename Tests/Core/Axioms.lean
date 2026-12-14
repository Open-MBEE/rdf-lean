import LeanRDF

/-! The library is axiom-clean: its theorems use only `propext`, `Quot.sound` and
`Classical.choice` (tg.md decision "Axiom-clean library"). `#guard_msgs` fails the build when
the axioms of a theorem change. -/

/-- info: 'LeanRDF.Graph.mem_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Graph.mem_insert

/-- info: 'LeanRDF.Graph.mem_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Graph.mem_union

/-- info: 'LeanRDF.Graph.mem_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Graph.mem_singleton

/-- info: 'LeanRDF.Graph.mem_ofList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Graph.mem_ofList

/-- info: 'LeanRDF.Graph.mem_toList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Graph.mem_toList

/-- info: 'LeanRDF.Graph.mem_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Graph.mem_empty

/-- info: 'LeanRDF.Graph.Iso.refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Graph.Iso.refl

/-- info: 'LeanRDF.Literal.mk?_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Literal.mk?_wellFormed

/-- info: 'LeanRDF.Triple.mk?_wellFormed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms LeanRDF.Triple.mk?_wellFormed


/-- info: 'LeanRDF.DInterp.isWellTyped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.DInterp.isWellTyped

/-- info: 'LeanRDF.DInterp.strVal_isSome_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.DInterp.strVal_isSome_iff

/-- info: 'LeanRDF.Cert.checkClash_sound_rdfs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.checkClash_sound_rdfs

-- @tg: verifies:: [[openspec:rdf-core#Language tag conformance#The decider agrees with the grammar]] {level: unit}
/-- info: 'LeanRDF.Bcp47.isWellFormed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Bcp47.isWellFormed_iff

-- add-d-entailment: entailment over recognized datatypes and value normalization.

/-- info: 'LeanRDF.Literal.dvalue?_vcanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Literal.dvalue?_vcanon

/-- info: 'LeanRDF.Literal.vcanon_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Literal.vcanon_eq_iff

/-- info: 'LeanRDF.Xsd.DateTime.parse_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Xsd.DateTime.parse_canonical

/-- info: 'LeanRDF.XsdInterp.satisfies_vnorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.XsdInterp.satisfies_vnorm

/-- info: 'LeanRDF.Graph.DEntails.over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Graph.DEntails.over

/-- info: 'LeanRDF.Graph.RDFEntails.over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Graph.RDFEntails.over

/-- info: 'LeanRDF.Graph.RDFSEntails.over' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Graph.RDFSEntails.over

/-- info: 'LeanRDF.Graph.DEntailsOver.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Graph.DEntailsOver.mono

/-- info: 'LeanRDF.Graph.RDFEntailsOver.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Graph.RDFEntailsOver.mono

/-- info: 'LeanRDF.Graph.RDFSEntailsOver.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Graph.RDFSEntailsOver.mono

/-! The value guards, the rule lists over recognized datatypes, checking modulo values and the
clashes of ill-typed literals (`add-datatype-rules`). -/

/-- info: 'LeanRDF.Guard.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Guard.check_sound

/-- info: 'LeanRDF.rdfRulesOver_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.rdfRulesOver_sound

/-- info: 'LeanRDF.rdfsRulesOver_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.rdfsRulesOver_sound

/-- info: 'LeanRDF.Cert.checkQueryOver_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.checkQueryOver_sound

/-- info: 'LeanRDF.Cert.checkQueryOver_sound_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.checkQueryOver_sound_rdf

/-- info: 'LeanRDF.Cert.checkQueryOver_sound_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.checkQueryOver_sound_d

/-- info: 'LeanRDF.Cert.checkClash_sound_over_d' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.checkClash_sound_over_d

/-- info: 'LeanRDF.Cert.checkClash_sound_over_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.checkClash_sound_over_rdf

/-- info: 'LeanRDF.Cert.checkClash_sound_over_rdfs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.checkClash_sound_over_rdfs

-- add-datatype-countermodels: countermodels over recognized datatypes

/-- info: 'LeanRDF.Model.checkCountermodelOver_sound_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Model.checkCountermodelOver_sound_simple

/-- info: 'LeanRDF.Model.checkCountermodelOver_sound_rdf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Model.checkCountermodelOver_sound_rdf

/-- info: 'LeanRDF.Model.checkCountermodelOver_sound_rdfs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Model.checkCountermodelOver_sound_rdfs

/-- info: 'LeanRDF.Model.checkCountermodelOver_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Model.checkCountermodelOver_consistent

-- add-value-comparison-guards: the semantic value order and comparison guards
-- (`Guard.check_sound`, which covers `valueCompare`, is pinned above).

/-- info: 'LeanRDF.Xsd.DValue.compare?_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Xsd.DValue.compare?_spec

/-- info: 'LeanRDF.Xsd.DateTime.compare?_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Xsd.DateTime.compare?_spec

/-- info: 'LeanRDF.Guard.valueCompare_denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Guard.valueCompare_denote

/-- info: 'LeanRDF.Cert.checkQueryOver_sound_with' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.checkQueryOver_sound_with
