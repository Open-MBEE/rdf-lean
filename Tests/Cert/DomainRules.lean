import LeanRDF

/-! Domain rules (add-domain-rules): the N3 subset, the axioms reference of an envelope, the
theorems under domain rules and their axioms. -/

open LeanRDF LeanRDF.Cert

namespace Tests.DomainRules

def nda : String :=
  "@prefix ex: <http://example.org/> .\n" ++
  "@prefix math: <http://www.w3.org/2000/10/swap/math#> .\n" ++
  "# name: nda-holder\n" ++
  "{ ?x a ex:Contractor . ?x ex:signed ?n . ?n ex:status ex:Active . } => { ?x a ex:NDAHolder . } .\n" ++
  "# name: senior\n" ++
  "{ ?x ex:age ?a . ?a math:notLessThan 60 . } => { ?x a ex:Senior . } .\n"

def errOf (src : String) : String :=
  match DomainRules.parse src with
  | .ok _ => "ok"
  | .error e => s!"{e.line}:{e.col}: {e.msg}"

-- @tg: verifies:: [[openspec:domain-rules#Rule syntax#Named rules parse]] {level: unit}
#guard (DomainRules.parse nda).toOption.map (·.map (·.name)) == some ["nda-holder", "senior"]
#guard (DomainRules.parse nda).toOption.map (·.map (·.body.length)) == some [3, 1]
#guard (DomainRules.parse nda).toOption.map (·.map (·.guards.length)) == some [0, 1]
-- a math: comparison is a value guard
#guard (((DomainRules.parse nda).toOption.bind (·[1]?)).map fun r =>
  match r.guards with | [.valueCompare .ge (.var "a") (.lit _)] => true | _ => false) == some true

-- @tg: verifies:: [[openspec:domain-rules#Rule syntax#Unsafe rules are rejected]] {level: unit}
#guard (errOf "@prefix ex: <http://example.org/> .\n# name: u\n{ ?x a ex:A . } => { ?x ex:p ?y . } .\n").startsWith "3:1: unsafe rule u"
-- @tg: verifies:: [[openspec:domain-rules#Rule syntax#Parse errors have positions]] {level: unit}
#guard (errOf "# name: p\n{ ?x a ex:A . } => { ?x a ex:B . } .\n").startsWith "2:8: undeclared prefix"
#guard errOf "{ ?x a <http://e/A> . } => { ?x a <http://e/B> . } .\n" != "ok"
#guard errOf "# name: b\n{ ?x a <http://e/A> . } => { ?x <http://e/p> _:y . } .\n" != "ok"
#guard errOf "# name: d\n{ ?x a <http://e/A> . } => { ?x a <http://e/B> . } .\n# name: d\n{ ?x a <http://e/A> . } => { ?x a <http://e/C> . } .\n" != "ok"
-- two head triples are refused
#guard errOf "# name: h\n{ ?x a <http://e/A> . } => { ?x a <http://e/B> . ?x a <http://e/C> . } .\n" != "ok"

-- @tg: verifies:: [[openspec:domain-rules#Domain rules option#Rule names do not shadow the regime]] {level: unit}
#guard (do let R ← (DomainRules.parse nda).toOption; (DomainRules.checkNames RDFS.rdfsRules R).toOption).isSome
#guard (DomainRules.checkNames RDFS.rdfsRules [{ name := "rdfs9", body := [], head := ⟨.var "x", .var "x", .var "x"⟩ }]).toOption.isNone
#guard (DomainRules.checkNames RDFS.rdfsRules [{ name := "fact", body := [], head := ⟨.var "x", .var "x", .var "x"⟩ }]).toOption.isNone

-- @tg: verifies:: [[openspec:domain-rules#Axioms in the envelope#No axioms is the regime digest]] {level: unit}
#guard rulesDigestUnder RDFS.rdfsRules [] ⟨5, 3⟩ [] == rulesDigestWith RDFS.rdfsRules [] ⟨5, 3⟩
#guard (do let R ← (DomainRules.parse nda).toOption
           pure (rulesDigestUnder RDFS.rdfsRules [] ⟨5, 3⟩ R != rulesDigestWith RDFS.rdfsRules [] ⟨5, 3⟩)) == some true

-- the axioms field survives the JSON round trip, and is absent when there are none
#guard (do
  let R ← (DomainRules.parse nda).toOption
  let e : Envelope :=
    { graph := "g", query := "q", rules := ⟨"rdfs", "d"⟩, regime := "rdfs", checker := "t",
      toolchain := "v", thm := "checkQuery_sound_under", axioms := some (AxiomsRef.ofRules R) }
  let e' ← (Envelope.ofJson e.toJson).toOption
  pure (e'.axioms == e.axioms && e'.axioms.map (·.names) == some ["nda-holder", "senior"])) == some true

end Tests.DomainRules

/-! ## Axioms of the theorems under domain rules -/

/-- info: 'LeanRDF.Cert.checkQuery_sound_under' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.checkQuery_sound_under

/-- info: 'LeanRDF.Cert.checkQuery_sound_simple_under' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.checkQuery_sound_simple_under

/-- info: 'LeanRDF.Cert.checkClash_sound_rdfs_under' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.checkClash_sound_rdfs_under

/-- info: 'LeanRDF.Cert.checkQuery_under_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Cert.checkQuery_under_nil

/-- info: 'LeanRDF.Graph.rdfsEntailsUnder_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Graph.rdfsEntailsUnder_nil

/-- info: 'LeanRDF.Model.checkCountermodelUnder_sound_rdfs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Model.checkCountermodelUnder_sound_rdfs

/-- info: 'LeanRDF.Model.checkCountermodelUnder_consistent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanRDF.Model.checkCountermodelUnder_consistent
