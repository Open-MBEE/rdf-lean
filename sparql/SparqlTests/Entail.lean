import LeanRDFSparql.Entail

/-! Tests of SPARQL under entailment regimes: the axioms of the theorems, pinned, and scenarios
run through `regimeRun`, `completeness` and `answerOf`, the functions behind
`leanrdf-sparql query --regime`. -/

namespace LeanRDF.SparqlEntail.Tests

open LeanRDF Sparql Decide Model

-- @tg: verifies:: [[openspec:sparql-entailment#Certified closure#The closure theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.SparqlEntail.closure_entails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms closure_entails
/-- info: 'LeanRDF.SparqlEntail.closure_entails_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms closure_entails_triple

-- @tg: verifies:: [[openspec:sparql-entailment#Regime soundness#The soundness theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.SparqlEntail.bgp_entailed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bgp_entailed
/-- info: 'LeanRDF.SparqlEntail.positive_entailed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms positive_entailed
/-- info: 'LeanRDF.SparqlEntail.regimeRows_answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms regimeRows_answer

-- @tg: verifies:: [[openspec:sparql-entailment#Completeness on the fragment#The completeness theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.SparqlEntail.closure_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms closure_complete
/-- info: 'LeanRDF.SparqlEntail.bgp_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bgp_complete
/-- info: 'LeanRDF.SparqlEntail.fragment_of_vocab' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fragment_of_vocab
/-- info: 'LeanRDF.SparqlEntail.vocabComplete?_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms vocabComplete?_iff

/-! ## Scenarios -/

private def campus : Graph := (Turtle.parse "@prefix ex: <http://example.org/campus#> .
  @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
  ex:Professor rdfs:subClassOf ex:Staff . ex:Staff rdfs:subClassOf ex:Person .
  ex:Student rdfs:subClassOf ex:Person .
  ex:teaches rdfs:domain ex:Staff ; rdfs:range ex:Course . ex:leads rdfs:subPropertyOf ex:teaches .
  ex:kurt a ex:Professor ; ex:name \"Kurt\" . ex:marie ex:leads ex:logic101 ; ex:name \"Marie\" .
  ex:emmy a ex:Student ; ex:name \"Emmy\" .").toOption.getD ∅

private def nda : Graph := (Turtle.parse "@prefix ex: <http://example.org/> .
  ex:alice a ex:Contractor ; ex:signed ex:nda7 . ex:nda7 ex:status ex:Active .
  ex:dave a ex:Contractor ; ex:signed ex:nda9 . ex:nda9 ex:status ex:Expired .
  ex:spec42 a ex:Blueprint .
  ex:Blueprint <http://www.w3.org/2000/01/rdf-schema#subClassOf> ex:DesignDoc .").toOption.getD ∅

private def ndaRules : List Rule := (DomainRules.parse "@prefix ex: <http://example.org/> .
# name: nda-holder
{ ?x a ex:Contractor . ?x ex:signed ?n . ?n ex:status ex:Active . } => { ?x a ex:NDAHolder . } .
# name: nda-holder-reads-design-docs
{ ?x a ex:NDAHolder . ?d a ex:DesignDoc . } => { ?x ex:mayRead ?d . } .").toOption.getD []

/-- Run a query under a regime: the answer as TSV and the completeness flag. -/
private def run (r : CRegime) (R : List Rule) (g : Graph) (text : String) : Option (String × Bool) :=
  match parseQuery text with
  | .error _ => none
  | .ok sq =>
    match sq.toAlgebra with
    | .error _ => none
    | .ok q =>
      let D := Dataset.ofGraph g
      let (C, G, rows) := regimeRun r R D sq [] q
      some ((answerOf (withDefault G (queryDataset D sq.dataset [])) sq rows).toTsv,
        (completeness r R (queryDataset D sq.dataset []).defaultGraph C G q).1)

private def people := "PREFIX ex: <http://example.org/campus#> SELECT ?x WHERE { ?x a ex:Person } ORDER BY ?x"
private def notStaff :=
  "PREFIX ex: <http://example.org/campus#> SELECT ?x WHERE { ?x a ex:Person MINUS { ?x a ex:Staff } } ORDER BY ?x"
private def teachesNothing := "PREFIX ex: <http://example.org/campus#>
  SELECT ?x WHERE { ?x a ex:Person FILTER NOT EXISTS { ?x ex:teaches ?c } } ORDER BY ?x"

-- @tg: verifies:: [[openspec:sparql-entailment#Regime command line#Plain matching misses what RDFS entails]] {level: unit}
#guard run .simple [] campus people == some ("?x\n", true)
#guard run .rdfs [] campus people == some
  ("?x\n<http://example.org/campus#emmy>\n<http://example.org/campus#kurt>\n<http://example.org/campus#marie>\n", true)
-- RDF entailment has no subclass rule.
#guard run .rdf [] campus people == some ("?x\n", true)

-- @tg: verifies:: [[openspec:sparql-entailment#Completeness on the fragment#MINUS is computed on the regime's solutions]] {level: unit}
#guard run .simple [] campus notStaff == some ("?x\n", true)
#guard run .rdfs [] campus notStaff == some ("?x\n<http://example.org/campus#emmy>\n", true)
#guard run .rdfs [] campus teachesNothing ==
  some ("?x\n<http://example.org/campus#emmy>\n<http://example.org/campus#kurt>\n", true)

-- @tg: verifies:: [[openspec:sparql-entailment#Completeness on the fragment#A term outside the vocabulary is not complete]] {level: unit}
#guard run .rdfs [] campus "ASK { <http://example.org/campus#nobody> a <http://www.w3.org/2000/01/rdf-schema#Resource> }"
  == some ("false\n", false)
-- @tg: verifies:: [[openspec:sparql-entailment#Completeness on the fragment#A property path is not complete]] {level: unit}
-- A property path is outside the regimes.
#guard (run .rdfs [] campus "PREFIX ex: <http://example.org/campus#> SELECT ?x WHERE { ?x ex:teaches+ ?c }").map (·.2)
  == some false

-- @tg: verifies:: [[openspec:sparql-entailment#Domain rules in a regime query#Rows under domain rules are relative to the closure]] {level: unit}
#guard ndaRules.length == 2
#guard run .rdfs ndaRules nda "PREFIX ex: <http://example.org/> SELECT ?x ?d WHERE { ?x ex:mayRead ?d }" ==
  some ("?x\t?d\n<http://example.org/alice>\t<http://example.org/spec42>\n", false)
-- Without the rules `ex:mayRead` is not in the vocabulary, so the empty answer claims no absence.
#guard run .rdfs [] nda "PREFIX ex: <http://example.org/> SELECT ?x ?d WHERE { ?x ex:mayRead ?d }" ==
  some ("?x\t?d\n", false)

-- The closure of the campus is in the fragment under RDFS and RDF.
#guard vocabComplete? .rdfs campus (closureOf .rdfs campus)
#guard vocabComplete? .rdf campus (closureOf .rdf campus)
-- @tg: verifies:: [[openspec:sparql-entailment#Certified closure#The regime graph drops only the axiomatic propositions]] {level: unit}
-- The RDF 1.2 axiomatic proposition is dropped from the graph queried, not from the closure.
#guard (closureOf .rdfs campus).size == (regimeGraph .rdfs [] campus).size + 2

/-- The default graph of the campus as a dataset. -/
private def dg : Graph := (Dataset.ofGraph campus).defaultGraph

/-- The theorem instantiated: every row of a basic graph pattern of a regime query is entailed by
the data, on the graph the query reads. -/
example (r : CRegime) (R : List Rule) (hok : RulesOK (rulesUnder r R) = true)
    (hwf : r = .simple → ∀ t ∈ closure r R dg, t.WellFormed) (tps : List TriplePattern)
    (μ : Mapping)
    (h : μ ∈ Spec.bgp (withDefault (regimeGraph r R dg) (Dataset.ofGraph campus)).defaultGraph tps) :
    ∃ ν : Mapping, μ = ν.restrict (visibleVars tps) ∧
      (∀ tp ∈ tps, ∃ t, tp.inst ν = some t ∧ t ∈ closure r R dg) ∧
      EntailsUnder r R dg (Graph.ofList (tps.filterMap (·.inst ν))) :=
  bgp_entailed hok (fun _ ht => regime_default_sub ht) hwf h

end LeanRDF.SparqlEntail.Tests
