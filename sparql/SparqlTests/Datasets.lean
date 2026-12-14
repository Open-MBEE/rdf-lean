import SparqlTests.W3C

/-! Scenarios of `sparql-algebra` on the dataset of a query (SPARQL 1.1 §13.2): `queryDataset`
over parsed dataset clauses, and the evaluator over it, on the W3C test `constructwhere04`. -/

namespace LeanRDF.Sparql.DatasetTests

open LeanRDF Sparql

private def exI (n : String) : IRI := ⟨"http://example.org/" ++ n⟩
private def ex (n : String) : Term := .iri (exI n)
private def bn (l : String) : Term := .bnode ⟨l⟩
private def tr (s p o : Term) : Triple := ⟨s, p, o⟩

/-- A store with a non-empty default graph and one named graph. -/
private def store : Dataset :=
  Dataset.ofList [Quad.ofTriple (tr (ex "d") (ex "p") (ex "o")) none,
    Quad.ofTriple (tr (ex "n") (ex "p") (ex "o")) (some (ex "g0"))]

private def aGraph : Graph := Graph.ofList [tr (ex "a") (ex "p") (ex "o"), tr (ex "a") (ex "q") (ex "o")]
private def xGraph (p : String) : Graph := Graph.ofList [tr (bn "x") (ex p) (ex "o")]

/-- The dataset clauses of a query, parsed with base `http://example.org/`. -/
private def clauses (q : String) : List (Bool × IRI) :=
  match parseQuery q "http://example.org/" with
  | .ok sq => sq.dataset
  | .error _ => []

-- @tg: verifies:: [[openspec:sparql-algebra#Query datasets#FROM replaces the default graph]] {level: unit}
#guard
  let cl := clauses "SELECT * FROM <a.ttl> WHERE { ?s ?p ?o }"
  let D := queryDataset store cl [(exI "a.ttl", aGraph)]
  cl == [(false, exI "a.ttl")] && D.defaultGraph.toList == aGraph.toList && D.graphNames.isEmpty

-- @tg: verifies:: [[openspec:sparql-algebra#Query datasets#Blank nodes of two FROM graphs stay apart]] {level: unit}
#guard
  let cl := clauses "SELECT * FROM <a.ttl> FROM <b.ttl> WHERE { ?s ?p ?o }"
  let D := queryDataset store cl [(exI "a.ttl", xGraph "p"), (exI "b.ttl", xGraph "p")]
  let subjects := D.defaultGraph.toList.map (·.s)
  subjects.length == 2 && subjects.all (· matches .bnode _) && (dedup subjects).length == 2

/-- The same scenario as a theorem: the two renamed `_:x` differ. -/
example : renameApart 0 ⟨"x"⟩ ≠ renameApart 1 ⟨"x"⟩ := fun h =>
  absurd (renameApart_injective h).1 (by decide)

-- @tg: verifies:: [[openspec:sparql-algebra#Query datasets#FROM NAMED only gives an empty default graph]] {level: unit}
#guard
  let cl := clauses "PREFIX ex: <http://example.org/>
SELECT ?g ?x FROM NAMED ex:g1 WHERE { GRAPH ?g { ?x ?p ?o } }"
  let D := queryDataset store cl [(exI "g1", aGraph)]
  D.defaultGraph.toList.isEmpty && D.graphNames == [ex "g1"]

-- @tg: verifies:: [[openspec:sparql-algebra#Query datasets#A repeated FROM NAMED IRI gives one graph]] {level: unit}
#guard
  let cl := clauses "SELECT * FROM NAMED <g.ttl> FROM NAMED <g.ttl> WHERE { ?s ?p ?o }"
  let D := queryDataset store cl [(exI "g.ttl", xGraph "p")]
  cl.length == 2 && D.graphNames == [ex "g.ttl"] && (D.namedGraph (ex "g.ttl")).size == 1

/-- The same scenario as a theorem: the named graph is isomorphic to the loaded one. -/
example : Graph.Iso ((queryDataset store [(true, exI "g.ttl"), (true, exI "g.ttl")]
    [(exI "g.ttl", xGraph "p")]).namedGraph (ex "g.ttl")) (xGraph "p") :=
  namedGraph_queryDataset_iso (by simp) (by decide) rfl

-- `construct/constructwhere04` (`CONSTRUCT FROM <data.ttl> WHERE { ?s ?p ?o }`), its data a
-- named graph of the store, answered by `execute` with the command line's loader and compared
-- with the W3C expected graph.
-- @tg: verifies:: [[openspec:sparql-algebra#Evaluator over the query dataset#A CONSTRUCT over FROM]] {level: integration}
#eval show IO Unit from do
  let dir := W3C.webBase ++ "construct/"
  let qsrc ← IO.FS.readFile (W3C.dataDir / "construct" / "constructwhere04.rq")
  let sq ← IO.ofExcept ((parseQuery qsrc (dir ++ "constructwhere04.rq")).mapError toString)
  let data ← IO.ofExcept (← W3C.loadIri (dir ++ "data.ttl"))
  let D := Dataset.ofList (data.toList.map (Quad.ofTriple · (some (.iri ⟨dir ++ "data.ttl"⟩))))
  let ans ← IO.ofExcept (← execute D sq (storeLoader D))
  let rsrc ← IO.FS.readFile (W3C.dataDir / "construct" / "constructwhere04result.ttl")
  let expected ← IO.ofExcept (W3C.readExpected "constructwhere04result.ttl"
    (dir ++ "constructwhere04result.ttl") rsrc)
  unless Compare.answersMatch ans expected do throw (IO.userError "constructwhere04 differs")

end LeanRDF.Sparql.DatasetTests
