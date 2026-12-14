import SparqlTests.W3C

/-! Scenarios of `sparql-syntax`: parsing, the §19.8 restrictions, translation, result formats
and the command line. -/

namespace LeanRDF.Sparql.SyntaxTests

open LeanRDF Sparql

private def ex (n : String) : Term := .iri ⟨"http://example.org/" ++ n⟩

private def parses (q : String) : Bool := (parseQuery q "http://example.org/").toOption.isSome

-- @tg: verifies:: [[openspec:sparql-syntax#SPARQL parsing#A full SELECT query]] {level: unit}
#guard match parseQuery "PREFIX ex: <http://example.org/>
SELECT DISTINCT ?s (COUNT(?o) AS ?n) FROM NAMED ex:g
WHERE { ?s ex:p ?o OPTIONAL { ?s ex:q ?r } FILTER(?o > 1) }
GROUP BY ?s HAVING (COUNT(?o) > 0) ORDER BY DESC(?n) LIMIT 5" "" with
  | .ok q => q.dataset.length == 1 && q.groupBy.length == 1 && q.having.length == 1 &&
      q.orderBy.length == 1 && q.limit == some 5 &&
      (match q.form with | .select true false (some items) => items.length == 2 | _ => false)
  | .error _ => false

-- @tg: verifies:: [[openspec:sparql-syntax#SPARQL parsing#Keywords by the longest match]] {level: unit}
#guard (match parseQuery "SELECT ?y FROM<h:/>FROMNAMED<tp:>{VALUES?y{}?z<p:>1}" "" with
    | .ok q => q.dataset == [(false, ⟨"h:/"⟩), (true, ⟨"tp:"⟩)]
    | .error _ => false) &&
  parses "SELECT * { ?s ?p ?o } ORDER BY ?s LIMIT1" &&
  parses "SELECT (GROUP_CONCAT(?o) AS ?c) { ?s ?p ?o }" &&
  parses "SELECT * { ?s ?p ?o } ORDER BY DESC(?s)" &&
  (match parseQuery "PREFIX from: <http://e/> SELECT * { ?s from:p ?o }" "" with
    | .ok q => q.dataset.isEmpty
    | .error _ => false) &&
  !parses "SELECT * { ?s ?p ?o } ORDERBY ?s LIMITS 1"

-- @tg: verifies:: [[openspec:sparql-syntax#SPARQL parsing#Scope restrictions]] {level: unit}
#guard !parses "SELECT ?x WHERE { ?s ?p ?o } GROUP BY ?s" && !parses "SELECT * { ?s ?p ?o } GROUP BY ?s" &&
  !parses "SELECT * { ?s ?p ?o BIND(1 AS ?o) }" && !parses "SELECT (1 AS ?x) (2 AS ?x) {}" &&
  !parses "SELECT * { FILTER(COUNT(*) > 1) }" && parses "SELECT ?s (COUNT(*) AS ?c) { ?s ?p ?o } GROUP BY ?s"

-- @tg: verifies:: [[openspec:sparql-syntax#Translation to the algebra#Filters scope over the group]] {level: unit}
#guard match (parseQuery "SELECT * { ?s <http://e/p> ?o . FILTER(?o > 1) OPTIONAL { ?s <http://e/q> ?r } }" "").toOption.bind (·.toAlgebra.toOption) with
  | some q => match q.pattern with
    | .filter _ (.leftJoin (.bgp [_]) (.bgp [_]) _) => true
    | _ => false
  | none => false

private def chain : Dataset := Dataset.ofGraph (Graph.ofList
  [⟨ex "a", ex "knows", ex "b"⟩, ⟨ex "b", ex "knows", ex "c"⟩, ⟨ex "c", ex "p", ex "d"⟩])

private def rows (q : String) : List Mapping :=
  match (parseQuery q "").toOption.bind fun sq => (executeWith chain sq).toOption with
  | some (.solutions _ r) => r
  | _ => []

-- @tg: verifies:: [[openspec:sparql-syntax#Translation to the algebra#Property paths]] {level: unit}
#guard (rows "SELECT * { ?x <http://example.org/knows>+ ?y }").length == 3 &&
  (rows "SELECT * { <http://example.org/a> <http://example.org/knows>* ?y }").length == 3 &&
  (rows "SELECT * { ?x <http://example.org/knows>/<http://example.org/knows> ?y }").length == 1

-- @tg: verifies:: [[openspec:sparql-syntax#Translation to the algebra#Aggregates]] {level: unit}
#guard
  let r := rows "SELECT ?s (COUNT(?o) AS ?n) { ?s ?p ?o } GROUP BY ?s"
  r.length == 3 && r.all (·.find? "n" == some (intTerm 1))

private def sample : Answer :=
  .solutions ["a", "b", "c", "d"]
    [(((Mapping.empty.insert "a" (ex "x")).insert "b" (.bnode ⟨"n1"⟩)).insert "c" (.lit (.lang "hi" "en"))),
     Mapping.empty.insert "a" (typed "2" "integer")]

private def sameRows (a b : Answer) : Bool :=
  match a, b with
  | .solutions va ra, .solutions vb rb => va == vb && (ra.map (·.toList)) == (rb.map (·.toList))
  | _, _ => false

-- @tg: verifies:: [[openspec:sparql-syntax#Result formats#Round trip through each readable format]] {level: unit}
#guard ((Answer.ofJson sample.toJson).toOption.map (sameRows sample)).getD false &&
  ((Answer.ofXml sample.toXml).toOption.map (sameRows sample)).getD false &&
  ((Answer.ofTsv sample.toTsv).toOption.map (sameRows sample)).getD false

private def tt : Term :=
  .triple (ex "a") (ex "p") (.triple (.bnode ⟨"b"⟩) (ex "q") (.lit (.dirLang "x" "en" .rtl)))
private def sample12 : Answer :=
  .solutions ["t", "d"] [Mapping.empty |>.insert "t" tt |>.insert "d" (.lit (.dirLang "مرحبا" "ar" .rtl))]

-- @tg: verifies:: [[openspec:sparql-syntax#Result formats#Triple terms round-trip through each readable format]] {level: unit}
#guard ((Answer.ofJson sample12.toJson).toOption.map (sameRows sample12)).getD false &&
  ((Answer.ofXml sample12.toXml).toOption.map (sameRows sample12)).getD false &&
  ((Answer.ofTsv sample12.toTsv).toOption.map (sameRows sample12)).getD false

-- RDF 1.2 directional literals parse in SPARQL queries and work in GROUP_CONCAT.
private def rtlDs : Dataset := Dataset.ofGraph (Graph.ofList
  [⟨ex "d1", ex "label", .lit (.dirLang "مرحبا" "ar" .rtl)⟩,
   ⟨ex "d1", ex "label", .lit (.dirLang "أهلا" "ar" .rtl)⟩])

#guard parses "SELECT * WHERE { ?s <http://example.org/label> \"مرحبا\"@ar--rtl }" &&
  !parses "SELECT * WHERE { ?s <http://example.org/label> \"مرحبا\"@ar--up }" &&
  !parses "SELECT * WHERE { ?s <http://example.org/label> \"مرحبا\"@abcdefghi }" &&
  (match (parseQuery "SELECT ?s (STRLEN(?l) AS ?n) WHERE { ?s <http://example.org/label> ?l . FILTER(?l = \"مرحبا\"@ar--rtl) }" "").toOption.bind
      fun sq => (executeWith rtlDs sq).toOption with
    | some (.solutions _ [μ]) => μ.find? "s" == some (ex "d1") && μ.find? "n" == some (intTerm 5)
    | _ => false) &&
  (match (parseQuery "SELECT (GROUP_CONCAT(?l; separator=\"|\") AS ?g) WHERE { <http://example.org/d1> <http://example.org/label> ?l }" "").toOption.bind
      fun sq => (executeWith rtlDs sq).toOption with
    | some (.solutions _ [μ]) => (μ.find? "g").isSome
    | _ => false)

private def reified : Dataset := Dataset.ofGraph (Graph.ofList
  [⟨ex "r", .iri Vocab.rdf.reifies, .triple (ex "a") (ex "p") (ex "b")⟩])

-- @tg: verifies:: [[openspec:sparql-algebra#Triple terms in evaluation#A variable binds a triple term]] {level: unit}
#guard
  match (parseQuery "SELECT ?t WHERE { ?r <http://www.w3.org/1999/02/22-rdf-syntax-ns#reifies> ?t }" "").toOption.bind
      fun sq => (executeWith reified sq).toOption with
  | some (.solutions _ r) => r.map (·.find? "t") == [some (.triple (ex "a") (ex "p") (ex "b"))]
  | _ => false

-- @tg: verifies:: [[openspec:sparql-algebra#Triple terms in evaluation#Term tests on a triple term]] {level: unit}
#guard
  let μ := Mapping.empty.insert "t" (.triple (ex "a") (ex "p") (ex "b"))
  let ev (f : String) := (Expr.eval (fun _ => false) μ (.call f [.var "t"])).toOption
  ev "ISIRI" == some (boolTerm false) && ev "ISLITERAL" == some (boolTerm false) && ev "STR" == none

-- @tg: verifies:: [[openspec:sparql-syntax#SPARQL command line#Same flags as oxilite]] {level: e2e}
#eval show IO Unit from do
  let (code, out) ← runCommand ["query", "--location", "../elpi/BridgeTests/data/oxilite/pets/data.ttl",
    "--query", "SELECT ?s WHERE { ?s a <http://example.org/Cat> }", "--results-format", "tsv"]
  unless code == 0 && out == "?s\n<http://example.org/tom>\n" do
    throw (IO.userError s!"exit {code}: {out}")
  let (code, _) ← runCommand ["query", "--location", "missing.ttl", "--query", "ASK {}"]
  unless code == 3 do throw (IO.userError s!"missing file: exit {code}")

-- @tg: verifies:: [[openspec:sparql-syntax#SPARQL JSON verdict#JSON verdict of a SELECT]] {level: e2e}
#eval show IO Unit from do
  let (code, out) ← runCommand ["query", "--location", "../elpi/BridgeTests/data/oxilite/pets/data.ttl",
    "--query", "SELECT ?s WHERE { ?s a <http://example.org/Cat> }", "--json"]
  let j ← IO.ofExcept (Lean.Json.parse out)
  let field (k : String) := (j.getObjVal? k).toOption
  let row := (field "results").bind fun r => (r.getObjVal? "results").toOption.bind fun r =>
    (r.getObjVal? "bindings").toOption.bind fun b => (b.getArr?.toOption.bind (·[0]?))
  unless code == 0 && field "verdict" == some (.str "proven") && field "form" == some (.str "solutions") &&
      field "theorem" == some (.str "executeRows_answer") &&
      (row.bind fun r => (r.getObjVal? "s").toOption.bind fun s => (s.getObjVal? "value").toOption) ==
        some (.str "http://example.org/tom") do
    throw (IO.userError s!"exit {code}: {out}")

-- @tg: verifies:: [[openspec:sparql-syntax#SPARQL JSON verdict#JSON input error]] {level: e2e}
#eval show IO Unit from do
  let (code, out) ← runCommand ["query", "--location", "missing.ttl", "--query", "ASK {}", "--json"]
  let j ← IO.ofExcept (Lean.Json.parse out)
  unless code == 3 && (j.getObjVal? "verdict").toOption == some (.str "input-error") do
    throw (IO.userError s!"exit {code}: {out}")

-- @tg: verifies:: [[openspec:sparql-syntax#SPARQL command line#RDF/XML data]] {level: e2e}
#eval show IO Unit from do
  let (code, out) ← runCommand ["query", "--location", "SparqlTests/data/sparql11/subquery/sq01.rdf",
    "--query", "ASK { ?s ?p ?o }", "--results-format", "tsv"]
  unless code == 0 && out.trimAscii.toString == "true" do throw (IO.userError s!"exit {code}: {out}")

-- @tg: verifies:: [[openspec:sparql-syntax#SPARQL command line#FROM a local file]] {level: e2e}
#eval show IO Unit from do
  let (code, out) ← runCommand ["query", "--location", "SparqlTests/data/datasets/pets.ttl",
    "--query", "SELECT ?s FROM <more.ttl> WHERE { ?s ?p ?o }", "--results-format", "tsv"]
  let rows := ((out.splitOn "\n").drop 1).filter (· ≠ "")
  unless code == 0 && rows.length == 2 && rows.contains "<http://example.org/rex>" &&
      rows.contains "<http://example.org/fido>" && !rows.contains "<http://example.org/tom>" do
    throw (IO.userError s!"exit {code}: {out}")

-- @tg: verifies:: [[openspec:sparql-syntax#SPARQL command line#FROM a store graph]] {level: e2e}
#eval show IO Unit from do
  let (code, out) ← runCommand ["query", "--location", "SparqlTests/data/datasets/pets.trig",
    "--query", "PREFIX ex: <http://example.org/> SELECT ?s ?o FROM ex:g1 WHERE { ?s a ?o }",
    "--results-format", "tsv"]
  unless code == 0 && out == "?s\t?o\n<http://example.org/rex>\t<http://example.org/Dog>\n" do
    throw (IO.userError s!"exit {code}: {out}")

-- @tg: verifies:: [[openspec:sparql-syntax#SPARQL command line#A remote FROM is an input error]] {level: e2e}
#eval show IO Unit from do
  let (code, out) ← runCommand ["query", "--location", "SparqlTests/data/datasets/pets.trig",
    "--query", "SELECT * FROM <http://example.org/remote> WHERE { ?s ?p ?o }"]
  unless code == 3 && (out.splitOn "<http://example.org/remote>").length > 1 do
    throw (IO.userError s!"exit {code}: {out}")

-- Found by `leanrdf-fuzz` (add-differential-testing): `LIMIT` or `OFFSET` without an integer
-- panicked in `toNat!` and was read as 0; it is a parse error.
-- @tg: verifies:: [[openspec:sparql-syntax#SPARQL parsing]] {level: unit}
#guard (parseQuery "SELECT * WHERE { ?s ?p ?o } LIMIT x").toOption.isNone &&
  (parseQuery "SELECT * WHERE { ?s ?p ?o } LIMIT -1").toOption.isNone &&
  (parseQuery "SELECT * WHERE { ?s ?p ?o } OFFSET").toOption.isNone &&
  (parseQuery "SELECT * WHERE { ?s ?p ?o } LIMIT 2 OFFSET 1").toOption.any (·.limit == some 2)

-- Found by `leanrdf-fuzz`: an IRI in a query is an RFC 3987 IRI, as in Turtle; `<http:]//e/b>`
-- and `<1:>` were read.
-- @tg: verifies:: [[openspec:sparql-syntax#SPARQL parsing]] {level: unit}
#guard (parseQuery "SELECT * WHERE { <http:]//e/b> ?p ?o }").toOption.isNone &&
  (parseQuery "BASE <http://e/> SELECT * WHERE { <1:> ?p ?o }").toOption.isNone &&
  (parseQuery "BASE <http://e/> SELECT * WHERE { <a/b:c> ?p <http://[::1]/%C3%A9> }").toOption.isSome

-- Found by `leanrdf-fuzz`: two triple patterns need a '.' between them (productions [55], [74]);
-- `{ ?a <p:b> ?c ?d <p:b> ?e }` was read.
-- @tg: verifies:: [[openspec:sparql-syntax#SPARQL parsing]] {level: unit}
#guard (parseQuery "SELECT * { ?a <p:b> ?c ?d <p:b> ?e }").toOption.isNone &&
  (parseQuery "CONSTRUCT { ?a <p:b> ?c ?d <p:b> ?e } WHERE { ?a <p:b> ?c }").toOption.isNone &&
  (parseQuery "SELECT * { ?a <p:b> ?c . ?d <p:b> ?e FILTER(?c) ?f <p:b> ?g OPTIONAL { ?a <p:b> ?h } ?i <p:b> ?j }").toOption.isSome &&
  (parseQuery "CONSTRUCT { ?a <p:b> ?c . ?d <p:b> ?e . } WHERE { ?a <p:b> ?c }").toOption.isSome

end LeanRDF.Sparql.SyntaxTests

namespace LeanRDF.Sparql.SyntaxTests

-- @tg: verifies:: [[openspec:sparql-syntax#Differential run against oxilite#Report committed]] {level: manual}
#eval show IO Unit from do
  let r ← IO.FS.readFile "diff-report.md"
  unless (r.splitOn "| LeanRDF bug | 0 |").length > 1 && (r.splitOn "oxilite 0.").length > 1 do
    throw (IO.userError "diff-report.md must exist, name the oxilite version and list no LeanRDF bug")

-- @tg: verifies:: [[openspec:sparql-syntax#Differential run against oxilite#Nothing is left uncompared]] {level: manual}
#eval show IO Unit from do
  let r ← IO.FS.readFile "diff-report.md"
  let notCompared := (r.splitOn "\n").filter fun l =>
    l.startsWith "| `" && (l.splitOn "| not compared |").length > 1
  unless notCompared.isEmpty && (r.splitOn "| not compared | 0 |").length > 1 do
    throw (IO.userError "diff-report.md: no test may be left not compared")
  -- the four FROM tests are compared, with their graphs loaded into oxilite as named graphs
  unless (r.splitOn "(254 tests)").length > 1 do
    throw (IO.userError "diff-report.md: every one of the 254 evaluation tests has an outcome")

-- `add-rdf-xml`'s scenario, as far as it still holds after `complete-sparql-datasets`: the ten
-- RDF/XML subqueries are compared. Its clause "the only tests left not compared are the four with
-- a FROM clause" is superseded by "Nothing is left uncompared" above.
-- @tg: verifies:: [[openspec:sparql-syntax#Differential run against oxilite#RDF/XML tests are compared]] {level: manual}
#eval show IO Unit from do
  let r ← IO.FS.readFile "diff-report.md"
  for k in [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] do
    let key := s!"| `subquery/subquery{if k < 10 then "0" else ""}{k}` | not compared"
    if (r.splitOn key).length > 1 then throw (IO.userError s!"diff-report.md: {key}")
  unless (r.splitOn "| not compared | 0 |").length > 1 do
    throw (IO.userError "diff-report.md: a test is left not compared")

-- @tg: verifies:: [[openspec:sparql-syntax#Differential run against oxilite#RDF/XML data is read]] {level: integration}
#eval show IO Unit from do
  match ← W3C.loadIri (W3C.webBase ++ "subquery/sq01.rdf") with
  | .ok g => unless g.size > 0 do throw (IO.userError "sq01.rdf: no triple")
  | .error e => throw (IO.userError s!"sq01.rdf: {e}")

-- @tg: verifies:: [[openspec:sparql-syntax#Differential run against oxilite#Ordered results are compared as sequences]] {level: unit}
#guard
  let r1 := Mapping.empty.insert "x" (ex "a")
  let r2 := Mapping.empty.insert "x" (ex "b")
  let a : Answer := .solutions ["x"] [r1, r2]
  let b : Answer := .solutions ["x"] [r2, r1]
  Compare.answersMatchOrdered true a a && !Compare.answersMatchOrdered true a b &&
    Compare.answersMatchOrdered false a b

-- Found by `leanrdf-fuzz` (add-differential-testing): `LIMIT` or `OFFSET` without an integer
-- panicked in `toNat!` and was read as 0; it is a parse error.
-- @tg: verifies:: [[openspec:sparql-syntax#SPARQL parsing]] {level: unit}
#guard (parseQuery "SELECT * WHERE { ?s ?p ?o } LIMIT x").toOption.isNone &&
  (parseQuery "SELECT * WHERE { ?s ?p ?o } LIMIT -1").toOption.isNone &&
  (parseQuery "SELECT * WHERE { ?s ?p ?o } OFFSET").toOption.isNone &&
  (parseQuery "SELECT * WHERE { ?s ?p ?o } LIMIT 2 OFFSET 1").toOption.any (·.limit == some 2)

-- Found by `leanrdf-fuzz`: an IRI in a query is an RFC 3987 IRI, as in Turtle; `<http:]//e/b>`
-- and `<1:>` were read.
-- @tg: verifies:: [[openspec:sparql-syntax#SPARQL parsing]] {level: unit}
#guard (parseQuery "SELECT * WHERE { <http:]//e/b> ?p ?o }").toOption.isNone &&
  (parseQuery "BASE <http://e/> SELECT * WHERE { <1:> ?p ?o }").toOption.isNone &&
  (parseQuery "BASE <http://e/> SELECT * WHERE { <a/b:c> ?p <http://[::1]/%C3%A9> }").toOption.isSome

-- Found by `leanrdf-fuzz`: two triple patterns need a '.' between them (productions [55], [74]);
-- `{ ?a <p:b> ?c ?d <p:b> ?e }` was read.
-- @tg: verifies:: [[openspec:sparql-syntax#SPARQL parsing]] {level: unit}
#guard (parseQuery "SELECT * { ?a <p:b> ?c ?d <p:b> ?e }").toOption.isNone &&
  (parseQuery "CONSTRUCT { ?a <p:b> ?c ?d <p:b> ?e } WHERE { ?a <p:b> ?c }").toOption.isNone &&
  (parseQuery "SELECT * { ?a <p:b> ?c . ?d <p:b> ?e FILTER(?c) ?f <p:b> ?g OPTIONAL { ?a <p:b> ?h } ?i <p:b> ?j }").toOption.isSome &&
  (parseQuery "CONSTRUCT { ?a <p:b> ?c . ?d <p:b> ?e . } WHERE { ?a <p:b> ?c }").toOption.isSome

end LeanRDF.Sparql.SyntaxTests
