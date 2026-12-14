import Tests.Turtle.Iso

/-! The W3C RDF 1.1 RDF/XML suite (`Tests/data/rdf-xml`), run at build time: negative syntax tests
must be rejected, and evaluation tests must give a graph isomorphic to the expected N-Triples.
A test on the skip list is not run, and must fail: a skipped test that passes fails the run, as
does any other failure. The only reason a test may be skipped for is `xml-c14n`, an XML literal
that needs more of exclusive XML canonicalization than `RdfXml` writes. -/

namespace LeanRDF.Tests.RdfXmlW3C

/-- The reasons a test may be skipped for. -/
def allowedReasons : List String := ["xml-c14n"]

/-- Run the entries of one kind of the suite in `dir` (`index.txt`, base `base` followed by the
file name), skipping `skips` (file, reason); return how many ran, or throw with the failures. -/
def runKind (dir : System.FilePath) (base : String) (skips : List (String × String)) (kind : String) :
    IO Nat := do
  for (_, reason) in skips do
    unless allowedReasons.contains reason do throw <| IO.userError s!"skip reason {reason} is not allowed"
  let mut fails : Array String := #[]
  let mut n := 0
  for line in ← IO.FS.lines (dir / "index.txt") do
    let ws := line.splitOn " "
    if ws.head? != some kind then continue
    let file := ws[1]!
    let parsed := RdfXml.parse (← IO.FS.readFile (dir / file)) (base ++ file)
    let ok ← match kind, parsed with
      | "negative", .ok _ => pure (some s!"{file}: accepted")
      | "negative", .error _ => pure none
      | _, .error e => pure (some s!"{file}: rejected at {e}")
      | _, .ok g =>
        match NTriples.parse (← IO.FS.readFile (dir / ws[2]!)) with
        | .error e => pure (some s!"{ws[2]!}: expected result does not parse: {e}")
        | .ok expected =>
          if Iso.isomorphic g expected then pure none
          else pure (some s!"{file}: graph differs from {ws[2]!} ({g.size} vs {expected.size} triples)")
    match skips.lookup file, ok with
    | some _, none => fails := fails.push s!"{file}: on the skip list but passes"
    | some _, some _ => pure ()
    | none, some f => n := n + 1; fails := fails.push f
    | none, none => n := n + 1
  unless fails.isEmpty do
    throw <| IO.userError s!"{fails.size} W3C RDF/XML {kind} test(s) failed:\n{"\n".intercalate fails.toList}"
  return n

/-- The skipped tests of the RDF 1.1 suite, with their reasons. -/
def skips : List (String × String) := []

private def suiteDir : System.FilePath := "Tests/data/rdf-xml"
private def testBase : String := "https://w3c.github.io/rdf-tests/rdf/rdf11/rdf-xml/"

-- @tg: verifies:: [[openspec:rdf-xml#RDF XML W3C conformance#RDF 1.1 suite]] {level: integration}
-- @tg: verifies:: [[openspec:rdf-xml#RDF 1.2 additions to RDF XML#RDF 1.1 documents are unchanged]] {level: integration}
/-- info: (126, 40) -/
#guard_msgs in
#eval return (← runKind suiteDir testBase skips "eval", ← runKind suiteDir testBase skips "negative")

end LeanRDF.Tests.RdfXmlW3C
