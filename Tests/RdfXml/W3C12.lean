import Tests.RdfXml.W3C

/-! The W3C RDF 1.2 RDF/XML suite (`Tests/data/rdf12-rdf-xml/eval`), run at build time by the
runner of `Tests.RdfXml.W3C`, with its own skip list. -/

namespace LeanRDF.Tests.RdfXmlW3C12

/-- The skipped tests of the RDF 1.2 suite, with their reasons. -/
def skips : List (String × String) := []

private def suiteDir : System.FilePath := "Tests/data/rdf12-rdf-xml/eval"
private def testBase : String := "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-xml/eval/"

-- @tg: verifies:: [[openspec:rdf-xml#RDF XML W3C conformance#RDF 1.2 suite]] {level: integration}
/-- info: (29, 2) -/
#guard_msgs in
#eval return (← RdfXmlW3C.runKind suiteDir testBase skips "eval",
  ← RdfXmlW3C.runKind suiteDir testBase skips "negative")

end LeanRDF.Tests.RdfXmlW3C12
