import Tests.Turtle.Iso

/-! Scenarios of `rdf-xml › XML reader`, `RDF XML parsing` and `RDF 1.2 additions to RDF XML`. -/

namespace LeanRDF.Tests.RdfXmlParse

open Vocab

private def ex (n : String) : Term := .iri ⟨"http://example.org/" ++ n⟩
private def T (s p o : Term) : Triple := ⟨s, p, o⟩
private def tt (s p o : Term) : Term := .triple s p o
private def bn (l : String) : Term := .bnode ⟨l⟩
private def str (s : String) : Term := .lit (Literal.str s)

private def rdfNs : String := "xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\""

/-- An `rdf:RDF` document with the `rdf` and `ex` prefixes, further attributes `attrs` on
`rdf:RDF`, and body `body`. -/
private def doc (body : String) (attrs : String := "") : String :=
  s!"<rdf:RDF {rdfNs} xmlns:ex=\"http://example.org/\" xmlns:its=\"http://www.w3.org/2005/11/its\" {attrs}>\n{body}\n</rdf:RDF>"

private def parse? (src : String) : Option Graph := (RdfXml.parse src "http://example.org/doc").toOption

/-- The document parses to a graph isomorphic to `expected`. -/
private def gives (src : String) (expected : List Triple) : Bool :=
  (parse? src).any (Iso.isomorphic · (Graph.ofList expected))

private def rejects (src : String) : Bool := (parse? src).isNone

/-- The value of the first attribute of the root element. -/
private def firstAttr (src : String) : Option String :=
  match Xml.parse src with
  | .ok (.elem _ attrs _ _ _) => attrs[0]?.map (·.value)
  | _ => none

/-! ## XML reader -/

-- @tg: verifies:: [[openspec:rdf-xml#XML reader#Entities from the internal subset]] {level: unit}
#guard firstAttr "<!DOCTYPE rdf:RDF [ <!ENTITY ex \"http://example.org/\"> ]>\n<rdf:RDF rdf:about=\"&ex;a\" xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\"/>" ==
  some "http://example.org/a"

-- @tg: verifies:: [[openspec:rdf-xml#XML reader#Ill-formed XML is rejected]] {level: unit}
#guard match Xml.parse "<a>\n<b>\n</a>\n</b>" with
  | .error e => e.line == 3
  | .ok _ => false

-- @tg: verifies:: [[openspec:rdf-xml#XML reader#External entities are rejected]] {level: unit}
#guard match Xml.parse "<!DOCTYPE a [ <!ENTITY x SYSTEM \"file:///etc/passwd\"> ]>\n<a>&x;</a>" with
  | .error e => e.msg.startsWith "reference to external entity"
  | .ok _ => false

-- The XML declaration follows production [23]; found by `leanrdf-fuzz`
-- (add-differential-testing): it was skipped up to `?>`, so `<?xml version="1.0"|?>` was read
-- @tg: verifies:: [[openspec:rdf-xml#XML reader#Ill-formed XML is rejected]] {level: unit}
#guard ["<?xml version=\"1.0\"|?><a/>", "<?xml?><a/>", "<?xml encoding=\"UTF-8\"?><a/>",
  "<?xml version=\"2.0\"?><a/>", "<?xml version=\"1.0\"standalone=\"yes\"?><a/>",
  "<?xml version=\"1.0\" standalone=\"maybe\"?><a/>"].all (Xml.parse · |>.toOption.isNone)
#guard ["<?xml version=\"1.0\"?><a/>", "<?xml version='1.1' encoding='utf-8' standalone='no' ?><a/>",
  "<?xml version = \"1.0\" encoding=\"UTF-8\"?>\n<a/>"].all (Xml.parse · |>.toOption.isSome)

-- the reader rejects undeclared prefixes, external DTD subsets and recursive entities
#guard (Xml.parse "<p:a/>").toOption.isNone
#guard (Xml.parse "<!DOCTYPE a SYSTEM \"a.dtd\">\n<a/>").toOption.isNone
#guard (Xml.parse "<!DOCTYPE a [ <!ENTITY x \"&y;\"> <!ENTITY y \"&x;\"> ]>\n<a>&x;</a>").toOption.isNone

/-! ## RDF XML parsing -/

-- @tg: verifies:: [[openspec:rdf-xml#RDF XML parsing#Typed node with property attributes]] {level: unit}
#guard gives (doc "<ex:Person rdf:about=\"http://example.org/a\" ex:name=\"A\"/>")
  [T (ex "a") (.iri rdf.type) (ex "Person"), T (ex "a") (ex "name") (str "A")]

-- @tg: verifies:: [[openspec:rdf-xml#RDF XML parsing#Collections]] {level: unit}
#guard gives (doc "<rdf:Description rdf:about=\"http://example.org/s\"><ex:p rdf:parseType=\"Collection\"><rdf:Description rdf:about=\"http://example.org/x\"/><rdf:Description rdf:about=\"http://example.org/y\"/></ex:p></rdf:Description>")
  [T (ex "s") (ex "p") (bn "l1"), T (bn "l1") (.iri rdf.first) (ex "x"), T (bn "l1") (.iri rdf.rest) (bn "l2"),
   T (bn "l2") (.iri rdf.first) (ex "y"), T (bn "l2") (.iri rdf.rest) (.iri rdf.nil)]

-- @tg: verifies:: [[openspec:rdf-xml#RDF XML parsing#Duplicate rdf:ID is rejected]] {level: unit}
#guard rejects (doc "<rdf:Description rdf:ID=\"x\"/><rdf:Description rdf:ID=\"x\"/>") &&
  rejects (doc "<rdf:Description rdf:ID=\"x\"><ex:p rdf:ID=\"x\">v</ex:p></rdf:Description>")

-- Found by `leanrdf-fuzz` (add-differential-testing): an IRI formed from a namespace name and a
-- local name was not checked against RFC 3987, so a node element, property element or property
-- attribute could put an IRI with a space or a backslash into the graph.
-- @tg: verifies:: [[openspec:rdf-xml#RDF XML parsing]] {level: unit}
#guard rejects "<rdf:RDF xmlns:rdf=\"p: \"></rdf:RDF>" &&
  rejects (doc "<rdf:Description rdf:about=\"http://example.org/s\" xmlns:e=\"http://e/a b#\" e:p=\"v\"/>") &&
  rejects (doc "<rdf:Description rdf:about=\"http://example.org/s\"><e:p xmlns:e=\"p:\\\\\">v</e:p></rdf:Description>") &&
  rejects (doc "<e:C xmlns:e=\"http://e/{\" rdf:about=\"http://example.org/s\"/>") &&
  !rejects (doc "<e:C xmlns:e=\"http://e/é#\" rdf:about=\"http://example.org/s\" e:p=\"v\"/>")

-- @tg: verifies:: [[openspec:rdf-xml#RDF XML parsing#Generated blank nodes avoid document labels]] {level: unit}
#guard (parse? (doc "<rdf:Description rdf:nodeID=\"genid1\" ex:p=\"a\"/><rdf:Description ex:p=\"b\"/>")).any fun g =>
  decide (T (bn "genid1") (ex "p") (str "a") ∈ g) && !decide (T (bn "genid1") (ex "p") (str "b") ∈ g) && g.size == 2

/-! ## RDF 1.2 additions -/

private def annotated (attr : String) : String :=
  s!"<rdf:Description rdf:about=\"http://example.org/a\"><ex:p rdf:resource=\"http://example.org/b\" {attr}/></rdf:Description>"

private def tripleElt : String :=
  "<rdf:Description rdf:about=\"http://example.org/a\"><ex:p rdf:parseType=\"Triple\"><rdf:Description rdf:about=\"http://example.org/s\"><ex:q rdf:resource=\"http://example.org/o\"/></rdf:Description></ex:p></rdf:Description>"

private def v12 : String := "rdf:version=\"1.2\""

-- @tg: verifies:: [[openspec:rdf-xml#RDF 1.2 additions to RDF XML#An annotated property element]] {level: unit}
#guard gives (doc (annotated "rdf:annotationNodeID=\"r\"") v12)
  [T (ex "a") (ex "p") (ex "b"), T (bn "r") (.iri rdf.reifies) (tt (ex "a") (ex "p") (ex "b"))]

-- @tg: verifies:: [[openspec:rdf-xml#RDF 1.2 additions to RDF XML#An IRI reifier]] {level: unit}
#guard gives (doc (annotated "rdf:annotation=\"http://example.org/r\"") v12)
  [T (ex "a") (ex "p") (ex "b"), T (ex "r") (.iri rdf.reifies) (tt (ex "a") (ex "p") (ex "b"))]

-- @tg: verifies:: [[openspec:rdf-xml#RDF 1.2 additions to RDF XML#A triple term from parseType Triple]] {level: unit}
#guard gives (doc tripleElt v12) [T (ex "a") (ex "p") (tt (ex "s") (ex "q") (ex "o"))]

-- @tg: verifies:: [[openspec:rdf-xml#RDF 1.2 additions to RDF XML#parseType Triple must hold one triple]] {level: unit}
#guard rejects (doc "<rdf:Description rdf:about=\"http://example.org/a\"><ex:p rdf:parseType=\"Triple\"><rdf:Description rdf:about=\"http://example.org/s\"><ex:q rdf:resource=\"http://example.org/o\"/><ex:q rdf:resource=\"http://example.org/o2\"/></rdf:Description></ex:p></rdf:Description>" v12)

private def arabic : String :=
  "<rdf:Description rdf:about=\"http://example.org/a\"><ex:p xml:lang=\"ar\" its:dir=\"rtl\">مرحبا</ex:p></rdf:Description>"

-- @tg: verifies:: [[openspec:rdf-xml#RDF 1.2 additions to RDF XML#A directional literal]] {level: unit}
#guard gives (doc arabic "rdf:version=\"1.2\" its:version=\"2.0\"")
  [T (ex "a") (ex "p") (.lit (.dirLang "مرحبا" "ar" .rtl))]

-- @tg: verifies:: [[openspec:rdf-xml#RDF 1.2 additions to RDF XML#Without an announcement parseType Triple is ignored]] {level: unit}
#guard gives (doc tripleElt) []

-- @tg: verifies:: [[openspec:rdf-xml#RDF 1.2 additions to RDF XML#A direction needs an announcement]] {level: unit}
#guard gives (doc arabic) [T (ex "a") (ex "p") (.lit (.lang "مرحبا" "ar"))]

-- @tg: verifies:: [[openspec:rdf-xml#RDF 1.2 additions to RDF XML#Annotations need no announcement]] {level: unit}
#guard gives (doc (annotated "rdf:annotation=\"http://example.org/r\""))
  [T (ex "a") (ex "p") (ex "b"), T (ex "r") (.iri rdf.reifies) (tt (ex "a") (ex "p") (ex "b"))]

-- `1.2-basic` reads `its:dir` but not triple terms
#guard gives (doc tripleElt "rdf:version=\"1.2-basic\"") []

end LeanRDF.Tests.RdfXmlParse
