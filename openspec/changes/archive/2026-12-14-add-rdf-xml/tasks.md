## 1. XML and RDF/XML in the core

- [x] 1.1 `LeanRDF/Parse/Xml/Reader.lean` (new): `LeanRDF.Xml.parse`, namespace resolution, entity and character references, CDATA, comments, processing instructions, internal `DOCTYPE` entities, rejection of external entities, line and column in errors; no new `require`; annotate with `@tg: implements:: [[openspec:rdf-xml#XML reader]]`
- [x] 1.2 `LeanRDF/Parse/RdfXml/Parser.lean` (new): `LeanRDF.RdfXml.parse src base` by RDF 1.1 XML Syntax §7, unknown parse types read as `Literal`, IRIs through `LeanRDF.Turtle.resolve`, literals through the Core smart constructors, generated blank nodes that avoid document labels, `rdf:ID` uniqueness, and the XML-literal canonicalization needed by the suite; annotate `[[openspec:rdf-xml#RDF XML parsing]]`
- [x] 1.3 The RDF 1.2 productions: the in-scope `rdf:version` gate (`1.2-basic` for `its:dir`, `1.2` or another value for `rdf:parseType="Triple"`, which is ignored without it), `rdf:parseType="Triple"` with its one-triple check, `rdf:annotation` and `rdf:annotationNodeID` (in every document, as the W3C suite reads them) emitting the asserted triple and `a rdf:reifies t`, `its:dir` with `its:version`; checked against the RDF 1.2 XML Syntax current at implementation time; annotate `[[openspec:rdf-xml#RDF 1.2 additions to RDF XML]]`
- [x] 1.4 Vendor the W3C RDF 1.1 and RDF 1.2 RDF/XML suites in `Tests/data/rdf-xml/` and `Tests/data/rdf12-rdf-xml/` with their licence and index (`scripts/w3c-index.py`); `Tests/RdfXml/W3C.lean` and `W3C12.lean` with a skip list allowing only `xml-c14n`; annotate `[[openspec:rdf-xml#RDF XML W3C conformance]]`

## 2. SPARQL command line, W3C run and differential run

- [x] 2.1 `sparql/LeanRDFSparql/Run.lean`: `loadDataset` reads `.rdf` with `RdfXml.parse`; annotate `[[openspec:sparql-syntax#SPARQL command line]]`
- [x] 2.2 `SparqlTests/W3C.lean`: `parseGraph` and `readExpected` read `.rdf` with `RdfXml.parse`; remove `rdfxml` from `allowedReasons` and the ten lines from `data/skip.txt`; annotate `[[openspec:sparql-syntax#SPARQL W3C conformance]]`
- [x] 2.3 `scripts/SparqlDiff.lean`: read RDF/XML data and drop the "data in RDF/XML" exit; regenerate `sparql/diff-report.md` with oxilite; annotate `[[openspec:sparql-syntax#Differential run against oxilite]]`

## 3. Tests

- [x] 3.1 `Tests/RdfXml/Parse.lean` (new): one test per scenario of `XML reader`, `RDF XML parsing` and `RDF 1.2 additions to RDF XML`, each with `@tg: verifies:: [[openspec:rdf-xml#<Requirement>#<Scenario>]]` directly above it; annotate the two W3C runs with the scenarios of `[[openspec:rdf-xml#RDF XML W3C conformance]]`
- [x] 3.2 A command-line test for RDF/XML data, the W3C subquery scenario and the report scenarios, each with `@tg: verifies:: [[openspec:sparql-syntax#<Requirement>#<Scenario>]]`
- [x] 3.3 No theorem is added, so no axiom is pinned; check that `Tests/Core/Axioms.lean` is unchanged

## 4. tg.md and docs

- [x] 4.1 Record the decisions *RDF/XML in the core package on its own XML reader* and *The version announcement gates RDF 1.2 in RDF/XML* in `tg.md/decisions.md`, with `- motivated_by::` edges to [[decisions#Dependency-free core package]], [[decisions#Recursive-descent N-Triples parser]] and the new *RDF/XML grammar* constraint, `- amends:: [[decisions#Version announcements are hints]]` from the second, and `- introduced_by::` the change
- [x] 4.2 Add the Constraints *RDF/XML grammar* and *XML 1.0 and Namespaces in XML* to `tg.md/constraints.md`, each with `source:` and `- constrains::` edges to the requirements named in the design
- [x] 4.3 Update [[decisions#SPARQL syntax, extensions and the W3C suite]] (no `rdfxml` skips, new counts) and [[decisions#W3C inconsistency tests selected by the clash search]] (LeanRDF now reads RDF/XML; the offline conversion stays until a follow-up), each with `- changed_by::` the change
- [x] 4.4 `tg.md/simplifications.md`: no section is removed, since none records RDF/XML; add *XML literals without full exclusive canonicalization* (`source:: RDF 1.1 XML Syntax §7.2.17`, `impact:: scope`, `- deviates_from::` the *RDF/XML grammar* constraint) only if a W3C test is skipped with `xml-c14n`
- [x] 4.5 Add a section on RDF/XML to the file that explains the parsers, with `rdf-xml` in its `openspec:` frontmatter; add `add-rdf-xml` to `tg.md/changes.md`; update `site/content/docs/sparql.md`, `site/content/docs/testing.md` and the V6 row of `docs/ROADMAP.md`
- [x] 4.6 Run `tg check`, `tg ontology check`, `tg trace rdf-xml --gaps` and `tg trace sparql-syntax --gaps`, and close every gap
