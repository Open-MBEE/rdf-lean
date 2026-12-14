## Why

LeanRDF reads N-Triples, N-Quads, Turtle and TriG, and no RDF/XML. This has three costs today:
- The whole W3C SPARQL skip list (`sparql/SparqlTests/data/skip.txt`) is the 10 subquery tests `subquery/subquery01` to `subquery10`, with reason `rdfxml`, because their data is RDF/XML. `parseGraph` and `readExpected` in `SparqlTests/W3C.lean` return `.error "rdfxml"` for `.rdf` files.
- `sparql/diff-report.md` lists the same 10 tests as "not compared" with oxilite ("data in RDF/XML").
- The OWL 2 test suite is RDF/XML, and [[decisions#W3C inconsistency tests selected by the clash search]] converts it offline for that reason.

This change adds a namespace-aware XML reader and an RDF/XML parser to the core package, checked on the W3C RDF/XML suites. It then reads the 10 subqueries in the W3C run and in the differential run. It was split from `complete-sparql-datasets`, which keeps the `FROM` and `FROM NAMED` part.

## What Changes

- A new XML reader in the core package, `LeanRDF.Xml` (new, `LeanRDF/Parse/Xml/Reader.lean`): XML 1.0 with namespaces, entity and character references, CDATA, comments, processing instructions, `xml:lang`, `xml:base`, and internal `DOCTYPE` entities. External entities and external DTD subsets are rejected.
- A new RDF/XML parser, `LeanRDF.RdfXml.parse src base` (new, `LeanRDF/Parse/RdfXml/Parser.lean`), by the grammar of RDF 1.1 XML Syntax §7.
- The RDF 1.2 XML Syntax productions (W3C Working Draft of 10 December 2026):
  - `rdf:parseType="Triple"`: the content is one triple, and the property's object is that triple as a triple term, not asserted;
  - `rdf:annotation` (IRI) and `rdf:annotationNodeID` (blank node) on a property element: the triple is asserted, and the reifier gets `rdf:reifies` the triple term (RDF 1.2 XML Syntax §2.20, the property-element productions of §6.2, §6.2.26, §6.2.27);
  - `its:dir` (`ltr` or `rtl`, ITS namespace `http://www.w3.org/2005/11/its`, with `its:version="2.0"`) for a base direction.
- The `rdf:version` announcement is a gate for two of these productions, not only a hint: `its:dir` is read from `1.2-basic`, `rdf:parseType="Triple"` from `1.2`. Without an announcement, or under `1.1`, `its:dir` gives no direction and a `rdf:parseType="Triple"` property element is ignored. Annotations are read in every document. Both follow the W3C RDF 1.2 RDF/XML suite (`rdf12-xml-tt-01`, `rdf12-xml-dir-02`, `rdf12-xml-an-*`), which overrode the first design (an XML literal for `parseType="Triple"`, annotations gated).
- The W3C RDF 1.1 and RDF 1.2 RDF/XML suites are vendored in `Tests/data/rdf-xml/` and `Tests/data/rdf12-rdf-xml/` and run on `lake test`.
- `leanrdf-sparql query` reads `.rdf` files. The W3C SPARQL run reads `.rdf` data and results with `RdfXml.parse`; the `rdfxml` skip reason is removed, and the skip list becomes empty.
- `scripts/SparqlDiff.lean` reads RDF/XML data, and the 10 subqueries are compared with oxilite.

## Capabilities

### New Capabilities

- `rdf-xml`: the XML reader, RDF/XML parsing by the RDF 1.1 grammar, the RDF 1.2 productions under the version gate, and W3C conformance.

### Modified Capabilities

- `sparql-syntax`: the command line reads RDF/XML, the W3C run has no `rdfxml` skip reason, and the differential run compares the RDF/XML subqueries.

## Impact

**Roadmap:** Ontology/verification track, item V6a (the RDF/XML part, split from `complete-sparql-datasets`). No dependency on other changes. `complete-sparql-datasets` modifies the same `sparql-syntax` requirements (`SPARQL command line`, `Differential run against oxilite`) and is written over this change's text, so it is archived after this one. `add-differential-testing` (V5) can add RDF/XML to its fuzzed parsers once this lands.

**Code:**
- core: `LeanRDF/Parse/Xml/Reader.lean` (new), `LeanRDF/Parse/RdfXml/Parser.lean` (new), `LeanRDF.lean` imports, `Tests/RdfXml/{Parse,W3C,W3C12}.lean` (new), `Tests/data/rdf-xml/`, `Tests/data/rdf12-rdf-xml/` (vendored, with their licence);
- sparql: `Run.lean` (`loadDataset` with `.rdf`), `SparqlTests/W3C.lean`, `SparqlTests/data/skip.txt`;
- `scripts/SparqlDiff.lean`, `sparql/diff-report.md`;
- docs: `site/content/docs/sparql.md`, `site/content/docs/testing.md`, the V6a row of `docs/ROADMAP.md`.

**tg.md sections touched:**
- binding decisions: [[decisions#Dependency-free core package]], [[decisions#Recursive-descent N-Triples parser]], [[decisions#SPARQL syntax, extensions and the W3C suite]], [[decisions#Version announcements are hints]], [[decisions#LeanRDF is the proof layer for oxilite]];
- binding constraints: [[constraints#RFC 3986 reference resolution]], [[constraints#Lake requires per package]];
- amended decisions: [[decisions#Version announcements are hints]] (now for Turtle and TriG only), [[decisions#SPARQL syntax, extensions and the W3C suite]] (no `rdfxml` skips, the subqueries compared) and [[decisions#W3C inconsistency tests selected by the clash search]], whose "LeanRDF reads no RDF/XML" no longer holds;
- new decisions: *RDF/XML in the core package on its own XML reader*, *The version announcement gates RDF 1.2 in RDF/XML*;
- new constraints: *RDF/XML grammar* (RDF 1.1 XML Syntax §7, RDF 1.2 XML Syntax), *XML 1.0 and Namespaces in XML*;
- new simplification: *XML literals without full exclusive canonicalization*, if any W3C `parseType="Literal"` test needs more than the subset implemented.

**Requirements:**
- added: [[openspec:rdf-xml#XML reader]], [[openspec:rdf-xml#RDF XML parsing]], [[openspec:rdf-xml#RDF 1.2 additions to RDF XML]], [[openspec:rdf-xml#RDF XML W3C conformance]];
- modified: [[openspec:sparql-syntax#SPARQL command line]], [[openspec:sparql-syntax#SPARQL W3C conformance]], [[openspec:sparql-syntax#Differential run against oxilite]];
- unchanged and relied on: [[openspec:turtle#IRI resolution]].
