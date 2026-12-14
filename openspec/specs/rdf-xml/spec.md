# rdf-xml Specification

## Purpose

Reading RDF/XML (RDF 1.1 XML Syntax with the RDF 1.2 productions) into graphs, on a hand-written XML reader in the core package, tested on the W3C RDF/XML suites.

## Requirements

### Requirement: XML reader
`LeanRDF.Xml.parse src` SHALL read an XML 1.0 document into elements with namespace-resolved names, attributes and text, handling character and predefined entity references, CDATA, comments, processing instructions, `xml:lang`, `xml:base` and internal general entities of a `DOCTYPE`. It SHALL reject ill-formed XML, undeclared prefixes and external entities with a `ParseError` carrying the line and column. The core SHALL stay dependency-free.

#### Scenario: Entities from the internal subset
- **WHEN** a document with `<!DOCTYPE rdf:RDF [ <!ENTITY ex "http://example.org/"> ]>` and `rdf:about="&ex;a"` is read
- **THEN** the attribute value is `http://example.org/a`

#### Scenario: Ill-formed XML is rejected
- **WHEN** a document whose third line closes `</a>` inside an open `<b>` is read
- **THEN** the result is a `ParseError` reporting line 3

#### Scenario: External entities are rejected
- **WHEN** a document declares `<!ENTITY x SYSTEM "file:///etc/passwd">` and uses `&x;`
- **THEN** the result is a `ParseError`, and no file is read

### Requirement: RDF XML parsing
`LeanRDF.RdfXml.parse src base` SHALL build the graph of an RDF/XML document by the grammar of RDF 1.1 XML Syntax §7: node and property elements, `rdf:about`, `rdf:ID`, `rdf:nodeID`, typed nodes, property attributes, `rdf:resource`, `rdf:datatype`, `rdf:li`, reification by `rdf:ID`, and `rdf:parseType` `Resource`, `Literal` and `Collection`. IRIs SHALL be resolved by RFC 3986 §5.2 against `xml:base` or `base`.

#### Scenario: Typed node with property attributes
- **WHEN** `<ex:Person rdf:about="http://example.org/a" ex:name="A"/>` is parsed inside `rdf:RDF`
- **THEN** the graph is `ex:a rdf:type ex:Person` and `ex:a ex:name "A"`

#### Scenario: Collections
- **WHEN** a property element with `rdf:parseType="Collection"` holding two node elements is parsed
- **THEN** the object is an `rdf:first`/`rdf:rest` list of the two nodes ending in `rdf:nil`

#### Scenario: Duplicate rdf:ID is rejected
- **WHEN** two elements use `rdf:ID="x"` against the same base
- **THEN** the result is a `ParseError`

#### Scenario: Generated blank nodes avoid document labels
- **WHEN** a document uses `rdf:nodeID="genid1"` and an anonymous node element
- **THEN** the document's `_:genid1` is kept, and the anonymous node gets another label

### Requirement: RDF 1.2 additions to RDF XML
`RdfXml.parse` SHALL read the RDF 1.2 XML Syntax productions: `rdf:parseType="Triple"` giving a triple term, `rdf:annotation` and `rdf:annotationNodeID` giving a reifier, and `its:dir` giving a base direction. As the W3C RDF 1.2 RDF/XML suite does, it SHALL read annotations in every document, `its:dir` only under an in-scope `rdf:version` of `1.2-basic` or above, and `rdf:parseType="Triple"` only under `1.2` or a higher value, ignoring the property element otherwise.

#### Scenario: An annotated property element
- **WHEN** under `rdf:version="1.2"`, a property element `ex:p` with `rdf:resource="http://example.org/b"` and `rdf:annotationNodeID="r"` is parsed on subject `ex:a`
- **THEN** the graph has `ex:a ex:p ex:b` and `_:r rdf:reifies <<( ex:a ex:p ex:b )>>`

#### Scenario: An IRI reifier
- **WHEN** under `rdf:version="1.2"`, the same property element carries `rdf:annotation="http://example.org/r"` instead
- **THEN** the graph has `ex:a ex:p ex:b` and `ex:r rdf:reifies <<( ex:a ex:p ex:b )>>`

#### Scenario: A triple term from parseType Triple
- **WHEN** under `rdf:version="1.2"`, `<ex:p rdf:parseType="Triple"><rdf:Description rdf:about="http://example.org/s"><ex:q rdf:resource="http://example.org/o"/></rdf:Description></ex:p>` is parsed on subject `ex:a`
- **THEN** the graph is exactly `ex:a ex:p <<( ex:s ex:q ex:o )>>`, and `ex:s ex:q ex:o` is not asserted

#### Scenario: parseType Triple must hold one triple
- **WHEN** under `rdf:version="1.2"`, an `rdf:parseType="Triple"` element whose content gives two triples is parsed
- **THEN** the result is a `ParseError`

#### Scenario: A directional literal
- **WHEN** under `rdf:version="1.2"` and `its:version="2.0"`, `<ex:p xml:lang="ar" its:dir="rtl">مرحبا</ex:p>` is parsed
- **THEN** the object is a directional language-tagged string with tag `ar` and direction `rtl`

#### Scenario: Without an announcement parseType Triple is ignored
- **WHEN** the `parseType="Triple"` element above is parsed with no `rdf:version` in scope
- **THEN** the graph is empty: neither the triple term nor `ex:s ex:q ex:o` is in it

#### Scenario: A direction needs an announcement
- **WHEN** `<ex:p xml:lang="ar" its:dir="rtl">مرحبا</ex:p>` is parsed with no `rdf:version` in scope
- **THEN** the object is the language-tagged string with tag `ar` and no direction

#### Scenario: Annotations need no announcement
- **WHEN** the property element of `An IRI reifier` is parsed with no `rdf:version` in scope
- **THEN** the graph has `ex:a ex:p ex:b` and `ex:r rdf:reifies <<( ex:a ex:p ex:b )>>`

#### Scenario: RDF 1.1 documents are unchanged
- **WHEN** a document of the RDF 1.1 RDF/XML suite, which has no `rdf:version`, is parsed
- **THEN** the graph is the one the RDF 1.1 grammar gives

### Requirement: RDF XML W3C conformance
`lake test` SHALL run the W3C RDF 1.1 and RDF 1.2 RDF/XML suites vendored in `Tests/data/rdf-xml/` and `Tests/data/rdf12-rdf-xml/`: every positive test SHALL give a graph isomorphic to its expected N-Triples, and every negative test SHALL be rejected, unless a skip list names it with the reason `xml-c14n`. A listed test that passes SHALL fail the run.

#### Scenario: RDF 1.1 suite
- **WHEN** the RDF 1.1 RDF/XML manifest runs
- **THEN** every test not on the skip list passes, and the skip list has no passing test

#### Scenario: RDF 1.2 suite
- **WHEN** the RDF 1.2 RDF/XML manifest runs
- **THEN** every test not on the skip list passes, and the skip list has no passing test
