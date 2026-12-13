## Context

- The core package holds N-Triples, N-Quads, Turtle and TriG under `LeanRDF/Parse/`. They are hand-written recursive-descent parsers, with positions in errors and no dependencies. `LeanRDF.Turtle.resolve` implements RFC 3986 §5.2.
- The Turtle parser reads `@version` and `VERSION` and discards the label ([[decisions#Version announcements are hints]]).
- `leanrdf-sparql` has its own small XML reader (`XmlNode` in `Results.lean`) for SPARQL XML results. It has no namespaces and no DTD.
- `SparqlTests/W3C.lean`: `parseGraph` and `readExpected` return `.error "rdfxml"` for `.rdf` files. The skip list is the 10 subqueries, reason `rdfxml`.
- `scripts/SparqlDiff.lean` returns "not compared" for any test with RDF/XML data.
- RDF 1.2 XML Syntax (W3C Working Draft, 10 December 2026) adds:
  - `rdf:parseType="Triple"` (§2.19, production §6.2.19): the content MUST give a graph of one triple, and the property's object is `triple(s, p, o)`;
  - `rdf:annotation` and `rdf:annotationNodeID` (§2.20, productions §6.2.26 and §6.2.27): on a property element, the triple is asserted and then `a rdf:reifies t` is added, with `a` the reifier and `t` the triple term of the statement (for example §6.2.15). Both productions "MAY be ignored unless rdf:version is "1.2" or greater";
  - `its:dir` (§2.8, §5.1.2), in the ITS namespace `http://www.w3.org/2005/11/its`, with values `ltr` and `rtl`, from version `1.2-basic`; `its:version` SHOULD be `2.0`;
  - `rdf:version` (§3.1): RDF 1.2 features require an in-scope announcement with a value other than `1.1`; other behaviour for version values is undefined.

## Goals / Non-Goals

**Goals:**
- An RDF/XML reader that passes the W3C RDF 1.1 and RDF 1.2 RDF/XML suites, so that later work (the OWL 2 test suite, `leanrdf-check`, `leanrdf-shacl`) can read RDF/XML too.
- The 10 W3C SPARQL subqueries run and are compared with oxilite.

**Non-Goals:**
- Proofs about the XML or RDF/XML parsers. Like the other parsers, they are tested, not proven ([[decisions#Recursive-descent N-Triples parser]]).
- RDF/XML output.
- Moving `Results.lean`'s XML reader onto the new core reader.
- `.rdf` input in `leanrdf-check`, `leanrdf-shacl` and `leanrdf-gate`, and running the OWL 2 RDF/XML test suite directly. Both are follow-ups that this change enables.
- `FROM` and `FROM NAMED`; see `complete-sparql-datasets`.

## Decisions

### RDF/XML in the core package on its own XML reader

`LeanRDF.Xml` (new, `LeanRDF/Parse/Xml/Reader.lean`) reads XML 1.0 documents into elements with resolved namespace names. It handles:
- attributes, character and predefined entity references, CDATA, comments and processing instructions;
- `xml:lang` and `xml:base`;
- a `DOCTYPE` with internal general entity declarations, which RDF/XML files often use for namespace IRIs.

External entities and external DTD subsets are rejected.

`LeanRDF.RdfXml.parse src base` (new, `LeanRDF/Parse/RdfXml/Parser.lean`) builds a graph by the grammar of RDF 1.1 XML Syntax §7:
- node elements, `rdf:about`, `rdf:ID`, `rdf:nodeID`, typed nodes and property attributes;
- `rdf:resource`, `rdf:datatype`, `rdf:li`, and reification by `rdf:ID` on a property element;
- `rdf:parseType` `Resource`, `Literal` and `Collection`, and any other value read as `Literal` (§7.2.20);
- the RDF 1.2 productions, under the gate of the next decision.

IRIs are resolved with `LeanRDF.Turtle.resolve`, and literals are built with the Core smart constructors. Generated blank nodes avoid document labels, as in Turtle. Errors carry line and column. The XML literal of `parseType="Literal"` is written by the exclusive canonicalization needed by the W3C tests. A test that needs more is skipped with the reason `xml-c14n` and recorded as a simplification.

- **Alternative rejected:** put the reader in `leanrdf-sparql`, beside its XML results reader. The OWL 2 test suite is RDF/XML ([[decisions#W3C inconsistency tests selected by the clash search]] converts it offline for this reason), and `leanrdf-owl` does not require `leanrdf-sparql`.
- **Alternative rejected:** a new package `leanrdf-rdfxml`. It would be one more lakefile for a parser of the same kind as the four in core, and every user would need another `require` ([[constraints#Lake requires per package]]).
- **Alternative rejected:** bind an external XML library. It would break [[decisions#Dependency-free core package]].
- **Reason:** RDF/XML is an RDF concrete syntax like N-Triples, Turtle and TriG, which the core holds under `Parse`. A hand-written XML reader keeps the core free of dependencies. Motivated by [[decisions#Dependency-free core package]] and [[decisions#Recursive-descent N-Triples parser]].

### The version announcement gates RDF 1.2 in RDF/XML

The parser keeps the `rdf:version` in scope on each element, as it keeps `xml:lang` and `xml:base`:
- no announcement, or `1.1`: `its:dir` and `its:version` are ignored (W3C test `rdf12-xml-dir-02`), and a property element with `rdf:parseType="Triple"` is ignored, with its content (W3C test `rdf12-xml-tt-01`, "Ignored triple term", expects the empty graph);
- `1.2-basic`: `its:dir` is read; `rdf:parseType="Triple"` is not;
- `1.2`, or any other value: every RDF 1.2 production is read. §3.1 leaves other values undefined; reading them as `1.2` matches "1.2 or greater" in §6.2.26.

`rdf:annotation` and `rdf:annotationNodeID` are read in every document. §6.2.26 and §6.2.27 say they "MAY be ignored unless rdf:version is 1.2 or greater", so reading them always conforms, and the W3C RDF 1.2 suite requires it: its 17 annotation tests (`rdf12-xml-an-*`) carry no `rdf:version`.

The first version of this decision gated annotations too, and read an ungated `rdf:parseType="Triple"` as `Literal` by RDF 1.1 §7.2.20. The vendored W3C RDF 1.2 suite disagrees on both points; as the risk below says, the test wins.

`its:version` is read where `its:dir` is. An absent `its:version` is taken as `2.0` (§5.1.2); another value is a `ParseError`, since `its:dir` is defined only by ITS 2.0. An `its:dir` value other than `ltr`, `rtl` or the empty string is a `ParseError`.

- **Alternative rejected:** read the announcement as a hint, as Turtle does ([[decisions#Version announcements are hints]]). In Turtle, the RDF 1.2 syntax was not valid RDF 1.1, so reading it always changes no RDF 1.1 document. In RDF/XML, `rdf:parseType="Triple"` and `rdf:annotation` already have an RDF 1.1 reading, so an RDF 1.1 document would give another graph.
- **Reason:** every RDF 1.1 document of the W3C suite gives the RDF 1.1 graph, and every announced RDF 1.2 document gives the RDF 1.2 graph; where the suite reads an RDF 1.2 production without an announcement, the parser follows it. It narrows [[decisions#Version announcements are hints]] to Turtle and TriG; the new decision records this with an `amends` edge to it. Motivated by the new constraint *RDF/XML grammar* (§3.1, §6.2.26).

## Constraints

- New Constraint *RDF/XML grammar*: RDF 1.1 XML Syntax (W3C Recommendation, 25 February 2014) §2 and §7, and RDF 1.2 XML Syntax (W3C Working Draft, 10 December 2026) §2.8, §2.19, §2.20, §3.1, §5.1.2 and §6.2. It constrains [[openspec:rdf-xml#RDF XML parsing]] and [[openspec:rdf-xml#RDF 1.2 additions to RDF XML]] `{strength: must}`.
- New Constraint *XML 1.0 and Namespaces in XML*: XML 1.0 (Fifth Edition) §2 to §4, and Namespaces in XML 1.0. It constrains [[openspec:rdf-xml#XML reader]] `{strength: must}`.
- [[constraints#RFC 3986 reference resolution]] binds `xml:base`, `rdf:about` and `rdf:resource`.
- Until this change is archived, `tg check` does not resolve links from `tg.md/` to its requirements, so in `tg.md/constraints.md` the two new constraints point their `constrains` edges at the decisions that realize those requirements, and name the requirements in a `note`.

## Risks / Trade-offs

- **RDF/XML is a large grammar.** `rdf:ID` uniqueness, the reserved names, `rdf:li` numbering and the XML-literal canonicalization each have W3C negative tests. → The suite is vendored and run on every `lake test`, as for Turtle. A failure is either fixed or skipped with a named reason.
- **RDF 1.2 XML Syntax is a Working Draft.** Its productions or its version rules may change. → The RDF 1.2 suite is vendored at a fixed commit, and the requirement names that suite. A change in the draft is a later change here.
- **The gate may disagree with the W3C RDF 1.2 suite.** If a positive test uses an RDF 1.2 production without an announcement, the gate fails it. → The test wins: the decision is amended, as [[decisions#Version announcements are hints]] already does for Turtle. This happened for annotations and for an ungated `rdf:parseType="Triple"`; see the decision above.

## Open Questions

- Resolved: whether `1.2-basic` documents may carry `rdf:annotation`. Annotations are read in every document, as the W3C RDF 1.2 suite reads them.
