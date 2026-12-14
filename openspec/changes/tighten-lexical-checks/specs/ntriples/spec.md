## ADDED Requirements

### Requirement: Lexical checks in N-Triples and N-Quads
The N-Triples and N-Quads parsers SHALL reject an IRI that `Rfc3987.isAbsoluteIri` rejects and a language tag that `Bcp47.isWellFormed` rejects, with a `ParseError` that names the IRI or tag. The canonical serializers SHALL refuse to write them. The W3C N-Triples and N-Quads suites SHALL keep passing.

#### Scenario: A lone singleton in a tag is rejected
- **WHEN** `<http://example/s> <http://example/p> "x"@en-a-b .` is parsed
- **THEN** it returns a `ParseError` that names the tag `en-a-b`

#### Scenario: A malformed percent escape is rejected
- **WHEN** `<http://example/%zz> <http://example/p> <http://example/o> .` is parsed
- **THEN** it returns a `ParseError` that names the IRI

#### Scenario: The serializer refuses a malformed tag
- **WHEN** a graph with `Literal.lang "x" "en-a-b"`, built by API, is serialized
- **THEN** serialization fails with a message that names the tag

#### Scenario: The W3C suites still pass
- **WHEN** the RDF 1.1 and RDF 1.2 N-Triples and N-Quads suites run
- **THEN** every positive test parses and every negative test is rejected
