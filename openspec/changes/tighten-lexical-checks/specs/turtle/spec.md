## ADDED Requirements

### Requirement: Lexical checks in Turtle and TriG
The Turtle and TriG parsers SHALL reject, with a `ParseError` that names it, an IRI that `Rfc3987.isAbsoluteIri` rejects after resolution against the base, and a language tag that `Bcp47.isWellFormed` rejects. The W3C Turtle and TriG suites, RDF 1.1 and RDF 1.2, SHALL keep passing.

#### Scenario: A resolved IRI is checked
- **WHEN** `@base <http://example/> . <a%zz> <p> <o> .` is parsed
- **THEN** it returns a `ParseError` that names `http://example/a%zz`

#### Scenario: A malformed tag in Turtle is rejected
- **WHEN** `<http://example/s> <http://example/p> "x"@en-a-b .` is parsed as Turtle
- **THEN** it returns a `ParseError` that names the tag

#### Scenario: The W3C Turtle and TriG suites still pass
- **WHEN** the RDF 1.1 and RDF 1.2 Turtle and TriG suites run
- **THEN** every positive syntax test parses, every negative one is rejected, and every evaluation test gives its expected graph
