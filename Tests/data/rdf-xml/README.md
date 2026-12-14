# W3C RDF 1.1 RDF/XML tests

Copied verbatim from https://github.com/w3c/rdf-tests, directory `rdf/rdf11/rdf-xml`, commit
`5a757a566e106f930935714f77ed818a96070d16` (2026-12-08). Only the test data, the manifest and the
suite's README (`W3C-README.md`) are vendored; the conversion script, the implementation reports
and the archives are not. Licensed under the W3C test suite dual licence, see `LICENSE.md`.

126 evaluation tests and 40 negative syntax tests. Each test's base IRI is
`https://w3c.github.io/rdf-tests/rdf/rdf11/rdf-xml/` (`mf:assumedTestBase`) followed by the file
name. `index.txt` is generated from `manifest.ttl` by `scripts/w3c-index.py`; do not edit it by
hand. Each line is `negative FILE` or `eval FILE RESULT`. `Tests/RdfXml/W3C.lean` runs every
entry on `lake test`.
