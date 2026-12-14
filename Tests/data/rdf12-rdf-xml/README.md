# W3C RDF 1.2 RDF/XML tests

Copied verbatim from https://github.com/w3c/rdf-tests, directory `rdf/rdf12/rdf-xml/eval`, commit
`5a757a566e106f930935714f77ed818a96070d16` (2026-12-08), for RDF 1.2 XML Syntax as of the Working
Draft of 10 December 2026. `W3C-README.md` is the suite's own README; its implementation reports
are not vendored. Licensed under the W3C test suite dual licence, see `LICENSE.md`.

29 evaluation tests and 2 negative syntax tests. Each test's base IRI is
`https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-xml/eval/` followed by the file name. The top
manifest only includes `eval/manifest.ttl` and is not vendored. `eval/index.txt` is generated from
`eval/manifest.ttl` by `scripts/w3c-index.py`; do not edit it by hand. `Tests/RdfXml/W3C12.lean`
runs every entry on `lake test`.
