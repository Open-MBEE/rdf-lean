#!/bin/sh
# Build the library and the test library of every proven package in its own directory, so that
# `trust/` (which imports all of them through `TrustAll`) finds them built. Test modules read
# their data relative to their package directory at build time, so they cannot be built from
# `trust/`. Used by the `trust` CI job and by scripts/toolchain.sh.
set -eu
ROOT=$(cd "$(dirname "$0")/.." && pwd)
for spec in .:Tests owl:OwlTests sparql:SparqlTests shacl:ShaclTests statements:StatementsTests \
            check:CheckTests gate:GateTests decide:DecideTests; do
  dir=${spec%%:*}; tests=${spec#*:}
  echo "== $dir: build and $tests"
  (cd "$ROOT/$dir" && lake build && lake build "$tests")
done
