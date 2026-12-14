#!/bin/sh
# Smoke-test a release tarball where no Lean toolchain can be found: unpack it in a fresh
# directory outside the repository, copy a few example files there, and run every executable
# with an empty environment and PATH=/usr/bin:/bin.
# Usage: scripts/dist-smoke.sh dist/leanrdf-VERSION-OS-ARCH.tar.gz
# @tg: verifies:: [[openspec:distribution#No Lean toolchain needed#The executables run with an empty environment]] {level: e2e}
# @tg: verifies:: [[openspec:distribution#Release tarball#Checksums cover every file]] {level: e2e}
# @tg: verifies:: [[openspec:distribution#Release executables#The eight executables are staged]] {level: e2e}
set -eu
ROOT=$(cd "$(dirname "$0")/.." && pwd)
TARBALL=$(cd "$(dirname "${1:?usage: scripts/dist-smoke.sh TARBALL}")" && pwd)/$(basename "$1")
WORK=$(mktemp -d "${TMPDIR:-/tmp}/leanrdf-smoke.XXXXXX")
trap 'rm -rf "$WORK"' EXIT
cd "$WORK"
tar -xzf "$TARBALL"
DIR=$(echo leanrdf-*)
(cd "$DIR" && if command -v sha256sum >/dev/null; then sha256sum -c --quiet SHA256SUMS; else shasum -a 256 -c --quiet SHA256SUMS; fi)
names=$(cd "$DIR/bin" && ls | tr '\n' ' ')
[ "$names" = "leanrdf-check leanrdf-decide leanrdf-gate leanrdf-mcp leanrdf-policy leanrdf-sg leanrdf-shacl leanrdf-sparql " ] \
  || { echo "smoke: bin/ holds $names" >&2; exit 1; }
mkdir data
cp "$ROOT"/examples/certificate-check/university.nt "$ROOT"/examples/certificate-check/query-kurt-person.nt \
   "$ROOT"/examples/certificate-check/kurt-person.json "$ROOT"/examples/countermodels/pets.nt \
   "$ROOT"/examples/countermodels/query-tom-dog.nt "$ROOT"/examples/shacl-employees/invalid.ttl \
   "$ROOT"/examples/shacl-employees/shapes.ttl "$ROOT"/examples/sparql-library/library.ttl data/

run() { env -i PATH=/usr/bin:/bin HOME="$WORK" "$@"; }
if run sh -c 'command -v lean || command -v lake || command -v elan' >/dev/null; then
  echo "smoke: a Lean toolchain is on the test PATH" >&2; exit 1
fi
expect() {  # expect CODE VERDICT CMD...: the exit code and the "verdict" of the JSON output
  code=$1 verdict=$2; shift 2
  set +e; out=$(run "$@"); got=$?; set -e
  case "$out" in *"\"verdict\":\"$verdict\""*) ;; *) echo "smoke: $1: no verdict $verdict in: $out" >&2; exit 1 ;; esac
  [ "$got" = "$code" ] || { echo "smoke: $1: exit $got, expected $code" >&2; exit 1; }
  echo "ok   $(basename "$1") $verdict (exit $code)"
}
B="$DIR/bin"
for exe in "$B"/*; do
  # every executable starts and answers a usage error or its help without a toolchain
  # (leanrdf-mcp serves standard input until its end)
  set +e; run "$exe" --help </dev/null >/dev/null 2>&1; code=$?; set -e
  [ "$code" -le 3 ] || { echo "smoke: $exe --help exited $code" >&2; exit 1; }
done
expect 0 proven "$B/leanrdf-check" --data data/university.nt --query data/query-kurt-person.nt --cert data/kurt-person.json --json
expect 5 refuted "$B/leanrdf-decide" --data data/pets.nt --query data/query-tom-dog.nt --json
expect 1 rejected "$B/leanrdf-shacl" validate --data data/invalid.ttl --shapes data/shapes.ttl --json
expect 0 proven "$B/leanrdf-sparql" query --location data/library.ttl --query 'SELECT ?s WHERE { ?s ?p ?o } LIMIT 1' --json
expect 3 input-error "$B/leanrdf-check" --data data/missing.nt --query data/query-kurt-person.nt --cert data/kurt-person.json --json
out=$(printf '%s\n' \
  '{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"protocolVersion":"2025-06-18","capabilities":{},"clientInfo":{"name":"smoke","version":"1"}}}' \
  '{"jsonrpc":"2.0","method":"notifications/initialized"}' \
  '{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{"name":"check","arguments":{"data":"data/university.nt","query":"data/query-kurt-person.nt","cert":"data/kurt-person.json"}}}' \
  | run "$B/leanrdf-mcp" 2>/dev/null)
case "$out" in *'"serverInfo"'*'"name":"leanrdf-mcp"'*'\"verdict\":\"proven\"'*) ;; *) echo "smoke: MCP session failed: $out" >&2; exit 1 ;; esac
echo "ok   leanrdf-mcp initialize and tools/call check"
echo "smoke: $DIR ok"
