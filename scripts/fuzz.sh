#!/bin/sh
# Differential fuzzing of LeanRDF against oxilite, and certificate mutation testing.
# Usage: scripts/fuzz.sh OXILITE [--seed S] [--cases N] [--format F] [--case K] [--exclude P]...
#        scripts/fuzz.sh OXILITE --record
# Runs `leanrdf-fuzz parsers --oxilite OXILITE` and `leanrdf-fuzz certs` with the same options,
# writes fuzz/report.md and fuzz/report-certs.md, and keeps each unclassified failure, minimized,
# under fuzz/corpus/ (--save). With --record, it records oxilite's outcomes on the fixtures of
# fuzz/FuzzTests/data/fixtures and on the case of the command-line scenario into
# fuzz/FuzzTests/data/oxilite.json, for the replay tests of `lake test`.
# Exit status: 0 when no unclassified failure was found, 1 otherwise.
# @tg: verifies:: [[openspec:differential-testing#Fuzzing CI budget#The weekly run uploads its report]] {level: e2e}
set -eu
OXILITE=${1:?usage: scripts/fuzz.sh OXILITE [--seed S] [--cases N] [--format F] [--case K] [--exclude P]... | --record}
shift
case "$OXILITE" in /*) ;; *) OXILITE="$(pwd)/$OXILITE" ;; esac
cd "$(dirname "$0")/../fuzz"
lake build leanrdf-fuzz >/dev/null
FUZZ=.lake/build/bin/leanrdf-fuzz
if [ "${1:-}" = "--record" ]; then
  "$FUZZ" record --oxilite "$OXILITE" --record FuzzTests/data/oxilite.json
  "$FUZZ" parsers --oxilite "$OXILITE" --record FuzzTests/data/oxilite.json \
    --seed 202650 --format trig --case 17 --no-minimize
  exit 0
fi
status=0
"$FUZZ" parsers --oxilite "$OXILITE" --save --report report.md "$@" || status=1
# the certificate cases take no --format
certs_args=""
skip=""
for a in "$@"; do
  if [ -n "$skip" ]; then skip=""; continue; fi
  case "$a" in --format) skip=1 ;; *) certs_args="$certs_args $a" ;; esac
done
# shellcheck disable=SC2086
"$FUZZ" certs --save --report report-certs.md $certs_args || status=1
exit $status
