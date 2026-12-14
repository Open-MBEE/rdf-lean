#!/usr/bin/env bash
# A disagreement fails the `datalog` job: a list that expects CertifyingDatalog to accept the
# fake fact of owl-fake-fact.json makes check-corpus.sh exit 1 and print the certificate, the
# export and CertifyingDatalog's output.
# @tg: verifies:: [[openspec:certificate-check#Datalog cross-check of the corpus#A disagreement fails the job]] {level: integration}
set -uo pipefail
here=$(cd "$(dirname "$0")" && pwd)
tsv=$(mktemp)
trap 'rm -f "$tsv"' EXIT
printf 'owl\tcheck/CheckTests/data/owl.nt\tcheck/CheckTests/data/owl-fake-fact.json\tagree\n' > "$tsv"
out=$("$here/check-corpus.sh" --tsv "$tsv" 2>&1)
code=$?
for want in "FAIL     expected agree, CertifyingDatalog says reject" "--- certificate" "--- export" "--- CertifyingDatalog"; do
  if [[ "$out" != *"$want"* ]]; then echo "missing \`$want\` in:"; echo "$out"; exit 1; fi
done
[[ $code == 1 ]] || { echo "check-corpus.sh exited $code on a disagreement, not 1"; exit 1; }
echo "a disagreement fails the job: ok"
