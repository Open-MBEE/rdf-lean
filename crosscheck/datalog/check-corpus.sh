#!/usr/bin/env bash
# The `datalog` CI job: export every certificate listed in check/CheckTests/data/datalog.tsv with
# `leanrdf-datalog`, run CertifyingDatalog on it (run.sh), and compare its verdict with the
# expected outcome: `agree` (CertifyingDatalog accepts, as LeanRDF's checker does), `reject` (a
# tampered certificate both checkers refuse) or `not-exportable: <reason>` (not run). Any other
# outcome fails the job, with the certificate, the export and CertifyingDatalog's output.
# Before running anything it checks the list itself: every row of corpus.tsv and every
# certificate of examples/certificate-check/ has a row, and every clash certificate is listed as
# `not-exportable: clash`.
#
# usage: crosscheck/datalog/check-corpus.sh [--tsv FILE]   (default check/CheckTests/data/datalog.tsv)
# @tg: implements:: [[openspec:certificate-check#Datalog cross-check of the corpus]]
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
tsv="$root/check/CheckTests/data/datalog.tsv"
listed=1
if [[ "${1:-}" == --tsv ]]; then tsv=$2; listed=0; fi
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

# @tg: verifies:: [[openspec:certificate-check#Datalog cross-check of the corpus#Clash certificates are listed as not exportable]] {level: integration}
check_list() {
  local bad=0 data=check/CheckTests/data
  while IFS=$'\t' read -r regime d q c _; do
    [[ -z "$regime" || "$regime" == \#* ]] && continue
    if ! grep -qF "$(printf '%s\t%s\t%s\t' "$regime" "$data/$d" "$data/$c")" "$tsv"; then
      echo "datalog.tsv lacks the corpus row: $regime $d $c"; bad=1
    fi
  done < "$root/$data/corpus.tsv"
  for c in "$root"/examples/certificate-check/*.json "$root"/$data/*countermodel*.json; do
    grep -qF "${c#$root/}" "$tsv" || { echo "datalog.tsv lacks ${c#$root/}"; bad=1; }
  done
  while IFS=$'\t' read -r regime d c expected _; do
    [[ -z "$regime" || "$regime" == \#* ]] && continue
    if [[ -f "$root/$c" ]] && grep -q '"clash"' "$root/$c" && [[ "$expected" != "not-exportable: clash" ]]; then
      echo "a clash certificate must be not-exportable: clash: $c"; bad=1
    fi
  done < "$tsv"
  return $bad
}
if [[ $listed == 1 ]]; then check_list; fi

(cd "$root/check" && lake build leanrdf-datalog >/dev/null)
datalog="$root/check/.lake/build/bin/leanrdf-datalog"

fail=0; agree=0; reject=0; skipped=0
while IFS=$'\t' read -r regime data cert expected axioms; do
  [[ -z "$regime" || "$regime" == \#* ]] && continue
  if [[ "$expected" == not-exportable:* ]]; then
    skipped=$((skipped + 1))
    continue
  fi
  out="$work/$(basename "$cert" .json)-$(basename "$data" .nt).json"
  # a fifth column: the domain rules the certificate rests on (--axioms)
  ax=(); [[ -n "${axioms:-}" ]] && ax=(--axioms "$root/$axioms")
  "$datalog" --rules "$regime" --data "$root/$data" --cert "$root/$cert" "${ax[@]+"${ax[@]}"}" --out "$out"
  if log=$("$root/crosscheck/datalog/run.sh" "$out" 2>&1); then got=agree; else got=reject; fi
  # @tg: verifies:: [[openspec:certificate-check#Datalog cross-check of the corpus#An accepted certificate is accepted by CertifyingDatalog]] {level: integration}
  # @tg: verifies:: [[openspec:certificate-check#Datalog cross-check of the corpus#A fake fact is rejected by both checkers]] {level: integration}
  if [[ "$got" == "$expected" ]]; then
    [[ "$got" == agree ]] && agree=$((agree + 1)) || reject=$((reject + 1))
    echo "ok       $expected  $regime $data $cert"
  else
    # @tg: verifies:: [[openspec:certificate-check#Datalog cross-check of the corpus#A disagreement fails the job]] {level: integration}
    fail=1
    echo "FAIL     expected $expected, CertifyingDatalog says $got: $regime $data $cert"
    echo "--- certificate $cert"; cat "$root/$cert"
    echo "--- export"; cat "$out"
    echo "--- CertifyingDatalog"; echo "$log"
  fi
done < "$tsv"
echo "datalog cross-check: $agree agree, $reject reject, $skipped not exportable"
exit $fail
