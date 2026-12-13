#!/usr/bin/env bash
# Regenerate check/CheckTests/Kernel/: one kernel replay per accepted query certificate of the
# recorded corpus (check/CheckTests/data/corpus.tsv) that is small (Certificate.isSmallK),
# written by `leanrdf-check --emit-lean`. CI runs this and fails when a file changes
# (`git diff --exit-code check/CheckTests/Kernel`).
# @tg: implements:: [[openspec:kernel-check#Kernel replay of recorded certificates]]
set -euo pipefail
cd "$(dirname "$0")/../check"

out=CheckTests/Kernel
data=CheckTests/data
pet_tag='[[openspec:kernel-check#Kernel replay of recorded certificates#The pet certificate is replayed in the kernel]]'

# PetsMammalOwner from pets-mammal-owner.json
camel() { basename "$1" | sed -E 's/\.[a-z]+$//' | awk -F- '{ for (i = 1; i <= NF; i++) printf "%s", toupper(substr($i, 1, 1)) substr($i, 2) }'; }

lake build leanrdf-check >/dev/null
rm -f "$out"/*.lean
mkdir -p "$out"
written=0
skipped=0
while IFS=$'\t' read -r regime d q c expected; do
  [[ -z "$regime" || "$regime" == \#* ]] && continue
  [[ "$expected" == 0 && "$q" != "-" ]] || continue
  file="$out/$(camel "$c")On$(camel "$d").lean"
  tag=()
  [[ "$c" == pets-mammal-owner.json && "$d" == pets.nt ]] && tag=(--emit-lean-tag "$pet_tag")
  report=$(lake exe leanrdf-check --rules "$regime" --data "$data/$d" --query "$data/$q" \
    --cert "$data/$c" --emit-lean "$file" ${tag[@]+"${tag[@]}"} --json)
  if [[ -f "$file" ]]; then
    written=$((written + 1))
  else
    echo "not small, no replay: $regime $d $q $c: $report" >&2
    skipped=$((skipped + 1))
  fi
done < "$data/corpus.tsv"
echo "kernel replays: $written written, $skipped not small"
