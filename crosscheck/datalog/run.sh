#!/usr/bin/env bash
# Run CertifyingDatalog (knowsys/CertifyingDatalog), at the commit pinned in REV, on exports
# written by `leanrdf-datalog`. On the first run it clones the repository, fetches the Mathlib
# cache with `lake exe cache get` and builds `certifyingDatalog` on its own `lean-toolchain`; set
# CERTIFYING_DATALOG_DIR to reuse a checkout (the CI job caches it).
#
# usage: crosscheck/datalog/run.sh FILE.json
# Runs the graph validation (`certifyingDatalog -g FILE.json`; read from Main.lean at REV: `-g`
# takes a GraphProblemInput, checks every vertex against the program with the universal
# database, prints "Valid result" and exits 0, or prints the reason and exits 1).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
rev=$(tr -d '[:space:]' < "$here/REV")
dir=${CERTIFYING_DATALOG_DIR:-$here/.cache/CertifyingDatalog}
bin="$dir/.lake/build/bin/certifyingDatalog"

if [[ ! -x "$bin" || "$(git -C "$dir" rev-parse HEAD 2>/dev/null)" != "$rev" ]]; then
  if [[ ! -d "$dir/.git" ]]; then
    mkdir -p "$(dirname "$dir")"
    git clone --quiet https://github.com/knowsys/CertifyingDatalog "$dir" >&2
  fi
  git -C "$dir" fetch --quiet origin >&2 || true
  git -C "$dir" checkout --quiet "$rev" >&2
  (cd "$dir" && lake exe cache get >&2 && lake build certifyingDatalog >&2)
fi

[[ $# -eq 1 ]] || { echo "usage: $0 FILE.json" >&2; exit 2; }
exec "$bin" -g "$1"
