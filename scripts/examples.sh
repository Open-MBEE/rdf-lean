#!/bin/sh
# Run the examples under examples/ and compare each output with its recorded copy.
# Usage: scripts/examples.sh [--update] [all|sparql|sparql-entailment|shacl|elpi|statements|check|gate|policy|domain-rules|explanations|mcp]
# Every example writes examples/<dir>/expected/<name>.txt: the command's output, then a line
# "# exit N" with its exit code. --update rewrites those files instead of comparing. The oxilite
# examples replay outputs recorded with scripts/examples-record.sh, so oxilite is not needed.
set -eu
ROOT=$(cd "$(dirname "$0")/.." && pwd)
UPDATE=0
if [ "${1:-}" = "--update" ]; then UPDATE=1; shift; fi
WHICH=${1:-all}
FAIL=0

build() { # package executable
  (cd "$ROOT/$1" && lake build "$2" >/dev/null)
}

# check DIR NAME BIN ARGS...: run BIN ARGS in examples/DIR and compare with expected/NAME.txt
check() {
  dir=$1 name=$2 bin=$3
  shift 3
  exp="$ROOT/examples/$dir/expected/$name.txt"
  out=$(cd "$ROOT/examples/$dir" && { "$bin" "$@" 2>&1; echo "# exit $?"; } || true)
  if [ $UPDATE = 1 ]; then
    mkdir -p "$(dirname "$exp")"
    printf '%s\n' "$out" > "$exp"
    echo "recorded $dir/$name"
  elif [ -f "$exp" ] && [ "$out" = "$(cat "$exp")" ]; then
    echo "ok       $dir/$name"
  else
    echo "FAIL     $dir/$name"
    printf '%s\n' "$out" | diff "$exp" - || true
    FAIL=1
  fi
}

if [ "$WHICH" = all ] || [ "$WHICH" = sparql ]; then
  build sparql leanrdf-sparql
  SPARQL="$ROOT/sparql/.lake/build/bin/leanrdf-sparql"
  for q in "$ROOT"/examples/sparql-library/*.rq; do
    n=$(basename "$q" .rq)
    check sparql-library "$n" "$SPARQL" query --location library.ttl --query "$(cat "$q")" \
      --results-format tsv
  done
fi

# @tg: implements:: [[openspec:sparql-entailment#Entailment example]]
# @tg: verifies:: [[openspec:sparql-entailment#Entailment example#The example is checked in CI]] {level: e2e}
# @tg: verifies:: [[openspec:sparql-entailment#Domain rules in a regime query#An unsafe rule is an input error]] {level: e2e}
# @tg: verifies:: [[openspec:sparql-entailment#Regime command line#An unknown regime is an input error]] {level: e2e}
# @tg: verifies:: [[openspec:sparql-syntax#SPARQL command line#A regime query]] {level: e2e}
# @tg: verifies:: [[openspec:sparql-syntax#SPARQL JSON verdict#JSON verdict under a regime]] {level: e2e}
if [ "$WHICH" = all ] || [ "$WHICH" = sparql-entailment ]; then
  build sparql leanrdf-sparql
  SPARQL="$ROOT/sparql/.lake/build/bin/leanrdf-sparql"
  for q in "$ROOT"/examples/sparql-entailment/[0-9]-*.rq; do
    n=$(basename "$q" .rq)
    check sparql-entailment "$n-plain" "$SPARQL" query --location campus.ttl --query "$(cat "$q")" \
      --results-format tsv
    check sparql-entailment "$n-rdfs" "$SPARQL" query --location campus.ttl --query "$(cat "$q")" \
      --regime rdfs --json
  done
  check sparql-entailment 1-people-rdf "$SPARQL" query --location campus.ttl \
    --query "$(cat "$ROOT/examples/sparql-entailment/1-people.rq")" --regime rdf --json
  NDA=../domain-rules
  check sparql-entailment may-read-plain "$SPARQL" query --location "$NDA/data.nt" \
    --query "$(cat "$ROOT/examples/sparql-entailment/may-read.rq")" --results-format tsv
  check sparql-entailment may-read-rules "$SPARQL" query --location "$NDA/data.nt" \
    --query "$(cat "$ROOT/examples/sparql-entailment/may-read.rq")" --regime rdfs \
    --axioms "$NDA/rules.n3" --json
  check sparql-entailment not-cleared-rules "$SPARQL" query --location "$NDA/data.nt" \
    --query "$(cat "$ROOT/examples/sparql-entailment/not-cleared.rq")" --regime rdfs \
    --axioms "$NDA/rules.n3" --json
  check sparql-entailment unsafe-rules "$SPARQL" query --location "$NDA/data.nt" \
    --query "$(cat "$ROOT/examples/sparql-entailment/may-read.rq")" --regime rdfs \
    --axioms "$NDA/unsafe.n3" --json
  check sparql-entailment bad-regime "$SPARQL" query --location campus.ttl \
    --query "$(cat "$ROOT/examples/sparql-entailment/1-people.rq")" --regime owl --json
fi

if [ "$WHICH" = all ] || [ "$WHICH" = shacl ]; then
  build shacl leanrdf-shacl
  SHACL="$ROOT/shacl/.lake/build/bin/leanrdf-shacl"
  check shacl-employees valid "$SHACL" validate --data valid.ttl --shapes shapes.ttl
  check shacl-employees invalid "$SHACL" validate --data invalid.ttl --shapes shapes.ttl
fi

if [ "$WHICH" = all ] || [ "$WHICH" = elpi ]; then
  build elpi leanrdf-demo
  build elpi leanrdf-oxilite
  build elpi leanrdf-classify
  BIN="$ROOT/elpi/.lake/build/bin"
  for q in "$ROOT"/examples/rdfs-university/query-*.nt; do
    n=$(basename "$q" .nt)
    check rdfs-university "$n" "$BIN/leanrdf-demo" university.nt "$(basename "$q")"
  done
  for q in "$ROOT"/examples/rdf12-reification/query-*.nt; do
    n=$(basename "$q" .nt)
    check rdf12-reification "$n" "$BIN/leanrdf-demo" claims.nt "$(basename "$q")"
  done
  check owl-rl-family answers "$BIN/leanrdf-oxilite" data.ttl pattern.ttl --profile owl \
    --results recorded/results.json --why-dir recorded
  check owl-rl-family materialized "$BIN/leanrdf-oxilite" data.ttl --materialized \
    --inferred recorded/inferred.tsv
  check owl-el-anatomy classify "$BIN/leanrdf-classify" anatomy.ttl
  check inconsistency cats-owl "$BIN/leanrdf-demo" cats.nt query-tom-fish.nt --profile owl
  check countermodels refuted "$BIN/leanrdf-demo" pets.nt query-tom-dog.nt
  check countermodels not-refuted "$BIN/leanrdf-demo" reified.nt query-age.nt
  check inconsistency cats-rdfs "$BIN/leanrdf-demo" cats.nt query-tom-fish.nt
  check inconsistency parent "$BIN/leanrdf-demo" parent.nt query-tom-fish.nt --profile owl
  check inconsistency bad-string "$BIN/leanrdf-demo" bad-string.nt query-tom-fish.nt
  check inconsistency different "$BIN/leanrdf-demo" different.nt query-tom-fish.nt --profile owl
fi

if [ "$WHICH" = all ] || [ "$WHICH" = check ]; then
  build check leanrdf-check
  CHECK="$ROOT/check/.lake/build/bin/leanrdf-check"
  check certificate-check proven "$CHECK" --data university.nt --query query-kurt-person.nt \
    --cert kurt-person.json
  check certificate-check tampered "$CHECK" --data university.nt --query query-kurt-person.nt \
    --cert kurt-person-tampered.json
  check certificate-check json "$CHECK" --data university.nt --query query-kurt-person.nt \
    --cert kurt-person.json --json
  check certificate-check other-data "$CHECK" --data university-extended.nt \
    --query query-kurt-person.nt --cert kurt-person.json
  check inconsistency check-clash "$CHECK" --data cats.nt --rules owl --cert cats-clash.json
  check countermodels check "$CHECK" --data pets.nt --query query-tom-dog.nt --countermodel tom-dog.json
  check countermodels check-json "$CHECK" --data pets.nt --query query-tom-dog.nt --countermodel tom-dog.json --json
  check countermodels forged "$CHECK" --data pets.nt --query query-tom-dog.nt --countermodel tom-dog-forged.json
  check inconsistency check-clash-json "$CHECK" --data cats.nt --rules owl --cert cats-clash.json --json
  check inconsistency check-different "$CHECK" --data different.nt --rules owl --cert different-clash.json
  # @tg: implements:: [[openspec:certified-memory#Certified memory example]]
  # @tg: verifies:: [[openspec:certified-memory#Certified memory example#The example is checked in CI]] {level: e2e}
  MEM="--statements store.jsonl --query query-ada-person.nt --cert ada-person.json"
  # shellcheck disable=SC2086
  check certified-memory check-asof-5 "$CHECK" $MEM --view asof:5
  # shellcheck disable=SC2086
  check certified-memory check-now "$CHECK" $MEM --view now
  check certified-memory impact "$CHECK" impact --statements store.jsonl --from asof:5 --to now \
    ada-person.json dist-665.json claim-665.json
  check certified-memory impact-json "$CHECK" impact --statements store.jsonl --from asof:5 --to now \
    ada-person.json dist-665.json claim-665.json --json
fi

if [ "$WHICH" = all ] || [ "$WHICH" = statements ]; then
  build statements leanrdf-sg
  SG="$ROOT/statements/.lake/build/bin/leanrdf-sg"
  check statement-graphs check "$SG" check flights.jsonl
  check statement-graphs export-now "$SG" export flights.jsonl --now
  check statement-graphs export-as-of-3 "$SG" export flights.jsonl --as-of 3
  check statement-graphs export-valid-at "$SG" export flights.jsonl --now --valid-at 1800000000000
  check statement-graphs export-history "$SG" export flights.jsonl --history
  check statement-graphs decode "$SG" decode flights.history.nt --history
  check statement-graphs decode-tampered "$SG" decode tampered.nt --history
  check statement-graphs quote "$SG" quote flights.jsonl
  check statement-graphs check-snapshot "$SG" check snapshot.jsonl
  check statement-graphs kernel-snapshot "$SG" kernel snapshot.jsonl
  check statement-graphs check-bad "$SG" check bad.jsonl
fi

# @tg: implements:: [[openspec:write-gate#Write gate example]]
# @tg: verifies:: [[openspec:write-gate#Write gate example#The example is checked in CI]] {level: e2e}
if [ "$WHICH" = all ] || [ "$WHICH" = gate ]; then
  build gate leanrdf-gate
  GATE="$ROOT/gate/.lake/build/bin/leanrdf-gate"
  ADMIT="admit --store memory.jsonl --shapes shapes.ttl --tx 9 --first-eid 40"
  # shellcheck disable=SC2086
  check write-gate admitted "$GATE" $ADMIT --add ada-add.nt --manifest ada-manifest.json
  # shellcheck disable=SC2086
  check write-gate shape-violation "$GATE" $ADMIT --add kid-add.nt
  # shellcheck disable=SC2086
  check write-gate forged-derivation "$GATE" $ADMIT --add ada-add.nt --manifest ada-manifest.json \
    --remove forged-remove.nt
  # shellcheck disable=SC2086
  check write-gate inconsistent "$GATE" $ADMIT --add tom-add.nt --clash tom-clash.json
fi

# @tg: implements:: [[openspec:policy-decisions#Tool-call guard example]]
# @tg: verifies:: [[openspec:policy-decisions#Tool-call guard example#The guard blocks a prohibited call]] {level: e2e}
# @tg: verifies:: [[openspec:policy-decisions#Tool-call guard example#The guard runs a permitted call]] {level: e2e}
# @tg: verifies:: [[openspec:policy-decisions#Tool-call guard example#The guard treats not decided as a refusal]] {level: e2e}
# @tg: verifies:: [[openspec:policy-decisions#Tool-call guard example#A value class grants a call]] {level: e2e}
if [ "$WHICH" = all ] || [ "$WHICH" = policy ]; then
  build decide leanrdf-decide
  build policy leanrdf-policy
  LEANRDF_POLICY="$ROOT/policy/.lake/build/bin/leanrdf-policy"
  LEANRDF_DECIDE="$ROOT/decide/.lake/build/bin/leanrdf-decide"
  export LEANRDF_POLICY LEANRDF_DECIDE
  GUARD="$ROOT/examples/policy-guard/guard.sh"
  check policy-guard permit "$GUARD" ex:ada ex:read ex:spec42 ex:review -- echo "tool: read ex:spec42"
  check policy-guard deny "$GUARD" ex:ada ex:read ex:payroll ex:review -- echo "tool: read ex:payroll"
  check policy-guard not-decided "$GUARD" ex:ada ex:write ex:spec42 ex:review -- echo "tool: write ex:spec42"
  check policy-guard value-class "$GUARD" ex:bob ex:read ex:q3 ex:audit -- echo "tool: read ex:q3"
  check policy-guard value-class-refused "$GUARD" ex:ada ex:read ex:q3 ex:audit -- echo "tool: read ex:q3"
  check policy-guard deny-json "$LEANRDF_POLICY" decide --policies policies.ttl --data data.nt \
    --agent ex:ada --action ex:read --target ex:payroll --purpose ex:review --deny payroll-deny.json --json
fi

# @tg: implements:: [[openspec:domain-rules#Domain rules example]]
# @tg: verifies:: [[openspec:domain-rules#Domain rules example#The NDA rule grants a check and a guard]] {level: e2e}
# @tg: verifies:: [[openspec:domain-rules#Domain rules example#Other rules are rejected]] {level: e2e}
if [ "$WHICH" = all ] || [ "$WHICH" = domain-rules ]; then
  build check leanrdf-check
  build decide leanrdf-decide
  build policy leanrdf-policy
  CHECK="$ROOT/check/.lake/build/bin/leanrdf-check"
  LEANRDF_POLICY="$ROOT/policy/.lake/build/bin/leanrdf-policy"
  LEANRDF_DECIDE="$ROOT/decide/.lake/build/bin/leanrdf-decide"
  export LEANRDF_POLICY LEANRDF_DECIDE
  check domain-rules check-proven "$CHECK" --data data.nt --query alice-reads.nt --cert alice-reads.json \
    --axioms rules.n3
  check domain-rules check-json "$CHECK" --data data.nt --query alice-reads.nt --cert alice-reads.json \
    --axioms rules.n3 --json
  check domain-rules check-no-axioms "$CHECK" --data data.nt --query alice-reads.nt --cert alice-reads.json
  check domain-rules check-other-rules "$CHECK" --data data.nt --query alice-reads.nt \
    --cert alice-reads.json --axioms rules-any-nda.n3
  check domain-rules check-refuted "$CHECK" --data data.nt --query dave-reads.nt \
    --countermodel dave-reads.json --axioms rules.n3
  check domain-rules decide-proven "$LEANRDF_DECIDE" --data data.nt --query alice-reads.nt --axioms rules.n3
  check domain-rules decide-refuted "$LEANRDF_DECIDE" --data data.nt --query dave-reads.nt --axioms rules.n3
  check domain-rules unsafe "$CHECK" --data data.nt --query alice-reads.nt --cert alice-reads.json \
    --axioms unsafe.n3
  GUARD="$ROOT/examples/domain-rules/guard.sh"
  check domain-rules guard-permit "$GUARD" ex:alice ex:read ex:spec42 ex:review -- echo "tool: read ex:spec42"
  check domain-rules guard-expired "$GUARD" ex:dave ex:read ex:spec42 ex:review -- echo "tool: read ex:spec42"
fi
# @tg: implements:: [[openspec:certificate-check#Explanation example]]
# @tg: verifies:: [[openspec:certificate-check#Explanation example#The example is checked in CI]] {level: e2e}
# @tg: verifies:: [[openspec:certificate-check#Explain option#A rejected certificate explains nothing]] {level: e2e}
# @tg: verifies:: [[openspec:certificate-check#Minimize option#A large certificate is cut to one answer]] {level: e2e}
# @tg: verifies:: [[openspec:entailment-decision#Decision explanations#Decide explains its certificate]] {level: e2e}
if [ "$WHICH" = all ] || [ "$WHICH" = explanations ]; then
  build check leanrdf-check
  build decide leanrdf-decide
  CHECK="$ROOT/check/.lake/build/bin/leanrdf-check"
  LEANRDF_DECIDE="$ROOT/decide/.lake/build/bin/leanrdf-decide"
  NDA=../domain-rules
  check explanations chain "$CHECK" --data chain.nt --query query-ada-agent.nt --cert ada-agent.json \
    --explain
  check explanations chain-json "$CHECK" --data chain.nt --query query-ada-agent.nt \
    --cert ada-agent.json --explain --json
  check explanations rules "$CHECK" --data "$NDA/data.nt" --query "$NDA/alice-reads.nt" \
    --cert "$NDA/alice-reads.json" --axioms "$NDA/rules.n3" --explain
  check explanations rules-refuted "$CHECK" --data "$NDA/data.nt" --query "$NDA/dave-reads.nt" \
    --countermodel "$NDA/dave-reads.json" --axioms "$NDA/rules.n3" --explain
  check explanations large-minimize "$CHECK" --data staff.nt --query query-ada-agent.nt \
    --cert everyone-agent-v1.json --minimize --emit-envelope ada-agent-min.json
  check explanations large-explain "$CHECK" --data staff.nt --query query-ada-agent.nt \
    --cert ada-agent-min.json --explain
  check explanations padded "$CHECK" --data chain.nt --query query-ada-agent.nt \
    --cert ada-agent-padded.json --minimize --explain
  check explanations tampered "$CHECK" --data chain.nt --query query-ada-agent.nt \
    --cert ada-agent-tampered.json --explain
  check explanations decide "$LEANRDF_DECIDE" --data chain.nt --query query-ada-agent.nt --explain
fi


# @tg: implements:: [[openspec:mcp-server#MCP session example]]
# @tg: verifies:: [[openspec:mcp-server#MCP session example#The recorded session is checked in CI]] {level: e2e}
if [ "$WHICH" = all ] || [ "$WHICH" = mcp ]; then
  build mcp leanrdf-mcp
  LEANRDF_MCP="$ROOT/mcp/.lake/build/bin/leanrdf-mcp"
  export LEANRDF_MCP
  check mcp session "$ROOT/examples/mcp/session.sh" session.jsonl
fi

[ $UPDATE = 1 ] || { [ $FAIL = 0 ] && echo "examples: all match" || echo "examples: some differ"; }
exit $FAIL
