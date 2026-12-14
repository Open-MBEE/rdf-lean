#!/bin/sh
# The policy guard of examples/policy-guard, run under the domain rules of rules.n3: the finder
# and the decision both get --axioms, so a permission for ex:NDAHolder applies to an agent the
# rules make an NDA holder. The rules are trusted input; the decision is relative to them.
# Usage: guard.sh AGENT ACTION TARGET PURPOSE -- TOOL [ARG...]
# The finder is leanrdf-decide (untrusted search with checked evidence); leanrdf-policy decide
# checks its evidence with the verified checkers. Exit: the decision's exit code (0 permit).
# LEANRDF_POLICY and LEANRDF_DECIDE name the two executables (default: on the PATH).
set -u
POLICY=${LEANRDF_POLICY:-leanrdf-policy}
DECIDE=${LEANRDF_DECIDE:-leanrdf-decide}
DIR=$(cd "$(dirname "$0")" && pwd)
[ $# -ge 5 ] && [ "$5" = "--" ] || { echo "usage: guard.sh AGENT ACTION TARGET PURPOSE -- TOOL [ARG...]"; exit 3; }
REQ="--agent $1 --action $2 --target $3 --purpose $4"
echo "Guard: $1 asks to call: $(shift 5; echo "$@")"
shift 5
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT

# 1. The request's patterns and decision graph, for the finder.
# shellcheck disable=SC2086
"$POLICY" patterns $REQ --out "$WORK" >/dev/null || exit 3
# shellcheck disable=SC2086
"$POLICY" graph --policies "$DIR/policies.ttl" --data "$DIR/data.nt" $REQ --out "$WORK/graph.nt" \
  >/dev/null || exit 3

# 2. The untrusted finder. Its exit code says which evidence it found: 0 a certificate,
#    4 a clash certificate, 5 a countermodel.
find_evidence() { # PATTERN OUT
  "$DECIDE" --data "$WORK/graph.nt" --query "$WORK/$1.nt" --axioms "$DIR/rules.n3" --evidence "$2" \
    --max-assignments 1000000000000 >/dev/null
}
EVIDENCE=""
find_evidence prohibition "$WORK/prohibition.json"
case $? in
  0) EVIDENCE="--deny $WORK/prohibition.json"; echo "Finder: a prohibition applies (certificate)" ;;
  4) EVIDENCE="--clash $WORK/prohibition.json"; echo "Finder: the decision graph is inconsistent (clash certificate)" ;;
  5) EVIDENCE="--absence $WORK/prohibition.json"; echo "Finder: no prohibition applies (countermodel)"
     find_evidence permission "$WORK/permission.json"
     case $? in
       0) EVIDENCE="$EVIDENCE --permit $WORK/permission.json"; echo "Finder: a permission applies (certificate)" ;;
       5) echo "Finder: no permission applies (countermodel)" ;;
       *) echo "Finder: no evidence about the permission pattern" ;;
     esac ;;
  *) echo "Finder: no evidence about the prohibition pattern" ;;
esac

# 3. The verified decision.
# shellcheck disable=SC2086
"$POLICY" decide --policies "$DIR/policies.ttl" --data "$DIR/data.nt" --axioms "$DIR/rules.n3" $REQ $EVIDENCE
CODE=$?

# 4. The tool runs only on PERMIT.
if [ $CODE = 0 ]; then
  echo "Guard: permitted; running the tool"
  "$@"
else
  echo "Guard: not permitted (exit $CODE); the tool is not run"
fi
exit $CODE
