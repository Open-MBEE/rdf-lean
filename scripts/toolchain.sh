#!/bin/sh
# Build and test every package on another Lean toolchain than the pinned one.
# Usage: scripts/toolchain.sh v4.36.0
# Rewrites every lean-toolchain file for the run and restores them afterwards.
set -eu
ROOT=$(cd "$(dirname "$0")/.." && pwd)
VERSION=${1:?usage: scripts/toolchain.sh vX.Y.Z}
PACKAGES=". owl shacl sparql statements check gate decide policy mcp elpi fuzz trust"
cd "$ROOT"
restore() { for p in $PACKAGES; do mv "$p/lean-toolchain.pinned" "$p/lean-toolchain" 2>/dev/null || true; done; }
trap restore EXIT
# dash does not run the EXIT trap on a signal; exiting from the signal trap does.
trap 'exit 130' INT
trap 'exit 143' TERM HUP
for p in $PACKAGES; do
  # a backup left by a killed run holds the pinned toolchain; keep it
  [ -f "$p/lean-toolchain.pinned" ] || cp "$p/lean-toolchain" "$p/lean-toolchain.pinned"
  echo "leanprover/lean4:$VERSION" > "$p/lean-toolchain"
done
for p in $PACKAGES; do
  echo "== $p on $VERSION"
  # trust/ imports every test library, which must be built in its own package directory
  if [ "$p" = trust ]; then scripts/trust-prebuild.sh; fi
  (cd "$p" && lake build && lake test)
done
echo "toolchain $VERSION: ok"
