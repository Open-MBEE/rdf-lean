#!/bin/sh
# Compare five file digests of a trust manifest with coreutils `sha256sum`: for each trusted
# executable, the last source file it lists, recomputed from the checkout. The SHA-256 code of
# LeanRDF is tested, not proven; this ties the manifest's digests to an independent implementation.
# Usage: scripts/trust-digests.sh trust/trust-manifest.json   (run from the repository root)
# @tg: verifies:: [[openspec:trust-manifest#Trusted executables and source digests#Digests agree with coreutils]] {level: integration}
set -eu
MANIFEST=${1:?usage: scripts/trust-digests.sh MANIFEST}
if command -v sha256sum >/dev/null 2>&1; then SUM="sha256sum"; else SUM="shasum -a 256"; fi
python3 - "$MANIFEST" <<'PY' > "${TMPDIR:-/tmp}/trust-digests.txt"
import json, sys
m = json.load(open(sys.argv[1]))
for e in m["executables"]:
    f = e["files"][-1]
    print(f"{f['sha256']}  {f['path']}")
PY
n=$(wc -l < "${TMPDIR:-/tmp}/trust-digests.txt")
[ "$n" -eq 5 ] || { echo "expected five digests, got $n"; exit 1; }
cat "${TMPDIR:-/tmp}/trust-digests.txt"
$SUM -c "${TMPDIR:-/tmp}/trust-digests.txt"
echo "five manifest digests agree with $SUM"
