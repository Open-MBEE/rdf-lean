#!/bin/sh
# Build LeanRDF's release executables and pack them in a tarball that needs no Lean toolchain.
# Usage: scripts/dist.sh [--no-build] [--no-strip] [--out DIR]
#
# Builds, in their packages, the trusted checkers and the agent surface (EXES below), stages them
# in DIR/leanrdf-VERSION-OS-ARCH/bin/ with LICENSE-MIT, LICENSE-APACHE, a README and SHA256SUMS
# (of bin/), and writes DIR/leanrdf-VERSION-OS-ARCH.tar.gz and its .sha256. DIR is dist/ by default.
# VERSION is LeanRDF.release; OS is linux or darwin, ARCH x86_64 or arm64.
#
# Lean links its runtime statically, so each executable needs only the system C and C++ libraries.
# The script checks that (ldd or otool -L) and fails on any other shared library. Executables are
# stripped of symbols (on macOS, then signed ad hoc), which does not change what they compute.
set -eu
ROOT=$(cd "$(dirname "$0")/.." && pwd)
OUT="$ROOT/dist"
BUILD=1
STRIP=1
while [ $# -gt 0 ]; do
  case "$1" in
    --no-build) BUILD=0 ;;
    --no-strip) STRIP=0 ;;
    --out) OUT=${2:?--out needs a directory}; shift ;;
    *) echo "usage: scripts/dist.sh [--no-build] [--no-strip] [--out DIR]" >&2; exit 3 ;;
  esac
  shift
done

# @tg: implements:: [[openspec:distribution#Release executables]]
# package directory:executable. Not the Elpi tools (lean-elpi's native code), nor the test,
# benchmark, fuzzing and trust-manifest tools.
EXES="check:leanrdf-check decide:leanrdf-decide shacl:leanrdf-shacl sparql:leanrdf-sparql
gate:leanrdf-gate policy:leanrdf-policy statements:leanrdf-sg mcp:leanrdf-mcp"

# Fail before the build, not after it, when a tool the packing needs is missing.
for t in tar; do command -v "$t" >/dev/null || { echo "dist: $t is required" >&2; exit 1; }; done
if [ "$STRIP" = 1 ]; then
  command -v strip >/dev/null || { echo "dist: strip is required (binutils), or pass --no-strip" >&2; exit 1; }
fi

VERSION=$(sed -n 's/^def release : String := "\(.*\)"$/\1/p' "$ROOT/LeanRDF/Cert/Envelope.lean")
[ -n "$VERSION" ] || { echo "dist: no LeanRDF.release in LeanRDF/Cert/Envelope.lean" >&2; exit 1; }
for p in $EXES; do
  grep -q "version := v!\"$VERSION\"" "$ROOT/${p%%:*}/lakefile.lean" \
    || { echo "dist: ${p%%:*}/lakefile.lean is not at version $VERSION" >&2; exit 1; }
done
case "$(uname -s)" in
  Linux) OS=linux ;;
  Darwin) OS=darwin ;;
  *) echo "dist: unsupported system $(uname -s)" >&2; exit 1 ;;
esac
case "$(uname -m)" in
  x86_64|amd64) ARCH=x86_64 ;;
  arm64|aarch64) ARCH=arm64 ;;
  *) echo "dist: unsupported architecture $(uname -m)" >&2; exit 1 ;;
esac
NAME="leanrdf-$VERSION-$OS-$ARCH"
STAGE="$OUT/$NAME"

sha256() { if command -v sha256sum >/dev/null; then sha256sum "$@"; else shasum -a 256 "$@"; fi; }

# @tg: implements:: [[openspec:distribution#No Lean toolchain needed]]
# @tg: verifies:: [[openspec:distribution#No Lean toolchain needed#Only system libraries are linked]] {level: integration}
# Shared libraries an executable may need: those of the base system only.
linkage() {
  if [ "$OS" = linux ]; then
    ldd "$1" | awk '{print $1}' | grep -Ev '^(linux-vdso\.so|linux-gate\.so|/lib.*/ld-linux.*\.so|ld-linux.*\.so|libc\.so|libm\.so|libdl\.so|libpthread\.so|librt\.so|libgcc_s\.so)' || true
  else
    otool -L "$1" | tail -n +2 | awk '{print $1}' | grep -Ev '^(/usr/lib/|/System/Library/)' || true
  fi
}

if [ "$BUILD" = 1 ]; then
  for p in $EXES; do
    echo "== build ${p#*:} in ${p%%:*}/"
    (cd "$ROOT/${p%%:*}" && lake build "${p#*:}")
  done
fi

rm -rf "$STAGE" "$OUT/$NAME.tar.gz" "$OUT/$NAME.tar.gz.sha256"
mkdir -p "$STAGE/bin"
for p in $EXES; do
  exe="$ROOT/${p%%:*}/.lake/build/bin/${p#*:}"
  [ -x "$exe" ] || { echo "dist: $exe is missing; run without --no-build" >&2; exit 1; }
  cp "$exe" "$STAGE/bin/"
  bin="$STAGE/bin/${p#*:}"
  if [ "$STRIP" = 1 ]; then
    if [ "$OS" = darwin ]; then
      /usr/bin/strip "$bin" 2>/dev/null
      codesign --force --sign - "$bin" 2>/dev/null
    else
      strip "$bin"
    fi
  fi
  extra=$(linkage "$bin")
  if [ -n "$extra" ]; then
    echo "dist: ${p#*:} links against non-system libraries:" >&2
    echo "$extra" >&2
    exit 1
  fi
done
# @tg: implements:: [[openspec:distribution#Release tarball]]
cp "$ROOT/LICENSE-MIT" "$ROOT/LICENSE-APACHE" "$STAGE/"
cat > "$STAGE/README.md" <<EOF
# LeanRDF $VERSION ($OS, $ARCH)

LeanRDF's proven checkers and its MCP server, as executables that need no Lean toolchain.
Each prints a JSON verdict with \`--json\`: proven, unknown, rejected, input-error,
inconsistent or refuted (exit codes 0 to 5), with the theorem it stands for. \`unknown\` never
means \`refuted\`.

| Executable | What it does |
|---|---|
| \`leanrdf-check\` | check a certificate, a countermodel or a memory certificate, with no search; \`impact\` of a change of view |
| \`leanrdf-decide\` | decide simple, RDF or RDFS entailment, with evidence the checkers accept |
| \`leanrdf-shacl\` | validate data against SHACL Core shapes (\`validate\`) |
| \`leanrdf-sparql\` | run a SPARQL 1.1 query with the proven evaluator (\`query\`) |
| \`leanrdf-gate\` | admit an agent's write to a statement-graph memory (\`admit\`) |
| \`leanrdf-policy\` | decide an agent's tool call against a policy base (\`decide\`) |
| \`leanrdf-sg\` | statement records: check, export, decode, kernel, quote |
| \`leanrdf-mcp\` | the checkers as Model Context Protocol tools over stdio |

Verify the files with \`sha256sum -c SHA256SUMS\` (or \`shasum -a 256 -c SHA256SUMS\`), and
put \`bin/\` on your PATH. The executables link only the system C and C++ libraries.
The Elpi tools (\`leanrdf-demo\`, \`leanrdf-oxilite\`, \`leanrdf-classify\`) are not included:
build them from source.

Documentation: https://volland.github.io/rdf-lean/docs/install/
Source: https://github.com/Volland/rdf-lean (tag v$VERSION)
Licence: MIT OR Apache-2.0, at your option (LICENSE-MIT, LICENSE-APACHE).
EOF
(cd "$STAGE" && sha256 bin/* LICENSE-MIT LICENSE-APACHE README.md > SHA256SUMS)
(cd "$OUT" && tar -cf - "$NAME" | gzip -9 > "$NAME.tar.gz")
(cd "$OUT" && sha256 "$NAME.tar.gz" > "$NAME.tar.gz.sha256")
echo "dist: $OUT/$NAME.tar.gz"
ls -l "$STAGE/bin" "$OUT/$NAME.tar.gz" | awk 'NF > 5 {print $5, $NF}'
