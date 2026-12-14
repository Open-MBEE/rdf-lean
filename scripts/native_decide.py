#!/usr/bin/env python3
"""Every `native_decide` in LeanRDF has a stated reason.

`native_decide` trusts the Lean compiler and runtime: each use adds an axiom
(`<decl>._native.native_decide.ax_N_M`). Small certificates on literal data are proven with
`decide +kernel` instead (see `LeanRDF/Cert/Kernel.lean`); what remains must say why.

Rules:
  * no `native_decide` in library code (any Lean file outside a test library);
  * in a test file, the comment lines directly above a line that uses `native_decide` include
    `-- native: <reason>`, with a reason from REASONS.

Comments and string literals are ignored, so a docstring may mention `native_decide`.

usage: native_decide.py [--root DIR] [--list] [FILE ...]
  With no FILE, every `.lean` file under DIR (default: the repository) is checked.
  --list prints `file:line: reason` for every use instead of only the failures.
Exit 0 when every use is explained, 1 otherwise.
"""

import re
import sys
from pathlib import Path

REASONS = {
    "hash-index": "the computation runs on hash maps or hash sets (countermodels, SHACL, statements)",
    "parsed-data": "the data comes from a parser or a search, which the kernel cannot run",
    "guard": "a rule guard the kernel does not reduce (containerMembership, illTypedString, the value guards)",
    "string-op": "a String operation the kernel does not reduce (String.toLower, parsing a lexical form)",
    "size": "the certificate is over the bounds of Certificate.isSmallK",
}

SKIP_DIRS = {".lake", ".git", "openspec", "site", "docs", "node_modules", ".claude", ".agents"}
NATIVE = re.compile(r"\bnative_decide\b")
REASON = re.compile(r"^\s*--\s*native:\s*(\S+)\s*$")


def is_test_file(path: Path) -> bool:
    """A test file lives in a test library: a directory named `Tests` or `<X>Tests`, or is a
    test driver (`<X>TestsMain.lean`, `<X>Tests.lean`)."""
    parts = path.parts
    return any(p == "Tests" or p.endswith("Tests") for p in parts[:-1]) or \
        path.stem.endswith("Tests") or path.stem.endswith("TestsMain")


def code_lines(src: str) -> list[str]:
    """The source with comments and string literals blanked out, line by line."""
    out, i, depth, n = [], 0, 0, len(src)
    buf = []
    while i < n:
        c = src[i]
        if depth > 0:
            if src.startswith("/-", i):
                depth += 1; buf.append("  "); i += 2
            elif src.startswith("-/", i):
                depth -= 1; buf.append("  "); i += 2
            else:
                buf.append("\n" if c == "\n" else " "); i += 1
        elif src.startswith("/-", i):
            depth = 1; buf.append("  "); i += 2
        elif src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            buf.append(" " * (j - i)); i = j
        elif c == '"':
            buf.append(" "); i += 1
            while i < n and src[i] != '"':
                if src[i] == "\\" and i + 1 < n:
                    buf.append("  "); i += 2
                else:
                    buf.append("\n" if src[i] == "\n" else " "); i += 1
            buf.append(" "); i += 1
        elif c == "'" and i + 2 < n and (src[i + 2] == "'" or (src[i + 1] == "\\" and i + 3 < n)):
            # a character literal: 'x' or '\n'
            j = src.find("'", i + 1 + (src[i + 1] == "\\"))
            j = i if j < 0 else j
            buf.append(" " * (j - i + 1)); i = j + 1
        else:
            buf.append(c); i += 1
    out = "".join(buf).split("\n")
    return out


def uses(path: Path) -> list[tuple[int, str | None]]:
    """The lines (1-based) that use `native_decide`, each with its reason or None."""
    src = path.read_text(encoding="utf-8")
    raw = src.split("\n")
    found = []
    for k, line in enumerate(code_lines(src)):
        if not NATIVE.search(line):
            continue
        reason = None
        j = k - 1
        while j >= 0 and raw[j].strip().startswith("--"):
            m = REASON.match(raw[j])
            if m:
                reason = m.group(1)
                break
            j -= 1
        found.append((k + 1, reason))
    return found


def lean_files(root: Path) -> list[Path]:
    return sorted(p for p in root.rglob("*.lean")
                  if not any(part in SKIP_DIRS for part in p.relative_to(root).parts))


# @tg: implements:: [[openspec:kernel-check#Reasons for native_decide]]
def main(argv: list[str]) -> int:
    root = Path(__file__).resolve().parent.parent
    listing, files = False, []
    args = iter(argv)
    for a in args:
        if a == "--root":
            root = Path(next(args)).resolve()
        elif a == "--list":
            listing = True
        else:
            files.append(Path(a))
    paths = [f.resolve() for f in files] if files else lean_files(root)
    errors, count = [], 0
    for p in paths:
        try:
            rel = p.relative_to(root)
        except ValueError:
            rel = p
        test = is_test_file(rel)
        for line, reason in uses(p):
            count += 1
            if not test:
                errors.append(f"{rel}:{line}: native_decide in library code")
            elif reason is None:
                errors.append(f"{rel}:{line}: native_decide without a `-- native: <reason>` comment")
            elif reason not in REASONS:
                errors.append(f"{rel}:{line}: unknown native_decide reason `{reason}` "
                              f"(expected one of {', '.join(REASONS)})")
            elif listing:
                print(f"{rel}:{line}: {reason}")
    for e in errors:
        print(e, file=sys.stderr)
    if not listing:
        print(f"native_decide: {count} use(s), {len(errors)} unexplained")
    return 1 if errors else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
