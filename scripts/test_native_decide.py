#!/usr/bin/env python3
"""Tests of scripts/native_decide.py: run with `python3 scripts/test_native_decide.py`."""

import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import native_decide  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent


def run(*args):
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        code = native_decide.main(list(args))
    return code, out.getvalue(), err.getvalue()


class NativeDecide(unittest.TestCase):
    def tree(self, files):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        for name, text in files.items():
            p = Path(d.name) / name
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_text(text, encoding="utf-8")
        return d.name

    # @tg: verifies:: [[openspec:kernel-check#Reasons for native_decide#An unexplained native_decide fails CI]] {level: integration}
    def test_unexplained_native_decide_fails(self):
        root = self.tree({"Tests/Foo.lean": "theorem t : 2 + 2 = 4 := by\n  native_decide\n"})
        code, _, err = run("--root", root)
        self.assertEqual(code, 1)
        self.assertIn("Tests/Foo.lean:2", err)

    def test_explained_native_decide_passes(self):
        root = self.tree({"Tests/Foo.lean":
                          "theorem t : 2 + 2 = 4 := by\n  -- native: hash-index\n  native_decide\n"})
        self.assertEqual(run("--root", root)[0], 0)

    def test_unknown_reason_fails(self):
        root = self.tree({"OwlTests/Foo.lean": "-- native: speed\nexample : True := by native_decide\n"})
        code, _, err = run("--root", root)
        self.assertEqual(code, 1)
        self.assertIn("unknown native_decide reason `speed`", err)

    def test_library_code_fails(self):
        root = self.tree({"LeanRDF/Foo.lean": "-- native: size\nexample : True := by native_decide\n",
                          "LeanRDF/Doc.lean": "/-- for `native_decide` in tests -/\ndef x := \"native_decide\"\n"})
        code, _, err = run("--root", root)
        self.assertEqual(code, 1)
        self.assertIn("LeanRDF/Foo.lean:2: native_decide in library code", err)
        self.assertNotIn("Doc.lean", err)

    # @tg: verifies:: [[openspec:kernel-check#Reasons for native_decide#The countermodel proofs keep native_decide with a reason]] {level: integration}
    def test_countermodels_have_hash_index(self):
        code, out, _ = run("--root", str(ROOT), "--list", str(ROOT / "Tests/Model/Countermodels.lean"))
        self.assertEqual(code, 0)
        reasons = [l.rsplit(": ", 1)[1] for l in out.splitlines()]
        # the four model checks, the check over datatypes, and two lexical forms read by `IL_xsd_eq`
        self.assertEqual(reasons, ["hash-index"] * 5 + ["string-op"] * 2)

    def test_repository_passes(self):
        self.assertEqual(run("--root", str(ROOT))[0], 0)


if __name__ == "__main__":
    unittest.main()
