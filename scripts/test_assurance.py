#!/usr/bin/env python3
"""Tests of scripts/assurance.py: run with `python3 scripts/test_assurance.py`. No Lean needed."""

import contextlib
import hashlib
import io
import json
import os
import re
import sys
import tarfile
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import assurance  # noqa: E402

ROOT = Path(__file__).resolve().parent.parent


def run(*args):
    out, err = io.StringIO(), io.StringIO()
    with contextlib.redirect_stdout(out), contextlib.redirect_stderr(err):
        code = assurance.main(list(args))
    return code, out.getvalue(), err.getvalue()


class Assurance(unittest.TestCase):
    def tmp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        return Path(d.name)

    # @tg: verifies:: [[openspec:assurance-pack#Assurance pack script#A dry run builds nothing and says so]] {level: integration}
    # @tg: verifies:: [[openspec:assurance-pack#Pack index#Every file is listed with its digest]] {level: integration}
    def test_dry_run_writes_every_file(self):
        out = self.tmp() / "pack"
        code, _, err = run("--dry-run", "--out", str(out))
        self.assertEqual(code, 0, err)
        index = json.loads((out / "index.json").read_text(encoding="utf-8"))
        self.assertTrue(index["dryRun"])
        self.assertEqual(index["trustManifest"], "lock")
        self.assertEqual(index["shaclSuite"], "not run")
        names = {f["path"] for f in index["files"]}
        self.assertEqual(names, {"README.md", "trust-manifest.json", "trust-manifest.md", "simplifications.json",
                                 "simplifications.md", "w3c-report.json", "w3c-report.md", "reproducibility.md",
                                 "provenance.md", "compliance-mapping.md"})
        self.assertEqual(names | {"index.json"}, {p.name for p in out.iterdir()})
        for f in index["files"]:
            self.assertEqual(hashlib.sha256((out / f["path"]).read_bytes()).hexdigest(), f["sha256"], f["path"])
        self.assertIn("Dry run", (out / "trust-manifest.md").read_text(encoding="utf-8"))
        for f in names:
            self.assertNotRegex((out / f).read_text(encoding="utf-8"), r"\{\{[A-Z_]+\}\}", f)

    # A full run builds every proven package and generates the manifest: minutes on a cold build,
    # so it runs only with LEANRDF_ASSURANCE_FULL=1 (the release workflow runs the real thing).
    # @tg: verifies:: [[openspec:assurance-pack#Trust manifest in the pack#The full pack carries the generated manifest]] {level: e2e}
    @unittest.skipUnless(os.environ.get("LEANRDF_ASSURANCE_FULL") == "1", "set LEANRDF_ASSURANCE_FULL=1 to build")
    def test_full_pack_generates_manifest(self):
        out, log = self.tmp(), self.tmp() / "shacl.log"
        log.write_text("W3C SHACL Core: 1 passed, 0 skipped\n", encoding="utf-8")
        code, _, err = run("--out", str(out), "--shacl-log", str(log))
        self.assertEqual(code, 0, err)
        index = json.loads((out / "index.json").read_text(encoding="utf-8"))
        self.assertEqual((index["dryRun"], index["trustManifest"]), (False, "generated"))
        manifest = json.loads((out / "trust-manifest.json").read_text(encoding="utf-8"))
        self.assertEqual(manifest["commit"], index["commit"])
        self.assertEqual(len(manifest["executables"]), 5)

    # @tg: verifies:: [[openspec:assurance-pack#Assurance pack script#A wrong version fails]] {level: unit}
    def test_wrong_version_fails(self):
        code, _, err = run("--dry-run", "--out", str(self.tmp()), "--version", "v0.0.0")
        self.assertEqual(code, 1)
        self.assertIn("is not LeanRDF.release", err)

    # @tg: verifies:: [[openspec:assurance-pack#W3C report#Every suite is reported]] {level: integration}
    def test_report_names_every_suite(self):
        out = self.tmp()
        code, _, err = run("--dry-run", "--out", str(out))
        self.assertEqual(code, 0, err)
        report = json.loads((out / "w3c-report.json").read_text(encoding="utf-8"))
        ids = [s["id"] for s in report["suites"]]
        for want in ("rdf11-ntriples", "rdf12-turtle", "rdf11-rdfxml", "rdfc10", "sparql11-syntax", "sparql11-eval",
                     "shacl-core", "rdf12-semantics", "owl2-inconsistency"):
            self.assertIn(want, ids)
        for s in report["suites"]:
            if s["passed"] is not None:
                self.assertGreater(s["passed"], 0, s["id"])
                self.assertEqual(s["failed"], 0, s["id"])
        shacl = next(s for s in report["suites"] if s["id"] == "shacl-core")
        self.assertIsNone(shacl["passed"])

    # @tg: verifies:: [[openspec:assurance-pack#W3C report#SHACL counts come from the suite run]] {level: unit}
    def test_shacl_log_is_read(self):
        out, log = self.tmp(), self.tmp() / "shacl.log"
        log.write_text("build ok\nW3C SHACL Core: 98 passed, 0 skipped\n", encoding="utf-8")
        code, _, err = run("--dry-run", "--out", str(out), "--shacl-log", str(log))
        self.assertEqual(code, 0, err)
        shacl = next(s for s in json.loads((out / "w3c-report.json").read_text())["suites"] if s["id"] == "shacl-core")
        self.assertEqual((shacl["passed"], shacl["skipped"]), (98, 0))

    def fake_root(self, runner_src, index_lines):
        root = self.tmp()
        (root / "T").mkdir()
        (root / "T/W3C.lean").write_text(runner_src, encoding="utf-8")
        (root / "T/data").mkdir()
        (root / "T/data/index.txt").write_text("\n".join(index_lines) + "\n", encoding="utf-8")
        suite = {"id": "fake", "title": "Fake", "package": "leanrdf", "ci": "core", "runner": "T/W3C.lean",
                 "guards": [('return (← runKind "x"', [("positive syntax", "passed"), ("negative syntax", "passed")]),
                            ("run", [("evaluation", "passed")])],
                 "index": [("T/data", "positive", "positive syntax"), ("T/data", "negative", "negative syntax")]}
        return root, suite

    RUNNER = ('/-- Run it; return (String × String) -/\ndef runKind := 0\n\n'
              '/-- info: (2, 1) -/\n#guard_msgs in\n#eval return (← runKind "x" "positive", ← runKind "x" "negative")\n\n'
              '/--\ninfo: a note printed first\n---\ninfo: 3\n-/\n#guard_msgs in\n#eval run\n')

    # @tg: verifies:: [[openspec:assurance-pack#W3C report#Counts are the pinned counts]] {level: unit}
    def test_pinned_counts_are_read(self):
        root, suite = self.fake_root(self.RUNNER, ["positive a.nt", "positive b.nt", "negative c.nt"])
        old = (assurance.ROOT, assurance.SUITES)
        assurance.ROOT, assurance.SUITES = root, [suite]
        try:
            report, problems = assurance.w3c_report(type("A", (), {"shacl_log": None, "dry_run": True})(), print, set())
        finally:
            assurance.ROOT, assurance.SUITES = old
        self.assertEqual(problems, [])
        s = report["suites"][0]
        self.assertEqual(s["categories"], {"positive syntax": 2, "negative syntax": 1, "evaluation": 3})
        self.assertEqual((s["passed"], s["failed"], s["skipped"]), (6, 0, 0))

    # @tg: verifies:: [[openspec:assurance-pack#W3C report#A count that disagrees with the suite index fails]] {level: unit}
    def test_index_disagreement_fails(self):
        root, suite = self.fake_root(self.RUNNER, ["positive a.nt", "negative c.nt"])
        old = (assurance.ROOT, assurance.SUITES)
        assurance.ROOT, assurance.SUITES = root, [suite]
        try:
            _, problems = assurance.w3c_report(type("A", (), {"shacl_log": None, "dry_run": True})(), print, set())
        finally:
            assurance.ROOT, assurance.SUITES = old
        self.assertEqual(len(problems), 1)
        self.assertIn("lists 1 `positive` tests, the runner pins 2", problems[0])

    # @tg: verifies:: [[openspec:assurance-pack#Simplifications with their impact#Every section is in the pack]] {level: unit}
    def test_every_simplification_has_an_impact(self):
        src = (ROOT / "tg.md/simplifications.md").read_text(encoding="utf-8")
        items = assurance.simplifications()
        self.assertEqual(len(items), len(re.findall(r"^## ", src, re.M)))
        for s in items:
            self.assertIn(s["impact"], assurance.IMPACT, s["title"])
            self.assertTrue(s["source"], s["title"])
            self.assertTrue(s["summary"], s["title"])

    # @tg: verifies:: [[openspec:assurance-pack#Reproducible pack tarball#The same files give the same bytes]] {level: unit}
    def test_tarball_is_reproducible(self):
        pack = self.tmp()
        for name, text in (("b.json", "{}\n"), ("a.md", "# a\n")):
            (pack / name).write_text(text, encoding="utf-8")
        p1, d1 = assurance.tarball(pack, ["b.json", "a.md"], self.tmp(), "9.9.9", 1700000000)
        p2, d2 = assurance.tarball(pack, ["a.md", "b.json"], self.tmp(), "9.9.9", 1700000000)
        self.assertEqual(d1, d2)
        self.assertEqual(p1.read_bytes(), p2.read_bytes())
        with tarfile.open(p1) as tar:
            members = tar.getmembers()
        self.assertEqual([m.name for m in members],
                         ["leanrdf-9.9.9-assurance", "leanrdf-9.9.9-assurance/a.md", "leanrdf-9.9.9-assurance/b.json"])
        self.assertTrue(all(m.mtime == 1700000000 and m.uid == 0 and m.uname == "" for m in members))
        self.assertEqual((p1.parent / f"{p1.name}.sha256").read_text(), f"{d1}  {p1.name}\n")

    # @tg: verifies:: [[openspec:assurance-pack#Compliance mapping#The mapping says it is not legal advice]] {level: unit}
    def test_compliance_mapping_scope(self):
        out = self.tmp()
        self.assertEqual(run("--dry-run", "--out", str(out))[0], 0)
        text = (out / "compliance-mapping.md").read_text(encoding="utf-8")
        self.assertIn("not legal advice", text)
        for needle in ("Article 12", "Article 15", "ISO/IEC 42001", "Not provided"):
            self.assertIn(needle, text)

    # @tg: verifies:: [[openspec:assurance-pack#Release digests#Digests of the staged executables are recorded]] {level: unit}
    def test_release_digests(self):
        dist = self.tmp()
        stage = dist / "leanrdf-9.9.9-linux-x86_64"
        stage.mkdir()
        (stage / "SHA256SUMS").write_text("aa  bin/leanrdf-check\nbb  README.md\n", encoding="utf-8")
        (dist / "leanrdf-9.9.9-linux-x86_64.tar.gz").write_bytes(b"x")
        rd = assurance.release_digests(dist)
        self.assertEqual(rd, [{"tarball": "leanrdf-9.9.9-linux-x86_64.tar.gz",
                               "sha256": hashlib.sha256(b"x").hexdigest(),
                               "files": {"bin/leanrdf-check": "aa", "README.md": "bb"}}])


if __name__ == "__main__":
    unittest.main(verbosity=2)
