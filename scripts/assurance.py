#!/usr/bin/env python3
"""Build the assurance pack of a LeanRDF release (OpenSpec capability `assurance-pack`).

The pack is a directory a third party can read without building anything: what LeanRDF claims
(the main theorems and their axioms), what it leaves out (the simplifications), how it was tested
(the W3C suites), how to check the release files (provenance, reproducibility) and how this maps to
the EU AI Act and ISO/IEC 42001 (an engineering mapping, not legal advice). Nothing in it is new
evidence: it packages what the repository already produces.

    python3 scripts/assurance.py [--out DIR] [--version V] [--trust-manifest FILE]
                                 [--shacl-log FILE] [--dist DIR] [--tarball DIR] [--dry-run]

Files written to DIR (default `assurance/`):
  trust-manifest.json, trust-manifest.md   the output of `leanrdf-trust manifest`, and a summary
  simplifications.json, simplifications.md the sections of tg.md/simplifications.md with impact
  w3c-report.json, w3c-report.md           passed, failed and skipped per W3C suite
  release-digests.json                     with --dist: the digests of the staged executables
  reproducibility.md, provenance.md, compliance-mapping.md, README.md
  index.json                               every other file with its sha256 and size

A full run builds what it reads: `scripts/trust-prebuild.sh`, then `leanrdf-trust manifest`
(which fails on any difference from trust/manifest.lock.json), then `lake test` in shacl/ for the
SHACL suite. `--trust-manifest` and `--shacl-log` reuse outputs made elsewhere. `--dry-run` runs
no Lean: the trust part comes from --trust-manifest or else from trust/manifest.lock.json (marked
so), and the SHACL suite from --shacl-log or else is marked not run. `--tarball DIR` also writes
DIR/leanrdf-VERSION-assurance.tar.gz and its .sha256, byte-identical for the same commit.
Exit 0 on success, 1 on a failed check, 2 on a usage error.
"""
import argparse, ast, gzip, hashlib, io, json, re, subprocess, sys, tarfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TEMPLATES = ROOT / "scripts" / "assurance"


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def release_version():
    src = (ROOT / "LeanRDF/Cert/Envelope.lean").read_text(encoding="utf-8")
    m = re.search(r'^def release : String := "(.*)"$', src, re.M)
    if not m:
        raise SystemExit("assurance: no LeanRDF.release in LeanRDF/Cert/Envelope.lean")
    return m.group(1)


def git(*args):
    return subprocess.run(["git", "-C", str(ROOT), *args], capture_output=True, text=True,
                          check=True).stdout.strip()


def dump(obj):
    return json.dumps(obj, indent=2, ensure_ascii=False) + "\n"


# ---------------------------------------------------------------------------------------------
# Trust-base manifest

# @tg: implements:: [[openspec:assurance-pack#Trust manifest in the pack]]
def trust_manifest(args, log):
    """The manifest as JSON text, and where it came from: generated, given, or the lock."""
    if args.trust_manifest:
        text = Path(args.trust_manifest).read_text(encoding="utf-8")
        return text, "given"
    if args.dry_run:
        lock = json.loads((ROOT / "trust/manifest.lock.json").read_text(encoding="utf-8"))
        lock = {"source": "trust/manifest.lock.json (dry run: not generated)", **lock}
        return dump(lock), "lock"
    log("== trust: build every proven package with its test library")
    subprocess.run([str(ROOT / "scripts/trust-prebuild.sh")], check=True, stdout=2)
    log("== trust: leanrdf-trust manifest (compares with trust/manifest.lock.json)")
    out = ROOT / "trust/.lake/assurance-trust-manifest.json"
    # TrustAll is what the generator loads at run time; building only the executable leaves it unbuilt
    subprocess.run(["lake", "build", "TrustAll", "leanrdf-trust"], cwd=ROOT / "trust", check=True,
                   stdout=2)
    subprocess.run(["lake", "exe", "leanrdf-trust", "manifest", "--out", str(out)],
                   cwd=ROOT / "trust", check=True, stdout=2)
    return out.read_text(encoding="utf-8"), "generated"


def trust_summary(m, source, version):
    lines = [f"# Trust base of LeanRDF {version}", ""]
    if source == "lock":
        lines += ["**Dry run.** This file summarizes `trust/manifest.lock.json`, the committed lock, "
                  "not a manifest generated from the built packages. A release pack is generated.", ""]
    theorems = m.get("theorems", [])
    clean = [t for t in theorems if t.get("clean", set(t.get("axioms", [])) <= set(m.get("permittedAxioms", ["propext", "Classical.choice", "Quot.sound"])))]
    nd = m.get("nativeDecide", [])
    lines += [
        "`trust-manifest.json` is the output of `lake exe leanrdf-trust manifest` (package `trust/`). "
        "Each axiom list is read from the Lean environment with `Lean.collectAxioms`, the function "
        "behind `#print axioms`; nothing in it is written by hand. The `trust` CI job fails when the "
        "theorems, their axioms or the `native_decide` declarations differ from `trust/manifest.lock.json`.",
        "",
        "| | |", "|---|---|",
        f"| Commit | `{m.get('commit', 'n/a')}` |",
        f"| Lean toolchain | `{m.get('toolchain', 'n/a')}` |",
        f"| Permitted axioms | {', '.join('`'+a+'`' for a in m.get('permittedAxioms', [])) or 'n/a'} |",
        f"| Main theorems | {len(theorems)} |",
        f"| Main theorems on the permitted axioms only | {len(clean)} |",
        f"| `native_decide` declarations (each with a reason) | {len(nd)} |",
        f"| Trusted executables with source digests | {len(m.get('executables', []))} |",
        "",
    ]
    if theorems and len(clean) != len(theorems):
        lines += ["Theorems with further axioms:", ""]
        lines += [f"- `{t['name']}`: {', '.join(t.get('axioms', []))}" for t in theorems if t not in clean]
        lines += [""]
    native_main = sum(1 for t in theorems if any("_native" in a for a in t.get("axioms", [])))
    nd_modules = sorted({d.get("module", "") for d in nd})
    if nd:
        lines += ["`native_decide` trusts the compiler for one closed computation. It is used in these "
                  "modules: " + ", ".join(f"`{x}`" for x in nd_modules) + ". "
                  f"{native_main} of the main theorems name a `native_decide` axiom.", ""]
    exes = m.get("executables", [])
    if exes:
        lines += ["| Trusted executable | Source files | Digest of the sources | Stands for |", "|---|---|---|---|"]
        for e in exes:
            stands = ", ".join(f"`{s}`" for s in e.get("theorems", e.get("standsFor", [])))
            lines.append(f"| `{e.get('name')}` | {len(e.get('files', []))} | `{e.get('digest', '')[:16]}…` | {stands} |")
        lines += [""]
    return "\n".join(lines)


# ---------------------------------------------------------------------------------------------
# Simplifications

# @tg: implements:: [[openspec:assurance-pack#Simplifications with their impact]]
def simplifications():
    """The `##` sections of tg.md/simplifications.md: title, leading paragraph, impact, source and
    the constraints each departs from. The same reading as trust/LeanRDFTrust/Simplifications.lean."""
    src = (ROOT / "tg.md/simplifications.md").read_text(encoding="utf-8")
    out = []
    for block in re.split(r"^## ", src, flags=re.M)[1:]:
        title, _, body = block.partition("\n")
        paras = [p.strip() for p in body.strip().split("\n\n") if p.strip()]
        summary = next((p for p in paras if not p.startswith("- ")), "")
        def edge(key):
            return [m.group(1).strip() for m in re.finditer(rf"^- {key}:: (.*)$", body, re.M)]
        def links(key):
            return [re.sub(r"\s*\{.*\}$", "", v) for v in edge(key)]
        out.append({
            "title": title.strip(),
            "impact": (edge("impact") or [""])[0],
            "source": (edge("source") or [""])[0],
            "summary": " ".join(summary.split()),
            "deviatesFrom": [re.sub(r"^\[\[|\]\]$", "", l) for l in links("deviates_from")],
            "explainedBy": [re.sub(r"^\[\[|\]\]$", "", l) for l in links("explained_by")],
            "anchor": f"tg.md/simplifications.md#{title.strip()}",
        })
    return out


IMPACT = {
    "soundness-neutral": "Soundness-neutral: the theorems hold as stated; the formalization reads the W3C text more narrowly or more generally without weakening any verdict.",
    "incompleteness": "Incompleteness: some true entailments or answers are not found; a missing result is `unknown`, never a wrong `proven`.",
    "scope": "Scope: a part of a W3C specification or a platform is not covered; nothing is claimed about it.",
    "interoperability": "Interoperability: an extension or reading another implementation may not share; LeanRDF's own verdicts are unaffected.",
    "assurance": "Assurance: a property is tested, not proven; a failure of it can reject good input but cannot make a wrong verdict pass.",
}


def simplifications_md(items, version):
    lines = [f"# Simplifications of LeanRDF {version}", "",
             "The knowing departures of the formalization from the W3C texts, from "
             "`tg.md/simplifications.md`. Each has an impact class:", ""]
    lines += [f"- {v}" for v in IMPACT.values()]
    lines += [""]
    for impact in IMPACT:
        group = [s for s in items if s["impact"] == impact]
        if not group:
            continue
        lines += [f"## {impact} ({len(group)})", "", "| Simplification | Source | What it means |", "|---|---|---|"]
        for s in group:
            text = s["summary"].replace("|", "\\|")
            lines.append(f"| {s['title']} | {s['source']} | {text} |")
        lines += [""]
    other = [s for s in items if s["impact"] not in IMPACT]
    if other:
        lines += ["## without an impact class", ""] + [f"- {s['title']}" for s in other] + [""]
    return "\n".join(lines)


# ---------------------------------------------------------------------------------------------
# W3C report

# Each runner checks its suite at build time and pins the counts with `#guard_msgs`: a build of
# the test library fails when a count changes or any test fails. The report reads those pinned
# counts, and for the line-indexed suites compares them with the generated `index.txt`. `fields`
# names the components of the pinned value: (label, role), role passed, skipped, unknown or note.
SUITES = [
    {"id": "rdf11-ntriples", "title": "RDF 1.1 N-Triples", "package": "leanrdf", "ci": "core",
     "runner": "Tests/NTriples/W3C.lean", "guards": [
        ('runSuite "positive" (withRoundTrip := false)', [("positive syntax", "passed")]),
        ('runSuite "negative" (withRoundTrip := false)', [("negative syntax", "passed")])],
     "index": [("Tests/data/rdf-n-triples", "positive", "positive syntax"),
               ("Tests/data/rdf-n-triples", "negative", "negative syntax")]},
    {"id": "rdf12-ntriples", "title": "RDF 1.2 N-Triples (syntax and C14N)", "package": "leanrdf", "ci": "core",
     "runner": "Tests/NTriples/W3C12.lean", "guards": [
        ('return (← runKind "rdf12-n-triples/syntax"', [("positive syntax", "passed"), ("negative syntax", "passed")]),
        ('runKind "rdf12-n-triples/c14n"', [("canonical form", "passed")])],
     "index": [("Tests/data/rdf12-n-triples/syntax", "positive", "positive syntax"),
               ("Tests/data/rdf12-n-triples/syntax", "negative", "negative syntax"),
               ("Tests/data/rdf12-n-triples/c14n", "c14n", "canonical form")]},
    {"id": "rdf11-nquads", "title": "RDF 1.1 N-Quads", "package": "leanrdf", "ci": "core",
     "runner": "Tests/Datasets/W3C.lean", "guards": [
        ('return (← runKind "rdf-n-quads"', [("positive syntax", "passed"), ("negative syntax", "passed")])],
     "index": [("Tests/data/rdf-n-quads", "positive", "positive syntax"),
               ("Tests/data/rdf-n-quads", "negative", "negative syntax")]},
    {"id": "rdf12-nquads", "title": "RDF 1.2 N-Quads (syntax and C14N)", "package": "leanrdf", "ci": "core",
     "runner": "Tests/NTriples/W3C12.lean", "guards": [
        ('return (← runKind "rdf12-n-quads/syntax"', [("positive syntax", "passed"), ("negative syntax", "passed"),
                                                     ("canonical form", "passed")])],
     "index": [("Tests/data/rdf12-n-quads/syntax", "positive", "positive syntax"),
               ("Tests/data/rdf12-n-quads/syntax", "negative", "negative syntax"),
               ("Tests/data/rdf12-n-quads/c14n", "c14n", "canonical form")]},
    {"id": "rdf11-turtle", "title": "RDF 1.1 Turtle", "package": "leanrdf", "ci": "core",
     "runner": "Tests/Turtle/W3C.lean", "guards": [
        ('runKind "positive"', [("positive syntax", "passed")]),
        ('runKind "negative"', [("negative syntax", "passed")]),
        ('runKind "eval"', [("evaluation", "passed")])],
     "index": [("Tests/data/rdf-turtle", "positive", "positive syntax"),
               ("Tests/data/rdf-turtle", "negative", "negative syntax"),
               ("Tests/data/rdf-turtle", "eval", "evaluation")]},
    {"id": "rdf12-turtle", "title": "RDF 1.2 Turtle", "package": "leanrdf", "ci": "core",
     "runner": "Tests/Turtle/W3C12.lean", "guards": [
        ('runKind "rdf12-turtle" "syntax" "positive"', [("positive syntax", "passed")]),
        ('runKind "rdf12-turtle" "syntax" "negative"', [("negative syntax", "passed")]),
        ('runKind "rdf12-turtle" "eval" "eval"', [("evaluation", "passed")])],
     "index": [("Tests/data/rdf12-turtle/syntax", "positive", "positive syntax"),
               ("Tests/data/rdf12-turtle/syntax", "negative", "negative syntax"),
               ("Tests/data/rdf12-turtle/eval", "eval", "evaluation")]},
    {"id": "rdf11-trig", "title": "RDF 1.1 TriG", "package": "leanrdf", "ci": "core",
     "runner": "Tests/Datasets/W3C.lean", "guards": [
        ('return (← runKind "rdf-trig"', [("positive syntax", "passed"), ("negative syntax", "passed"),
                                         ("evaluation", "passed")])],
     "index": [("Tests/data/rdf-trig", "positive", "positive syntax"),
               ("Tests/data/rdf-trig", "negative", "negative syntax"),
               ("Tests/data/rdf-trig", "eval", "evaluation")]},
    {"id": "rdf12-trig", "title": "RDF 1.2 TriG", "package": "leanrdf", "ci": "core",
     "runner": "Tests/Turtle/W3C12.lean", "guards": [
        ('return (← runKind "rdf12-trig"', [("positive syntax", "passed"), ("negative syntax", "passed"),
                                           ("evaluation", "passed")])],
     "index": [("Tests/data/rdf12-trig/syntax", "positive", "positive syntax"),
               ("Tests/data/rdf12-trig/syntax", "negative", "negative syntax"),
               ("Tests/data/rdf12-trig/eval", "eval", "evaluation")]},
    {"id": "rdf11-rdfxml", "title": "RDF 1.1 RDF/XML", "package": "leanrdf", "ci": "core",
     "runner": "Tests/RdfXml/W3C.lean", "guards": [
        ('return (← runKind suiteDir', [("evaluation", "passed"), ("negative syntax", "passed")])],
     "index": [("Tests/data/rdf-xml", "eval", "evaluation"), ("Tests/data/rdf-xml", "negative", "negative syntax")]},
    {"id": "rdf12-rdfxml", "title": "RDF 1.2 RDF/XML", "package": "leanrdf", "ci": "core",
     "runner": "Tests/RdfXml/W3C12.lean", "guards": [
        ('return (← RdfXmlW3C.runKind', [("evaluation", "passed"), ("negative syntax", "passed")])],
     "index": [("Tests/data/rdf12-rdf-xml/eval", "eval", "evaluation"),
               ("Tests/data/rdf12-rdf-xml/eval", "negative", "negative syntax")]},
    {"id": "rdfc10", "title": "RDF Dataset Canonicalization (RDFC-1.0)", "package": "leanrdf", "ci": "core",
     "runner": "Tests/Canon/W3C.lean", "guards": [
        ("run", [("evaluation", "passed"), ("issued-identifier map", "passed"), ("negative (work limit)", "passed")])],
     "index": [("Tests/data/rdf-canon", "eval", "evaluation"), ("Tests/data/rdf-canon", "map", "issued-identifier map"),
               ("Tests/data/rdf-canon", "negative", "negative (work limit)")],
     "note": "Canonicity (isomorphic inputs give equal outputs) is proven for the evaluation tests with distinct first-degree hashes; the runner pins that number."},
    {"id": "sparql11-syntax", "title": "SPARQL 1.1 Query: syntax", "package": "leanrdf-sparql", "ci": "sparql",
     "runner": "sparql/SparqlTests/W3C.lean", "skips": "sparql/SparqlTests/data/skip.txt", "guards": [
        ('runChecked ["syntax-query"]', [("syntax", "passed"), ("skipped", "skipped")])]},
    {"id": "sparql11-eval", "title": "SPARQL 1.1 Query: evaluation", "package": "leanrdf-sparql", "ci": "sparql",
     "runner": "sparql/SparqlTests/W3C.lean", "skips": "sparql/SparqlTests/data/skip.txt", "guards": [
        ("runChecked queryDirs", [("evaluation", "passed"), ("skipped", "skipped")])],
     "note": "The evaluation directories run are listed in `queryDirs` of the runner; update, service and entailment tests are not in them."},
    {"id": "shacl-core", "title": "SHACL Core", "package": "leanrdf-shacl", "ci": "shacl",
     "runner": "shacl/ShaclTestsMain.lean", "skips": "shacl/ShaclTests/data/skip.txt", "shacl": True},
    {"id": "rdf12-semantics", "title": "RDF 1.2 Semantics (entailment)", "package": "leanrdf-elpi", "ci": "elpi",
     "runner": "elpi/BridgeTests/Rdf12Semantics.lean",
     "skips": "elpi/BridgeTests/data/rdf12-semantics/expected-not-run.txt", "guards": [
        ("runSuite", [("positive entailment, certified", "passed"), ("negative entailment, not derived", "passed"),
                      ("inconsistent, clash certified", "passed"), ("expected not run", "skipped")])]},
    {"id": "rdf12-semantics-countermodels", "title": "RDF 1.2 Semantics: countermodels", "package": "leanrdf-elpi",
     "ci": "elpi", "runner": "elpi/BridgeTests/Countermodel.lean", "guards": [
        ("runRefutations", [("negative tests refuted by a checked countermodel", "passed"),
                            ("negative tests left unknown", "unknown"),
                            ("positive tests never refuted", "passed")])],
     "inTotals": False,
     "note": "The tests of the RDF 1.2 Semantics suite again, through the countermodel finder and checker; not added to the totals."},
    {"id": "owl2-inconsistency", "title": "OWL 2 inconsistency tests (fixed-arity OWL 2 RL fragment)",
     "package": "leanrdf-elpi", "ci": "elpi", "runner": "elpi/BridgeTests/OwlInconsistency.lean",
     "skips": "elpi/BridgeTests/data/owl2-inconsistency/index.tsv", "guards": [
        ("show IO _ from do", [("inconsistency certified", "passed"), ("outside the fragment", "skipped"),
                               ("clash rules used", "note")])]},
]

GUARD = re.compile(r"/--((?:(?!-/).)*)-/\s*#guard_msgs in\s*#eval\s+(.*?)(?=\n\s*\n|\n--|\n/--|\nend |\Z)", re.S)


def lean_value(text):
    """A pinned `info:` value: numbers, strings, lists and tuples, read as Python literals."""
    return ast.literal_eval(text.strip())


def pinned(runner, prefix):
    src = (ROOT / runner).read_text(encoding="utf-8")
    hits = [(doc, ev) for doc, ev in GUARD.findall(src) if ev.strip().startswith(prefix)]
    if len(hits) != 1:
        raise ValueError(f"{runner}: {len(hits)} #guard_msgs blocks evaluate `{prefix}…`, expected 1")
    infos = re.split(r"^---\s*$", hits[0][0], flags=re.M)
    value = lean_value(re.sub(r"^\s*info:", "", infos[-1].strip()))
    return value if isinstance(value, tuple) else (value,)


def index_count(d, kind):
    return sum(1 for l in (ROOT / d / "index.txt").read_text(encoding="utf-8").splitlines()
               if l.split(" ", 1)[0] == kind)


def skip_reasons(path):
    """Reasons of a skip list, counted: `KEY REASON`, `NAME: REASON` or `skipped\\tTEST\\tREASON` lines."""
    reasons = {}
    for l in (ROOT / path).read_text(encoding="utf-8").splitlines():
        if not l.strip() or l.startswith("#"):
            continue
        if path.endswith(".tsv"):
            cols = l.split("\t")
            if cols[0] != "skipped":
                continue
            r = cols[2] if len(cols) > 2 else "unspecified"
        elif ": " in l:
            r = l.split(": ", 1)[1].split(" (")[0]
        else:
            r = l.split()[1] if len(l.split()) > 1 else "unspecified"
        reasons[r] = reasons.get(r, 0) + 1
    return reasons


def shacl_counts(args, log, built):
    """Passed and skipped of the SHACL Core suite, from `lake test` in shacl/ or a saved log."""
    if args.shacl_log:
        text = Path(args.shacl_log).read_text(encoding="utf-8")
    elif args.dry_run:
        return None
    else:
        log("== shacl: lake test (W3C SHACL Core)")
        r = subprocess.run(["lake", "test"], cwd=ROOT / "shacl", capture_output=True, text=True)
        text = r.stdout + r.stderr
        if r.returncode != 0:
            sys.stderr.write(text)
            raise SystemExit("assurance: the SHACL suite failed")
        built.add("leanrdf-shacl")
    m = re.search(r"W3C SHACL Core: (\d+) passed, (\d+) skipped", text)
    if not m:
        raise SystemExit("assurance: no `W3C SHACL Core: N passed, M skipped` line in the SHACL output")
    return int(m.group(1)), int(m.group(2))


# @tg: implements:: [[openspec:assurance-pack#W3C report]]
def w3c_report(args, log, built):
    suites, problems = [], []
    for s in SUITES:
        entry = {"id": s["id"], "title": s["title"], "package": s["package"], "runner": s["runner"],
                 "categories": {}, "passed": 0, "failed": 0, "skipped": 0, "unknown": 0}
        notes = []
        if s.get("shacl"):
            c = shacl_counts(args, log, built)
            if c is None:
                entry.update(status="not run (dry run)", passed=None, failed=None, skipped=None, unknown=None)
                entry["evidence"] = "Printed by `lake test` in shacl/; not run in a dry run"
            else:
                entry["categories"] = {"core": c[0]}
                entry.update(passed=c[0], skipped=c[1], status="run")
                entry["evidence"] = "Printed by `lake test` in shacl/ (`W3C SHACL Core: N passed, M skipped`), which exits 1 on any failure"
        else:
            for prefix, fields in s["guards"]:
                try:
                    value = pinned(s["runner"], prefix)
                except (ValueError, SyntaxError) as e:
                    problems.append(str(e))
                    continue
                if len(value) != len(fields):
                    problems.append(f"{s['runner']}: `{prefix}…` pins {len(value)} values, the report names {len(fields)}")
                    continue
                for (label, role), v in zip(fields, value):
                    n = len(v) if isinstance(v, list) and role != "note" else v
                    if role == "note":
                        notes.append(f"{label}: {', '.join(v) if isinstance(v, list) else v}")
                        continue
                    entry["categories"][label] = entry["categories"].get(label, 0) + n
                    if role == "passed":
                        entry["passed"] += n
                    elif role == "skipped":
                        entry["skipped"] += n
                    elif role == "unknown":
                        entry["unknown"] += n
            entry["status"] = "pinned"
            entry["evidence"] = (f"Counts pinned by `#guard_msgs` in `{s['runner']}`; building the test library "
                                 "fails on a different count or on any failing test")
            for d, kind, label in s.get("index", []):
                n = index_count(d, kind)
                if entry["categories"].get(label) != n:
                    problems.append(f"{s['id']}: `{d}/index.txt` lists {n} `{kind}` tests, the runner pins {entry['categories'].get(label)}")
            if s.get("index"):
                entry["indexAgrees"] = True
        if s.get("skips"):
            entry["skipReasons"] = skip_reasons(s["skips"])
            entry["skipList"] = s["skips"]
        if s.get("inTotals") is False:
            entry["inTotals"] = False
        entry["checkedIn"] = ("this pack's build" if s["package"] in built else f"CI job `{s['ci']}` (`.github/workflows/ci.yaml`)")
        if s.get("note"):
            notes.append(s["note"])
        if notes:
            entry["notes"] = notes
        suites.append(entry)
    run = [e for e in suites if e["passed"] is not None and e.get("inTotals", True)]
    totals = {k: sum(e[k] for e in run) for k in ("passed", "failed", "skipped", "unknown")}
    return {"suites": suites, "totals": totals}, problems


def w3c_md(report, version):
    lines = [f"# W3C test suites: LeanRDF {version}", "",
             "Every runner checks its suite when its test library is built, and pins the counts with "
             "`#guard_msgs`: a different count, or any failing test, fails the build. A skipped test "
             "is on a skip list with a reason, and a skipped test that passes fails the run. So "
             "`failed` is 0 for every suite of a release whose CI passed. Counts are tests, not "
             "assertions; a positive syntax test of N-Triples is one test.", "",
             "| Suite | Passed | Failed | Skipped | Unknown | Checked in |", "|---|---:|---:|---:|---:|---|"]
    for e in report["suites"]:
        if e["passed"] is None:
            lines.append(f"| {e['title']} | not run | | | | {e['status']} |")
            continue
        mark = " (not in the totals)" if e.get("inTotals") is False else ""
        lines.append(f"| {e['title']}{mark} | {e['passed']} | {e['failed']} | {e['skipped']} | {e['unknown']} | {e['checkedIn']} |")
    t = report["totals"]
    lines += [f"| **Total** | **{t['passed']}** | **{t['failed']}** | **{t['skipped']}** | **{t['unknown']}** | |", ""]
    for e in report["suites"]:
        lines += [f"## {e['title']}", "", f"Package `{e['package']}`, runner `{e['runner']}`. {e['evidence']}."]
        if e.get("categories"):
            lines += [""] + [f"- {k}: {v}" for k, v in e["categories"].items()]
        if e.get("indexAgrees"):
            lines += ["", "The pinned counts equal the number of tests of each kind in the suite's generated `index.txt`."]
        if e.get("skipReasons"):
            lines += ["", f"Skipped, by reason (`{e['skipList']}`): " + "; ".join(f"{k} ({v})" for k, v in e["skipReasons"].items()) + "."]
        for n in e.get("notes", []):
            lines += ["", n]
        lines += [""]
    return "\n".join(lines)


# ---------------------------------------------------------------------------------------------
# Release digests, templates, index and tarball

# @tg: implements:: [[openspec:assurance-pack#Release digests]]
def release_digests(dist):
    """The SHA256SUMS of every staged tarball directory under DIR, and each tarball's digest."""
    out = []
    for sums in sorted(Path(dist).glob("leanrdf-*/SHA256SUMS")):
        stage = sums.parent
        files = {}
        for l in sums.read_text(encoding="utf-8").splitlines():
            digest, _, name = l.partition("  ")
            files[name.strip()] = digest
        tgz = stage.parent / f"{stage.name}.tar.gz"
        out.append({"tarball": tgz.name,
                    "sha256": sha256_bytes(tgz.read_bytes()) if tgz.exists() else None,
                    "files": files})
    return out


# @tg: implements:: [[openspec:assurance-pack#Compliance mapping]] {note: "fills scripts/assurance/compliance-mapping.md"}
def fill(template, values):
    text = (TEMPLATES / template).read_text(encoding="utf-8")
    for k, v in values.items():
        text = text.replace("{{" + k + "}}", v)
    left = re.findall(r"\{\{[A-Z_]+\}\}", text)
    if left:
        raise SystemExit(f"assurance: {template} has unfilled placeholders {sorted(set(left))}")
    return text


DESCRIBES = {
    "README.md": "What each file of the pack is and how to check it",
    "trust-manifest.json": "Main theorems with their axioms, native_decide declarations, trusted executables with source digests (leanrdf-trust manifest)",
    "trust-manifest.md": "Summary of trust-manifest.json",
    "simplifications.json": "Knowing departures from the W3C texts, each with its impact (tg.md/simplifications.md)",
    "simplifications.md": "The simplifications grouped by impact",
    "w3c-report.json": "Passed, failed and skipped per W3C test suite",
    "w3c-report.md": "The W3C report as tables",
    "release-digests.json": "SHA-256 of the staged executables and tarballs this pack was built with",
    "reproducibility.md": "How to rebuild the executables and compare digests, and the measured result",
    "provenance.md": "How to verify SHA256SUMS and the SLSA build provenance",
    "compliance-mapping.md": "Engineering mapping to EU AI Act Art. 12 and 15 and ISO/IEC 42001 Annex A (not legal advice)",
}


# @tg: implements:: [[openspec:assurance-pack#Pack index]]
def index(out, files, meta):
    entries = []
    for name in sorted(files):
        data = (out / name).read_bytes()
        entries.append({"path": name, "sha256": sha256_bytes(data), "bytes": len(data),
                        "describes": DESCRIBES.get(name, "")})
    return {"pack": "leanrdf-assurance", **meta, "files": entries}


# @tg: implements:: [[openspec:assurance-pack#Reproducible pack tarball]]
def tarball(out, names, dest, version, epoch):
    """A gzip tarball of the pack with sorted entries, fixed owner and mtime: the same bytes for
    the same files."""
    dest.mkdir(parents=True, exist_ok=True)
    top = f"leanrdf-{version}-assurance"
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w", format=tarfile.PAX_FORMAT) as tar:
        d = tarfile.TarInfo(top)
        d.type, d.mode, d.mtime = tarfile.DIRTYPE, 0o755, epoch
        tar.addfile(d)
        for name in sorted(names):
            data = (out / name).read_bytes()
            ti = tarfile.TarInfo(f"{top}/{name}")
            ti.size, ti.mode, ti.mtime = len(data), 0o644, epoch
            tar.addfile(ti, io.BytesIO(data))
    path = dest / f"{top}.tar.gz"
    with open(path, "wb") as f, gzip.GzipFile(filename="", mode="wb", fileobj=f, mtime=epoch, compresslevel=9) as gz:
        gz.write(buf.getvalue())
    digest = sha256_bytes(path.read_bytes())
    (dest / f"{top}.tar.gz.sha256").write_text(f"{digest}  {top}.tar.gz\n", encoding="utf-8")
    return path, digest


# @tg: implements:: [[openspec:assurance-pack#Assurance pack script]]
def main(argv=None):
    p = argparse.ArgumentParser(description="Build the assurance pack of a LeanRDF release.")
    p.add_argument("--out", default=str(ROOT / "assurance"), help="pack directory (default assurance/)")
    p.add_argument("--version", help="the release version; must equal LeanRDF.release (a leading v is dropped)")
    p.add_argument("--trust-manifest", help="use this trust-manifest.json instead of generating one")
    p.add_argument("--shacl-log", help="use the output of `lake test` in shacl/ saved in this file")
    p.add_argument("--dist", help="directory of scripts/dist.sh output: record the digests of the staged tarballs")
    p.add_argument("--tarball", help="also write DIR/leanrdf-VERSION-assurance.tar.gz and its .sha256")
    p.add_argument("--dry-run", action="store_true", help="run no Lean; use the lock and saved outputs")
    try:
        args = p.parse_args(argv)
    except SystemExit as e:
        return 2 if e.code else 0
    log = lambda m: print(m, file=sys.stderr, flush=True)

    version = release_version()
    if args.version and args.version.removeprefix("v") != version:
        print(f"assurance: version {args.version} is not LeanRDF.release {version}", file=sys.stderr)
        return 1
    commit = git("rev-parse", "HEAD")
    epoch = int(git("log", "-1", "--format=%ct"))
    date = git("log", "-1", "--format=%cI")
    out = Path(args.out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    for old in [*DESCRIBES, "index.json"]:  # the files of an earlier pack, and nothing else
        (out / old).unlink(missing_ok=True)
    built = set()
    problems = []

    def write(name, text):
        (out / name).write_text(text, encoding="utf-8")
        files.append(name)
    files = []

    tm_text, tm_source = trust_manifest(args, log)
    if tm_source == "generated":
        built |= {"leanrdf", "leanrdf-owl", "leanrdf-sparql", "leanrdf-shacl", "leanrdf-statements",
                  "leanrdf-check", "leanrdf-gate", "leanrdf-decide"}
    tm = json.loads(tm_text)
    if tm_source != "lock" and tm.get("commit") not in (None, commit):
        problems.append(f"trust manifest is for commit {tm.get('commit')}, the checkout is {commit}")
    write("trust-manifest.json", tm_text if tm_text.endswith("\n") else tm_text + "\n")
    write("trust-manifest.md", trust_summary(tm, tm_source, version))

    simp = simplifications()
    if "simplifications" in tm:
        listed = [(s["title"], s["impact"]) for s in tm["simplifications"]]
        if listed != [(s["title"], s["impact"]) for s in simp]:
            problems.append("the simplifications of the trust manifest differ from tg.md/simplifications.md")
    missing = [s["title"] for s in simp if s["impact"] not in IMPACT]
    if missing:
        problems.append(f"simplifications without a known impact: {missing}")
    write("simplifications.json", dump({"source": "tg.md/simplifications.md", "impactClasses": IMPACT,
                                        "simplifications": simp}))
    write("simplifications.md", simplifications_md(simp, version))

    report, w3c_problems = w3c_report(args, log, built)
    problems += w3c_problems
    write("w3c-report.json", dump(report))
    write("w3c-report.md", w3c_md(report, version))

    if args.dist:
        rd = release_digests(args.dist)
        if not rd:
            problems.append(f"--dist {args.dist}: no staged leanrdf-*/SHA256SUMS")
        write("release-digests.json", dump({"version": version, "commit": commit, "tarballs": rd}))

    values = {"VERSION": version, "COMMIT": commit, "TOOLCHAIN": (ROOT / "lean-toolchain").read_text().strip(),
              "DATE": date[:10], "THEOREMS": str(len(tm.get("theorems", [])))}
    write("reproducibility.md", fill("reproducibility.md", values))
    write("provenance.md", fill("provenance.md", values))
    write("compliance-mapping.md", fill("compliance-mapping.md", values))
    write("README.md", fill("README.md", values))

    meta = {"version": version, "commit": commit, "commitDate": date, "dryRun": bool(args.dry_run),
            "trustManifest": tm_source, "shaclSuite": "not run" if args.dry_run and not args.shacl_log else "run"}
    (out / "index.json").write_text(dump(index(out, files, meta)), encoding="utf-8")

    for e in problems:
        print("FAIL", e, file=sys.stderr)
    if problems:
        print(f"assurance: {len(problems)} problem(s)", file=sys.stderr)
        return 1
    if args.tarball:
        path, digest = tarball(out, files + ["index.json"], Path(args.tarball).resolve(), version, epoch)
        print(f"assurance: {path} {digest}")
    print(f"assurance: {out} ({len(files) + 1} files{', dry run' if args.dry_run else ''})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
