#!/usr/bin/env python3
"""Checks the release contract of LeanRDF (OpenSpec capability `release`).

Offline checks (run in CI): licence files and README, package metadata in both lakefiles, the
CI workflow's jobs and the Pages workflow's action versions. With `--online` it also asks GitHub,
through `gh`, that the repository is public, that the latest CI run on `main` succeeded and that
the `v0.1.0`, `v0.2.0`, `v0.3.0`, `v0.3.1`, `v0.4.0`, `v0.5.0`, `v0.6.0`, `v0.6.1`, `v0.7.0`, `v0.8.0` and
`v0.9.0` releases exist.
Usage: python3 scripts/check_release.py [--online]
"""
import json, re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REPO = "Volland/rdf-lean"
VERSION = "0.9.0"
RELEASES = ("0.1.0", "0.2.0", "0.3.0", "0.3.1", "0.4.0", "0.5.0", "0.6.0", "0.6.1", "0.7.0", "0.8.0", "0.9.0")
PACKAGES = ("lakefile.lean", "elpi/lakefile.lean", "sparql/lakefile.lean", "owl/lakefile.lean",
            "shacl/lakefile.lean", "statements/lakefile.lean", "check/lakefile.lean",
            "gate/lakefile.lean", "decide/lakefile.lean", "fuzz/lakefile.lean", "trust/lakefile.lean", "policy/lakefile.lean",
            "mcp/lakefile.lean")
LICENCE = "MIT OR Apache-2.0"
# The first major version of each action that runs on Node 24, not Node 20.
NODE24 = {"actions/checkout": 5, "actions/setup-python": 6, "actions/upload-pages-artifact": 4,
          "actions/deploy-pages": 5, "actions/upload-artifact": 5, "actions/cache": 5}

def read(rel):
    return (ROOT / rel).read_text(encoding="utf-8")

# @tg: verifies:: [[openspec:release#Licence#Licence files and metadata]] {level: integration}
def check_licence():
    errs = [f"missing {f}" for f in ("LICENSE-MIT", "LICENSE-APACHE") if not (ROOT / f).exists()]
    if "[MIT licence](LICENSE-MIT)" not in read("README.md"):
        errs.append("README does not name the dual licence")
    for lf in ("lakefile.lean", "elpi/lakefile.lean"):
        if f'license := "{LICENCE}"' not in read(lf):
            errs.append(f"{lf} does not declare {LICENCE}")
    return errs

# @tg: verifies:: [[openspec:release#Release version#Every package has the release version]] {level: integration}
def check_metadata():
    errs = []
    for lf in PACKAGES:
        s = read(lf)
        if f'version := v!"{VERSION}"' not in s:
            errs.append(f"{lf}: version is not {VERSION}")
        for field in ("description", "keywords", "homepage"):
            if not re.search(rf"^\s*{field} :=", s, re.M):
                errs.append(f"{lf}: no {field}")
    if "RDF 1.2" not in read("lakefile.lean"):
        errs.append("lakefile.lean: the description does not name RDF 1.2")
    # Envelopes name the release they were written by (LeanRDF.release).
    if f'def release : String := "{VERSION}"' not in read("LeanRDF/Cert/Envelope.lean"):
        errs.append(f"LeanRDF/Cert/Envelope.lean: `release` is not {VERSION}")
    return errs

# The workflow itself is .github/workflows/ci.yaml; tg does not read YAML, so the contract it
# must keep is enforced (and annotated) here.
# @tg: implements:: [[openspec:release#Continuous integration]] {note: "enforces .github/workflows/ci.yaml"}
# @tg: verifies:: [[openspec:release#Continuous integration#CI runs both packages]] {level: integration}
def check_ci_workflow():
    s, errs = read(".github/workflows/ci.yaml"), []
    for needle in ("branches: [main]", "pull_request:", "leanprover/lean-action@v1",
                   "lake-package-directory: elpi", "lake-package-directory: statements",
                   "lake-package-directory: check", "scripts/examples.sh check",
                   "test: true", "scripts/examples.sh statements",
                   "lake-package-directory: gate", "scripts/examples.sh gate",
                   "lake-package-directory: decide", "! grep -q lean-elpi decide/lake-manifest.json",
                   "lake-package-directory: policy", "! grep -q lean-elpi policy/lake-manifest.json",
                   "scripts/examples.sh policy",
                   "lake-package-directory: mcp", "! grep -q lean-elpi mcp/lake-manifest.json",
                   "scripts/examples.sh mcp",
                   "lake exe leanrdf-demo examples/pets.nt examples/query-mammal-owner.nt",
                   "lake-package-directory: fuzz", "timeout-minutes: 15"):
        if needle not in s:
            errs.append(f"ci.yaml lacks `{needle}`")
    return errs

# The kernel replays of the corpus are regenerated in the `check` job, and a changed file fails it.
# @tg: verifies:: [[openspec:kernel-check#Kernel replay of recorded certificates#A stale replay file fails CI]] {level: integration}
# @tg: verifies:: [[openspec:kernel-check#Reasons for native_decide#An unexplained native_decide fails CI]] {level: integration}
def check_trusted_base_jobs():
    s, errs = read(".github/workflows/ci.yaml"), []
    for needle in ("python3 scripts/native_decide.py", "scripts/emit-kernel.sh",
                   "git diff --exit-code -- check/CheckTests/Kernel",
                   "crosscheck/datalog/check-corpus.sh", "crosscheck/datalog/test-disagreement.sh",
                   "timeout-minutes: 60"):
        if needle not in s:
            errs.append(f"ci.yaml lacks `{needle}`")
    return errs

# The trust-base manifest is generated, compared with its lock and uploaded by the `trust` job.
# @tg: implements:: [[openspec:trust-manifest#Manifest lock]] {note: "enforces the trust job of .github/workflows/ci.yaml"}
def check_trust_job():
    s, errs = read(".github/workflows/ci.yaml"), []
    for needle in ("lake-package-directory: trust", "scripts/trust-prebuild.sh",
                   "lake exe leanrdf-trust manifest --out trust-manifest.json",
                   "scripts/trust-digests.sh trust/trust-manifest.json",
                   "actions/upload-artifact@", "path: trust/trust-manifest.json"):
        if needle not in s:
            errs.append(f"ci.yaml lacks `{needle}`")
    if not (ROOT / "trust/manifest.lock.json").exists():
        errs.append("trust/manifest.lock.json is missing")
    return errs

# The second supported toolchain is tested only if CI runs scripts/toolchain.sh on it.
def check_toolchain_job():
    s, errs = read(".github/workflows/ci.yaml"), []
    # a whole line, so a commented-out step does not count
    if not re.search(r"^\s*run: scripts/toolchain\.sh v4\.36\.0\s*$", s, re.M):
        errs.append("ci.yaml does not run `scripts/toolchain.sh v4.36.0`")
    sh = read("scripts/toolchain.sh")
    for p in (Path(f).parent.as_posix() for f in PACKAGES):
        if f" {p} " not in f" {re.search(r'PACKAGES="([^"]*)"', sh).group(1)} ":
            errs.append(f"scripts/toolchain.sh does not build package `{p}`")
    return errs

# @tg: verifies:: [[openspec:release#Continuous integration#Pages actions off Node 20]] {level: integration}
# The weekly oxilite run: cached, time-limited, pinned to fuzz/OXILITE_REV, uploading its report.
# @tg: verifies:: [[openspec:differential-testing#Fuzzing CI budget#The weekly run uploads its report]] {level: integration}
def check_fuzz_workflow():
    s, errs = read(".github/workflows/fuzz-oxilite.yaml"), []
    for needle in ("schedule:", "cron:", "workflow_dispatch:", "timeout-minutes: 60",
                   "actions/cache@", "~/.cargo", "fuzz/OXILITE_REV", "oxilite-cli",
                   "scripts/fuzz.sh", "actions/upload-artifact@", "fuzz/report.md", "fuzz/corpus"):
        if needle not in s:
            errs.append(f"fuzz-oxilite.yaml lacks `{needle}`")
    for action, major in re.findall(r"uses: ([\w/-]+)@v(\d+)", s):
        if action in NODE24 and int(major) < NODE24[action]:
            errs.append(f"fuzz-oxilite.yaml: {action}@v{major} runs on Node 20; use v{NODE24[action]} or later")
    return errs

def check_pages_actions():
    errs = []
    for action, major in re.findall(r"uses: ([\w/-]+)@v(\d+)", read(".github/workflows/pages.yml")):
        if action in NODE24 and int(major) < NODE24[action]:
            errs.append(f"pages.yml: {action}@v{major} still runs on Node 20")
    return errs

def gh(*args):
    return subprocess.run(["gh", *args], capture_output=True, text=True, check=True).stdout

# @tg: implements:: [[openspec:release#Tagged public release]] {note: "checks the release made with gh"}
# @tg: implements:: [[openspec:release#RDF 1.2 release]] {note: "checks the release made with gh"}
# @tg: verifies:: [[openspec:release#Tagged public release#Release exists]] {level: e2e}
# @tg: implements:: [[openspec:release#Statement graphs release]] {note: "checks the release made with gh"}
# @tg: verifies:: [[openspec:release#RDF 1.2 release#Release v0.2.0 exists]] {level: e2e}
# @tg: verifies:: [[openspec:release#Statement graphs release#Release v0.3.0 exists]] {level: e2e}
# @tg: implements:: [[openspec:release#tiramemsu alignment release]] {note: "checks the release made with gh"}
# @tg: verifies:: [[openspec:release#tiramemsu alignment release#Release v0.3.1 exists]] {level: e2e}
# @tg: implements:: [[openspec:release#Proof-carrying answers release]] {note: "checks the release made with gh"}
# @tg: verifies:: [[openspec:release#Proof-carrying answers release#Release v0.4.0 exists]] {level: e2e}
# @tg: implements:: [[openspec:release#Four-valued verdicts release]] {note: "checks the release made with gh"}
# @tg: verifies:: [[openspec:release#Four-valued verdicts release#Release v0.5.0 exists]] {level: e2e}
# @tg: implements:: [[openspec:release#Write gate release]] {note: "checks the release made with gh"}
# @tg: verifies:: [[openspec:release#Write gate release#Release v0.6.0 exists]] {level: e2e}
# @tg: implements:: [[openspec:release#Contributors' release]] {note: "checks the release made with gh"}
# @tg: verifies:: [[openspec:release#Contributors' release#Release v0.6.1 exists]] {level: e2e}
# @tg: implements:: [[openspec:release#OWL contributors' release]] {note: "checks the release made with gh"}
# @tg: verifies:: [[openspec:release#OWL contributors' release#Release v0.7.0 exists]] {level: e2e}
# @tg: implements:: [[openspec:release#Proof-carrying memory release]] {note: "checks the release made with gh"}
# @tg: verifies:: [[openspec:release#Proof-carrying memory release#Release v0.8.0 exists]] {level: e2e}
# @tg: implements:: [[openspec:release#Policy decisions release]] {note: "checks the release made with gh"}
# @tg: verifies:: [[openspec:release#Policy decisions release#Release v0.9.0 exists]] {level: e2e}
def check_online():
    errs = []
    if json.loads(gh("repo", "view", REPO, "--json", "visibility"))["visibility"] != "PUBLIC":
        errs.append("the repository is not public")
    runs = json.loads(gh("run", "list", "-R", REPO, "--workflow", "CI", "--branch", "main",
                         "--limit", "1", "--json", "conclusion,status"))
    if not runs or runs[0]["conclusion"] != "success":
        errs.append(f"the latest CI run on main is not green: {runs}")
    for version in RELEASES:
        try:
            tag = json.loads(gh("release", "view", f"v{version}", "-R", REPO, "--json", "tagName"))["tagName"]
            if tag != f"v{version}":
                errs.append(f"release tag is {tag}")
        except subprocess.CalledProcessError:
            errs.append(f"no v{version} release")
    return errs

# The MCP server serves checkers, not searches: no lean-elpi in its dependency tree.
# @tg: verifies:: [[openspec:mcp-server#MCP server package#The package has no Elpi]] {level: integration}
def check_mcp_package():
    errs = []
    if "lean-elpi" in read("mcp/lake-manifest.json"):
        errs.append("mcp/lake-manifest.json names lean-elpi")
    lf = read("mcp/lakefile.lean")
    for needle in ("lean_exe «leanrdf-mcp»", f'license := "{LICENCE}"', 'require «leanrdf-check» from "../check"',
                   'require «leanrdf-policy» from "../policy"'):
        if needle not in lf:
            errs.append(f"mcp/lakefile.lean lacks `{needle}`")
    if read("mcp/lean-toolchain") != read("lean-toolchain"):
        errs.append("mcp/lean-toolchain differs from the root's")
    return errs

def main():
    checks = [check_licence, check_metadata, check_ci_workflow, check_trusted_base_jobs, check_trust_job,
              check_toolchain_job, check_pages_actions, check_fuzz_workflow, check_mcp_package]
    if "--online" in sys.argv:
        checks.append(check_online)
    errs = [e for c in checks for e in c()]
    for e in errs:
        print("FAIL", e)
    print("release contract:", "ok" if not errs else f"{len(errs)} problem(s)")
    return 1 if errs else 0

if __name__ == "__main__":
    sys.exit(main())
