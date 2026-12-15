#!/usr/bin/env python3
"""Checks the release contract of LeanRDF (OpenSpec capability `release`).

Offline checks (run in CI): licence files and README, package metadata in both lakefiles, the
CI workflow's jobs, the Pages workflow's action versions, the release workflow and the files of
the distribution (capability `distribution`). With `--online` it also asks GitHub,
through `gh`, that the repository is public, that the latest CI run on `main` succeeded and that
the `v0.1.0`, `v0.2.0`, `v0.3.0`, `v0.3.1`, `v0.4.0`, `v0.5.0`, `v0.6.0`, `v0.6.1`, `v0.7.0`, `v0.8.0`,
`v0.9.0` to `v0.14.0` releases exist.
Usage: python3 scripts/check_release.py [--online]
"""
import json, re, subprocess, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
REPO = "Volland/rdf-lean"
VERSION = "0.14.0"
RELEASES = ("0.1.0", "0.2.0", "0.3.0", "0.3.1", "0.4.0", "0.5.0", "0.6.0", "0.6.1", "0.7.0", "0.8.0", "0.9.0", "0.10.0", "0.11.0", "0.12.0", "0.13.0", "0.13.1", "0.14.0")
PACKAGES = ("lakefile.lean", "elpi/lakefile.lean", "sparql/lakefile.lean", "owl/lakefile.lean",
            "shacl/lakefile.lean", "statements/lakefile.lean", "check/lakefile.lean",
            "gate/lakefile.lean", "decide/lakefile.lean", "fuzz/lakefile.lean", "trust/lakefile.lean", "policy/lakefile.lean",
            "mcp/lakefile.lean")
LICENCE = "MIT OR Apache-2.0"
# The first major version of each action that runs on Node 24, not Node 20.
NODE24 = {"actions/checkout": 5, "actions/setup-python": 6, "actions/upload-pages-artifact": 4,
          "actions/deploy-pages": 5, "actions/upload-artifact": 5, "actions/cache": 5,
          "actions/download-artifact": 6, "actions/attest-build-provenance": 3}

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
                   "lake-package-directory: fuzz", "timeout-minutes: 15",
                   "run: scripts/dist.sh", "scripts/dist-smoke.sh dist/leanrdf-*.tar.gz",
                   "-s wrappers/python/tests", "working-directory: wrappers/typescript", "npm test"):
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
# @tg: verifies:: [[openspec:release#Agent surface and distribution release#Release v0.10.0 exists]] {level: e2e}
# @tg: verifies:: [[openspec:release#Domain rules release#Release v0.11.0 exists]] {level: e2e}
# @tg: verifies:: [[openspec:release#Entailment regimes release#Release v0.12.0 exists]] {level: e2e}
# @tg: verifies:: [[openspec:release#Assurance pack release#Release v0.13.0 exists]] {level: e2e}
# @tg: verifies:: [[openspec:release#Assurance pack fix release#Release v0.13.1 exists]] {level: e2e}
# @tg: verifies:: [[openspec:release#Explanations release#Release v0.14.0 exists]] {level: e2e}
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

# The release workflow: tarballs on Linux and macOS, the image, and publishing on a tag push only.
# @tg: implements:: [[openspec:distribution#Release workflow]] {note: "enforces .github/workflows/release.yaml"}
# @tg: verifies:: [[openspec:distribution#Release workflow#Only a tag push publishes]] {level: integration}
# @tg: implements:: [[openspec:distribution#Tag publishing]] {note: "enforces the publish job of .github/workflows/release.yaml"}
# @tg: verifies:: [[openspec:distribution#Tag publishing#A tag push attaches the tarballs]] {level: integration}
# @tg: verifies:: [[openspec:distribution#Container image#The image runs a checker without Lean]] {level: integration}
def check_release_workflow():
    s, errs = read(".github/workflows/release.yaml"), []
    for needle in ('tags: ["v*"]', "workflow_dispatch:", "dry_run:", "default: true",
                   "ubuntu-latest", "macos-latest", "leanprover/lean-action@v1", "run: scripts/dist.sh",
                   "scripts/dist-smoke.sh dist/leanrdf-*.tar.gz", "actions/upload-artifact@",
                   "contents: write", "id-token: write", "attestations: write", "packages: write",
                   "actions/attest-build-provenance@", "gh release upload", "out/SHA256SUMS",
                   "ghcr.io/volland/rdf-lean:$t", "docker build", "for attempt in 1 2 3 4 5",
                   "needs: [binaries]\n", "tag:", "ref: ${{ inputs.tag || github.ref }}",
                   "if: (github.event_name == 'push' && startsWith(github.ref, 'refs/tags/v')) || (github.event_name == 'workflow_dispatch' && inputs.dry_run == false && (startsWith(github.ref, 'refs/tags/v') || startsWith(inputs.tag, 'v')))",
                   "if: env.PUBLISH == 'true'", "test \"$TAG\" = \"v$v\"",
                   "leanrdf-check --data university.nt --query query-kurt-person.nt --cert kurt-person.json --json"):
        if needle not in s:
            errs.append(f"release.yaml lacks `{needle}`")
    # publishing permissions are granted to the publishing jobs, never to the whole workflow
    top = s.split("\njobs:", 1)[0]
    if "write" in top.split("permissions:", 1)[-1].split("\n\n", 1)[0]:
        errs.append("release.yaml grants write permissions to every job")
    for action, major in re.findall(r"uses: ([\w/-]+)@v(\d+)", s):
        if action in NODE24 and int(major) < NODE24[action]:
            errs.append(f"release.yaml: {action}@v{major} runs on Node 20; use v{NODE24[action]} or later")
    return errs

# The files of the distribution: the scripts, the image and both wrappers, at the release version.
# @tg: verifies:: [[openspec:distribution#Release tarball#The tarball names its version and platform]] {level: integration}
# @tg: verifies:: [[openspec:distribution#Language wrappers#The wrappers carry the release version]] {level: integration}
# @tg: verifies:: [[openspec:distribution#Release executables#The Elpi tools are not shipped]] {level: integration}
# @tg: implements:: [[openspec:distribution#Container image]] {note: "enforces Dockerfile"}
# @tg: implements:: [[openspec:distribution#Manual publishing]]
# @tg: verifies:: [[openspec:distribution#Manual publishing#No workflow publishes the wrappers]] {level: integration}
def check_distribution():
    errs = [f"missing {f}" for f in ("scripts/dist.sh", "scripts/dist-smoke.sh", "Dockerfile", ".dockerignore",
                                       "wrappers/python/pyproject.toml", "wrappers/python/src/leanrdf/__init__.py",
                                       "wrappers/python/tests/test_leanrdf.py", "wrappers/python/README.md",
                                       "wrappers/typescript/package.json", "wrappers/typescript/package-lock.json",
                                       "wrappers/typescript/src/index.ts", "wrappers/typescript/test/client.test.mjs",
                                       "wrappers/typescript/README.md", "site/content/docs/install.md")
            if not (ROOT / f).exists()]
    if errs:
        return errs
    dist = read("scripts/dist.sh")
    for exe in ("check:leanrdf-check", "decide:leanrdf-decide", "shacl:leanrdf-shacl", "sparql:leanrdf-sparql",
                "gate:leanrdf-gate", "policy:leanrdf-policy", "statements:leanrdf-sg", "mcp:leanrdf-mcp"):
        if exe not in dist:
            errs.append(f"scripts/dist.sh does not ship `{exe}`")
    for pkg in ("elpi:", "fuzz:", "trust:"):
        if pkg in dist:
            errs.append(f"scripts/dist.sh ships an executable of {pkg[:-1]}/")
    for wf in sorted((ROOT / ".github/workflows").glob("*.y*ml")):
        text = wf.read_text(encoding="utf-8")
        if "twine" in text or "npm publish" in text:
            errs.append(f"{wf.name} publishes a wrapper")
    if f'version = "{VERSION}"' not in read("wrappers/python/pyproject.toml"):
        errs.append(f"wrappers/python/pyproject.toml is not at version {VERSION}")
    if f'__version__ = "{VERSION}"' not in read("wrappers/python/src/leanrdf/__init__.py"):
        errs.append(f"the leanrdf module is not at version {VERSION}")
    pkg = json.loads(read("wrappers/typescript/package.json"))
    if pkg.get("version") != VERSION or pkg.get("name") != "@leanrdf/client":
        errs.append(f"wrappers/typescript/package.json is not @leanrdf/client {VERSION}")
    if pkg.get("dependencies"):
        errs.append("wrappers/typescript has runtime dependencies")
    if "prepublishOnly" in pkg.get("scripts", {}) or "publish" in pkg.get("scripts", {}):
        errs.append("wrappers/typescript has a publish script")
    docker = read("Dockerfile")
    for needle in ("AS build", "scripts/dist.sh", "USER leanrdf", "FROM debian:bookworm-slim"):
        if needle not in docker:
            errs.append(f"Dockerfile lacks `{needle}`")
    return errs

# The assurance pack: built in the Linux leg of the release workflow after the smoke test, so it
# reaches the publish job with the tarballs (SHA256SUMS, provenance, upload), and dry-run in CI.
# @tg: implements:: [[openspec:assurance-pack#Release attaches the pack]] {note: "enforces .github/workflows/release.yaml"}
# @tg: verifies:: [[openspec:assurance-pack#Release attaches the pack#The pack is attached and attested with the tarballs]] {level: integration}
# @tg: implements:: [[openspec:assurance-pack#Pack on pull requests]] {note: "enforces .github/workflows/ci.yaml"}
# @tg: verifies:: [[openspec:assurance-pack#Pack on pull requests#CI builds a dry-run pack]] {level: integration}
def check_assurance_pack():
    errs = [f"missing {f}" for f in ("scripts/assurance.py", "scripts/test_assurance.py",
                                       "scripts/assurance/README.md", "scripts/assurance/provenance.md",
                                       "scripts/assurance/reproducibility.md",
                                       "scripts/assurance/compliance-mapping.md", "site/content/docs/assurance.md")
            if not (ROOT / f).exists()]
    rel = read(".github/workflows/release.yaml")
    step = "python3 scripts/assurance.py --dist dist --tarball dist"
    for needle in (step, "if: matrix.name == 'linux-x86_64'", "--version \"$TAG\"", "dist/*.tar.gz.sha256",
                   "cat ./*.tar.gz.sha256 > SHA256SUMS", "subject-path: out/*.tar.gz", "out/*.tar.gz out/SHA256SUMS"):
        if needle not in rel:
            errs.append(f"release.yaml lacks `{needle}`")
    smoke = rel.find("scripts/dist-smoke.sh dist/leanrdf-*.tar.gz")
    if step in rel and not 0 <= smoke < rel.find(step):
        errs.append("release.yaml builds the assurance pack before the smoke test, whose glob would see it")
    ci = read(".github/workflows/ci.yaml")
    for needle in ("python3 scripts/test_assurance.py",
                   "python3 scripts/assurance.py --dry-run --trust-manifest trust/trust-manifest.json",
                   "name: assurance-pack"):
        if needle not in ci:
            errs.append(f"ci.yaml lacks `{needle}`")
    return errs

def main():
    checks = [check_licence, check_metadata, check_ci_workflow, check_trusted_base_jobs, check_trust_job,
              check_toolchain_job, check_pages_actions, check_fuzz_workflow, check_mcp_package,
              check_release_workflow, check_distribution, check_assurance_pack]
    if "--online" in sys.argv:
        checks.append(check_online)
    errs = [e for c in checks for e in c()]
    for e in errs:
        print("FAIL", e)
    print("release contract:", "ok" if not errs else f"{len(errs)} problem(s)")
    return 1 if errs else 0

if __name__ == "__main__":
    sys.exit(main())
