## Why

An auditor who wants to know what LeanRDF's guarantees rest on has to read 16 test files. The axioms of the main theorems are pinned by hand: 61 `#print axioms` checks under `#guard_msgs`, spread over the packages. Nothing lists which theorems are the main ones, which test theorems depend on `native_decide`, which executables are trusted, or which sources they were built from. The paranoid comparator run of `perf/10x` (`docs/perf-10x/paranoid/`) listed 17 main theorems once, by hand, for one commit.

Roadmap item F12 asks for a machine-readable trust-base manifest per release. This change builds the part that can be generated: a JSON manifest written in CI from the same axiom collection `#print axioms` uses. It lists each main theorem with its axioms, every declaration that depends on `native_decide`, the trusted executables and the digests of their sources. CI fails when the axioms of a main theorem change, or when library code comes to depend on `native_decide` or `sorryAx`.

## What Changes

- `trust/theorems.json` (new): the list of main theorems, each with its package, the claim it makes in one line, and the requirement it implements. It starts with the 17 theorems of the paranoid comparator run, plus the clash, countermodel and gate theorems that are pinned in tests today.
- A new Lake package `trust/` (`leanrdf-trust`), requiring every proven package: `leanrdf`, `leanrdf-owl`, `leanrdf-sparql`, `leanrdf-shacl`, `leanrdf-statements`, `leanrdf-check`, `leanrdf-gate` and `leanrdf-decide` (V1, which landed first). It does not require `leanrdf-elpi`, which is untrusted.
- `lake exe leanrdf-trust manifest [--out FILE]` imports the libraries and test libraries of those packages and writes `trust-manifest.json`:
  - per main theorem, its axioms, collected with `Lean.CollectAxioms`, which is what `#print axioms` runs;
  - every declaration of the project that depends on a `native_decide` axiom, with its module and the `-- native:` reason when `shrink-trusted-base` has added one;
  - the trusted executables (`leanrdf-check`, `leanrdf-sparql`, `leanrdf-shacl`, `leanrdf-sg`, `leanrdf-gate`), each with its root module, the project modules it imports, the SHA-256 of each source file and one digest over all of them;
  - the Lean toolchain, the digest of each `lake-manifest.json`, the git commit and the package versions;
  - the simplifications of `tg.md/simplifications.md`, with their `impact`.
- `trust/manifest.lock.json` (new, committed): the theorem, axiom and `native_decide` part of the manifest. A new CI job, `trust`, generates the manifest, compares that part with the lock and fails on any difference. It uploads the full manifest as a build artifact.
- Library declarations may depend only on `propext`, `Classical.choice` and `Quot.sound`. The job fails on any other axiom in a library module, including `sorryAx` and `native_decide` axioms.
- `lake exe leanrdf-trust comparator` writes the `comparator.json` of each package from `theorems.json`, for an on-demand `lake comparator --paranoid` run with the setup of `docs/perf-10x/paranoid/setup/`. It is not run in CI.
- The hand-written pins stay. A check in the `trust` job requires that every pinned theorem is in the manifest with the same axioms.

## Capabilities

### New Capabilities

- `trust-manifest`: the list of main theorems, the manifest generator and its JSON schema, axioms and `native_decide` dependencies, trusted executables and source digests, the lock and its CI check, the library axiom check, and the comparator configuration.

### Modified Capabilities

None. The `release` capability is not changed: putting the manifest into release assets is left to the release that bundles this change.

## Impact

**Roadmap:** Ontology/verification track, item V4 (part of roadmap F12: the manifest only; signing, reproducible builds, SLSA provenance and the regulatory mapping are not in this change). No dependency on other changes of the track. With `shrink-trusted-base` (V2) the manifest also reports the `-- native:` reasons, and its `nativeDecide` list gets shorter; either can land first. The packages added by the track place differently: `decide/` (V1) is above the checker and its completeness theorems are main theorems, so `trust/` requires it (V1 is on this branch, so `trust/` requires it from the start), while its executable `leanrdf-decide` is not trusted (its evidence is re-checked by `leanrdf-check`); `fuzz/` (V5) is test tooling and is never required.

**Code:**
- new package `trust/` (`lakefile.lean`, `lean-toolchain`, `lake-manifest.json`, `LeanRDFTrust/{Project,Theorems,Axioms,Native,Digest,Executables,Simplifications,Pins,Schema,Manifest,Comparator,Cli}.lean`, `TrustAll.lean`, `TrustMain.lean`, `TrustTests/`);
- `trust/theorems.json`, `trust/manifest.lock.json`, `trust/manifest.schema.json`;
- CI: the `trust` job, `scripts/trust-prebuild.sh` and `scripts/trust-digests.sh`; `scripts/toolchain.sh` and `scripts/check_release.py` cover the new package;
- docs: `site/content/docs/testing.md` (how to read the manifest).

**tg.md sections touched:**
- binding decisions: [[decisions#Axiom-clean library]], [[decisions#Elpi finds, Lean checks]], [[decisions#Layers as packages in one repository]], [[decisions#Dependency-free core package]], [[decisions#Fast trusted code proven equal to its specification]], [[decisions#Dual licence, CI and a tagged release]];
- binding constraints: [[constraints#Lean toolchain 4.37]], [[constraints#Lake requires per package]], [[constraints#SHA-256 (FIPS 180-4)]];
- new decisions: *The manifest is generated from the environment*, *A declared list of main theorems*, *A lock for the axiom part only*, *Hand pins stay*, *native_decide found by its axioms*, *Library code uses the three axioms only*, *Source digests per executable*, *A trust package above the proven packages*, *Comparator configuration from the list*;
- new constraint: *native_decide adds an axiom per use*;
- `tg.md/changes.md` gains `add-trust-manifest`.

**Requirements:**
- added: [[openspec:trust-manifest#Main theorem list]], [[openspec:trust-manifest#Manifest generation]], [[openspec:trust-manifest#Theorem axioms]], [[openspec:trust-manifest#native_decide dependencies]], [[openspec:trust-manifest#Library axiom check]], [[openspec:trust-manifest#Trusted executables and source digests]], [[openspec:trust-manifest#Manifest lock]], [[openspec:trust-manifest#Pins agree with the manifest]], [[openspec:trust-manifest#Comparator configuration]];
- depends on: [[openspec:certificates#Checker soundness]], [[openspec:certificate-check#Regime checker soundness]] and the other soundness requirements whose theorems the list names.
