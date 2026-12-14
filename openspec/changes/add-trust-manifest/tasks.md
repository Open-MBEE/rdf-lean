## 1. Package and theorem list

- [x] 1.1 `trust/lakefile.lean` (`leanrdf-trust`, the current version; requires `leanrdf` from `..`, `leanrdf-owl`, `leanrdf-sparql`, `leanrdf-shacl`, `leanrdf-statements`, `leanrdf-check` and `leanrdf-gate` by path, and `leanrdf-decide`, which landed first; lib `LeanRDFTrust`, tests `TrustTests`, `lean_exe leanrdf-trust`), `lean-toolchain`, `lake-manifest.json`; add `trust/` to `scripts/toolchain.sh`
- [x] 1.2 A spike: import `LeanRDF` and `Tests` with `Lean.importModules`, run `Lean.collectAxioms` on `LeanRDF.Cert.checkQuery_sound` and on one `native_decide` test theorem, and compare with their pins; include a theorem of a Lean module whose proof is not exposed (for example in `LeanRDFOwl`), to confirm that `collectAxioms` sees the axioms of imported non-exposed proofs on 4.37 (if not, the manifest builds from a `#print axioms` run inside each package instead); record the auxiliary axiom name in the constraint *native_decide adds an axiom per use* (done: `collectAxioms` sees them once the import loads its extensions; see the implementation notes of `design.md`)
- [x] 1.3 `trust/theorems.json` with the theorems of the design, their claims and requirements; `LeanRDFTrust/Theorems.lean` reads it and checks that every name resolves; annotate with `@tg: implements:: [[openspec:trust-manifest#Main theorem list]]`

## 2. Generator

- [x] 2.1 `LeanRDFTrust/Axioms.lean`: axioms per listed theorem and the `clean` mark; annotate `[[openspec:trust-manifest#Theorem axioms]]`
- [x] 2.2 `LeanRDFTrust/Native.lean`: scan every declaration of the project's modules for `native_decide` axioms (both name forms), with module, position and `-- native:` reason; annotate `[[openspec:trust-manifest#native_decide dependencies]]`
- [x] 2.3 The library axiom check over every declaration of the library modules; annotate `[[openspec:trust-manifest#Library axiom check]]`
- [x] 2.4 `LeanRDFTrust/Digest.lean` and `Executables.lean`: import closure of `CheckMain`, `SparqlMain`, `ShaclMain`, `SgMain` and `GateMain` within the project, file digests with `LeanRDF.Canon.sha256`, the executable digest, `lake-manifest.json` digests, toolchain, versions and commit; annotate `[[openspec:trust-manifest#Trusted executables and source digests]]`
- [x] 2.5 `LeanRDFTrust/Simplifications.lean`: read the sections and `impact::` lines of `tg.md/simplifications.md`
- [x] 2.6 `LeanRDFTrust/Manifest.lean`, `TrustMain.lean`: the `manifest` subcommand with `--out` and `--update-lock`, and `trust/manifest.schema.json`; annotate `[[openspec:trust-manifest#Manifest generation]]` and `[[openspec:trust-manifest#Manifest lock]]`
- [x] 2.7 `LeanRDFTrust/Comparator.lean`: the `comparator` subcommand; annotate `[[openspec:trust-manifest#Comparator configuration]]`
- [x] 2.8 The pin check: read the `#print axioms` pins and their `#guard_msgs` messages from the test files of the proven packages, and compare with the manifest; annotate `[[openspec:trust-manifest#Pins agree with the manifest]]`

## 3. Tests

- [x] 3.1 `TrustTests/`: one test per scenario of `Main theorem list`, `Manifest generation`, `Theorem axioms`, `native_decide dependencies`, `Trusted executables and source digests`, `Pins agree with the manifest` and `Comparator configuration`, each with `@tg: verifies:: [[openspec:trust-manifest#<Requirement>#<Scenario>]]` directly above it
- [x] 3.2 The two scenarios of `Library axiom check` on a fixture library in `TrustTests/data/` (one lemma with `sorry`, one theorem with `native_decide`), checked through the library axiom check function, not by breaking the real library; annotate both scenarios
- [x] 3.3 The two scenarios of `Manifest lock` on fixture locks in `TrustTests/data/`; annotate both scenarios
- [x] 3.4 This change promises no new theorem. Pin, with `#print axioms` under `#guard_msgs` in `TrustTests/`, the axioms of one `native_decide` test theorem (`pets_not_tom_dog`), so a toolchain that renames the auxiliary axiom fails here first

## 4. CI and docs

- [x] 4.1 The `trust` CI job: build every package and its test library, run `leanrdf-trust manifest`, compare with the lock, compare five digests with `sha256sum`, upload `trust-manifest.json` as an artifact; annotate the step's script with `# @tg: verifies:: [[openspec:trust-manifest#Trusted executables and source digests#Digests agree with coreutils]]`
- [x] 4.2 Commit the first `trust/manifest.lock.json`
- [x] 4.3 `site/content/docs/testing.md`: how to read the manifest and what each field means

## 5. tg.md

- [x] 5.1 Record the decisions *The manifest is generated from the environment*, *A declared list of main theorems*, *native_decide found by its axioms*, *Library code uses the three axioms only*, *A lock for the axiom part only*, *Hand pins stay*, *Source digests per executable*, *A trust package above the proven packages* and *Comparator configuration from the list* in `tg.md/decisions.md`, with `- motivated_by::` edges to [[decisions#Axiom-clean library]], [[decisions#Layers as packages in one repository]], [[constraints#Lake requires per package]] and the new constraint, and `- introduced_by::` the change
- [x] 5.2 Add the constraint *native_decide adds an axiom per use* to `tg.md/constraints.md` (`source:` Lean 4.37.0-rc1, observed with `#print axioms`), with `- constrains:: [[openspec:trust-manifest#native_decide dependencies]] {strength: must}`; add `- constrains:: [[openspec:trust-manifest#Trusted executables and source digests]] {strength: must}` to [[constraints#SHA-256 (FIPS 180-4)]] (written as edges to the decisions *native_decide found by its axioms* and *Source digests per executable* with a `note` naming the requirement, since `tg check` does not resolve requirements of an unarchived change; see `design.md`)
- [x] 5.3 Update [[decisions#Axiom-clean library]]: the rule is now checked over the whole library by the `trust` job
- [x] 5.4 No simplification is closed or added; check that `tg.md/simplifications.md` needs no change
- [x] 5.5 Add `trust-manifest` to the `openspec:` frontmatter of `tg.md/decisions.md`; add `add-trust-manifest` to `tg.md/changes.md`
- [x] 5.6 Run `tg check`, `tg ontology check` and `tg trace trust-manifest --gaps`, and close every gap
