# trust-manifest Specification

## Purpose

A machine-readable trust-base manifest generated in CI: every main theorem with its axioms and pinned requirement, every `native_decide`, and the digests of the trusted executables, compared with a committed lock.

## Requirements

### Requirement: Main theorem list
`trust/theorems.json` SHALL list the main theorems of the proven packages, each with its fully qualified name, its package, a one-line claim and the requirement it implements as `openspec:<capability>#<Requirement>`. It SHALL include every theorem of the `perf/10x` comparator run and every theorem pinned with `#print axioms` in a file named `Axioms.lean`.

#### Scenario: Every listed name resolves
- **WHEN** `leanrdf-trust manifest` runs
- **THEN** every name of `theorems.json` is a theorem of the imported environment, or the run fails and names the missing ones

#### Scenario: The comparator theorems are listed
- **WHEN** `theorems.json` is read
- **THEN** it contains the 17 theorems of `docs/perf-10x/paranoid/comparator/2e68357/`, among them `LeanRDF.Cert.checkQuery_sound` and `LeanRDF.Canon.canonical_iso`

### Requirement: Manifest generation
`lake exe leanrdf-trust manifest [--out FILE]`, in the new package `trust/`, SHALL import the libraries and test libraries of the eight proven packages (`leanrdf-decide` included) and write `trust-manifest.json` with the fields `manifestVersion`, `commit`, `toolchain`, `packages`, `permittedAxioms`, `theorems`, `nativeDecide`, `executables` and `simplifications`. The output SHALL be valid against `trust/manifest.schema.json`.

#### Scenario: A manifest is written
- **WHEN** `lake exe leanrdf-trust manifest --out m.json` runs on a clean build
- **THEN** it exits 0, and `m.json` validates against the schema and has one entry per listed theorem and per trusted executable

#### Scenario: Simplifications are listed with their impact
- **WHEN** the manifest is written
- **THEN** `simplifications` has one entry per section of `tg.md/simplifications.md`, with its title and `impact`

### Requirement: Theorem axioms
For each listed theorem, the manifest SHALL give its axioms as `Lean.collectAxioms` returns them, sorted, and SHALL mark the theorem `clean` exactly when they are among `propext`, `Classical.choice` and `Quot.sound`.

#### Scenario: checkQuery_sound is clean
- **WHEN** the manifest is written
- **THEN** the entry for `LeanRDF.Cert.checkQuery_sound` has the axioms `Classical.choice`, `Quot.sound`, `propext` and is marked `clean`

### Requirement: native_decide dependencies
The manifest SHALL list every declaration of the project's library and test modules whose axioms include a `native_decide` axiom, with its module, source position and the `-- native:` reason on the line above the use when present. A declaration SHALL count as depending on `native_decide` when one of its axioms is named `…._native.native_decide.ax_…` or is `Lean.ofReduceBool`.

#### Scenario: A countermodel test depends on native_decide
- **WHEN** the manifest is written
- **THEN** `nativeDecide` contains `pets_not_tom_dog` of `Tests/Model/Countermodels.lean`

#### Scenario: A docstring mention is not a dependency
- **WHEN** the manifest is written
- **THEN** `LeanRDF.Cert.checkQueryB`, whose docstring mentions `native_decide`, is not in `nativeDecide`

### Requirement: Library axiom check
`leanrdf-trust manifest` SHALL fail when any declaration of a library module of a proven package depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound`, and SHALL name each such declaration and axiom. Test modules SHALL be exempt from this check.

#### Scenario: A sorry in the library fails the run
- **WHEN** a library lemma is proven with `sorry`
- **THEN** the run fails and names the lemma and `sorryAx`

#### Scenario: native_decide in the library fails the run
- **WHEN** a library theorem is proven with `native_decide`
- **THEN** the run fails and names the theorem and its `native_decide` axiom

### Requirement: Trusted executables and source digests
For `leanrdf-check`, `leanrdf-sparql`, `leanrdf-shacl`, `leanrdf-sg` and `leanrdf-gate`, the manifest SHALL give the root module, every project source file it imports with its SHA-256, and one digest over the sorted list. It SHALL give the SHA-256 of each `lake-manifest.json`, the `lean-toolchain` and the package versions.

#### Scenario: The checker's sources are listed
- **WHEN** the manifest is written
- **THEN** the `leanrdf-check` entry lists `check/CheckMain.lean` and `LeanRDF/Cert/Check.lean` with their digests, and no file of `elpi/`

#### Scenario: Digests agree with coreutils
- **WHEN** the `trust` job compares five listed file digests with `sha256sum`
- **THEN** they are equal

### Requirement: Manifest lock
`trust/manifest.lock.json` SHALL hold the `theorems` and `nativeDecide` sections, sorted, without the fields that change with an unrelated edit (claims, files, source positions). A `trust` CI job SHALL regenerate the manifest, fail on any difference from the lock, print the difference, and upload the full manifest as a build artifact. `--update-lock` SHALL rewrite the lock.

#### Scenario: A changed axiom fails CI
- **WHEN** a change makes a listed theorem depend on a new axiom and the lock is not updated
- **THEN** the `trust` job fails and prints the theorem with its old and new axioms

#### Scenario: A new native_decide use shows in the lock
- **WHEN** a test adds a `native_decide` proof and the lock is updated with `--update-lock`
- **THEN** the lock diff shows the new declaration in `nativeDecide`

### Requirement: Pins agree with the manifest
The `trust` job SHALL check that every theorem pinned with `#print axioms` under `#guard_msgs` in a test file of a proven package is reported with the same axioms as its pin.

#### Scenario: A pin and the manifest agree
- **WHEN** the `trust` job reads the pin of `LeanRDF.Triple.mk?_wellFormed` in `Tests/Core/Axioms.lean`
- **THEN** the manifest reports `propext` alone for it, as the pin does

### Requirement: Comparator configuration
`lake exe leanrdf-trust comparator --out DIR` SHALL write, per package, a `comparator.json` whose `theorem_names` are the challenge copies (`<namespace>.Challenge.<name>`) of the listed theorems of that package and whose `permitted_axioms` are `propext`, `Quot.sound` and `Classical.choice`, in the format of `docs/perf-10x/paranoid/comparator/`.

#### Scenario: The core comparator configuration
- **WHEN** `leanrdf-trust comparator --out out` runs
- **THEN** `out/root/comparator.json` lists `LeanRDF.Cert.Challenge.checkQuery_sound`, `LeanRDF.Canon.Challenge.canonical_iso` and `LeanRDF.Model.Challenge.checkCountermodel_sound_rdfs` among its theorem names, as `docs/perf-10x/paranoid/comparator/2e68357/root/comparator.json` does
