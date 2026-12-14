## Context

- [[decisions#Axiom-clean library]] requires library theorems to use only `propext`, `Quot.sound` and `Classical.choice`. The rule is enforced by 61 `#print axioms` pins under `#guard_msgs`, in 16 test files: `Tests/Core/Axioms.lean`, `Tests/Cert/Axioms.lean`, `Tests/Entailment/Axioms.lean`, `Tests/Model/Countermodels.lean`, `owl/OwlTests/Axioms.lean`, `gate/GateTests/Axioms.lean`, `shacl/ShaclTests/Axioms.lean` and others. Each pin fails its package's build when the axioms change. Nothing fails when a new main theorem is added without a pin.
- On Lean 4.37.0-rc1, `native_decide` adds an auxiliary axiom per use, named `<decl>._native.native_decide.ax_<i>_<j>`. So a declaration depends on `native_decide` exactly when its axioms include such a name. There are 35 uses today, all in test files.
- `Lean.collectAxioms` (in `Lean.Util.CollectAxioms`) is what `#print axioms` runs. For imported declarations it reads a precomputed per-module table (`exportedAxiomsExt`), so it works on imported modules whose proof bodies are not exposed by the module system.
- The `perf/10x` audit wrote `docs/perf-10x/paranoid/comparator/<commit>/<pkg>/comparator.json` by hand, with 17 theorem names and the permitted axioms, and ran `lake comparator --paranoid` under six kernels in a container. That setup is in `docs/perf-10x/paranoid/setup/`.
- Executables: `leanrdf-check` (check), `leanrdf-sparql` (sparql), `leanrdf-shacl` (shacl), `leanrdf-sg` (statements) and `leanrdf-gate` (gate) report verdicts that stand for theorems. `leanrdf-demo`, `leanrdf-oxilite`, `leanrdf-classify` (elpi) and the benchmark helpers are untrusted finders ([[decisions#Elpi finds, Lean checks]]).
- `LeanRDF.Canon.sha256` (`LeanRDF/Canon/Sha256.lean`) computes SHA-256 of a string.

## Goals / Non-Goals

**Goals:**
- One JSON file that says, for one commit, which theorems are claimed, what each depends on, what depends on the compiler, and which sources the trusted tools were built from.
- Generated in CI, from the Lean environment, not written by hand.
- CI fails when a main theorem's axioms change, or when library code depends on an axiom outside the three.

**Non-Goals:**
- Signing, reproducible builds and SLSA provenance (the rest of F12).
- The EU AI Act and ISO/IEC 42001 mapping (the rest of F12).
- Running the paranoid comparator in CI. It needs a container with six kernels and takes long; this change only generates its configuration.
- Reducing the `native_decide` uses. That is `shrink-trusted-base` (V2).
- Proving that the executables' `main` reports what the theorems say. The manifest names the theorem each verdict stands for; the code that prints it stays tested, not proven.

## Decisions

### The manifest is generated from the environment

`leanrdf-trust manifest` imports the project's libraries and test libraries with `Lean.importModules`, and calls `Lean.collectAxioms` on each declaration it reports.

- **Alternative rejected:** run `lean` on a file of `#print axioms` commands and parse the messages. The message format is not an interface, and it changed in the past (it now names auxiliary `native_decide` axioms).
- **Alternative rejected:** a Python script over the pin files. It would only see what was pinned by hand.
- **Reason:** the manifest then says exactly what `#print axioms` says, from the same function. Motivated by [[decisions#Axiom-clean library]] and the new constraint *native_decide adds an axiom per use*.

### A declared list of main theorems

`trust/theorems.json` lists the main theorems: fully qualified name, package, a one-line claim, and the requirement they implement as `openspec:<capability>#<Requirement>`. It starts with:
- core: `LeanRDF.Cert.check_sound`, `checkQuery_sound`, `checkQuery_sound_rdf`, `checkQuery_sound_simple`, `checkClash_sound`, `checkClash_sound_rdfs`, `LeanRDF.Canon.canonical_iso`, `checkCountermodel_sound_simple`, `_rdf`, `_rdfs`, `checkCountermodel_consistent`;
- owl: `Derives.owl_sound`, `Derives.el_sound`, `checkClash_sound_owl`, `checkClash_explodes_owl`;
- sparql: `evalN_perm`, `runQuery_answer`;
- shacl: `validate_conforms`, `validate_sound`;
- statements: `decode_toRDF`, `toRDF_decode`, `criterion`, `kernel_greatest`;
- check: `checkRegime_sound`;
- gate: `admit_conforms`, `admit_derived`, `admit_consistent`, `reject_sound`, `checkModel_sound`.

The exact namespaces are taken from the existing pins when the file is written. As written, the list has 78 theorems: the 17 of the comparator run, every theorem pinned in a file named `Axioms.lean` (the requirement asks for them; this brings in the graph membership lemmas of `Tests/Core/Axioms.lean`, the rule-set lemmas, the two OWL non-vacuity countermodels of `OwlTests/Axioms.lean` and the 17 theorems of `DecideTests/Axioms.lean`), and the clash, countermodel, kernel and gate theorems above. Theorems of changes that are not on this branch (O1, O3, V3, O4) are not listed yet; each is one more entry in `theorems.json`, and the pin check asks for it once its `Axioms.lean` pin lands.

- **Alternative rejected:** every theorem of the library. Thousands of lemmas would bury the claims an auditor cares about.
- **Alternative rejected:** every theorem with an `implements` edge. Helper lemmas carry such edges too.
- **Reason:** the list is the project's claim, so it is written on purpose and reviewed. The `trust` job checks that every name resolves, so the list cannot go stale.

### native_decide found by its axioms

A declaration depends on `native_decide` when one of its axioms has the name component `_native` followed by `native_decide`. The generator scans every declaration of every project module, library and test, and lists those that do, with the module and the source position from the declaration ranges. When the line above the use has a `-- native: <reason>` comment (added by `shrink-trusted-base`), the reason is copied.

- **Alternative rejected:** `grep native_decide`. It counts comments and docstrings (five library docstrings mention it), and misses declarations that depend on a `native_decide` theorem indirectly.
- **Reason:** dependency through the axiom is the property that matters for trust. Motivated by the new constraint *native_decide adds an axiom per use*.

### Library code uses the three axioms only

For every declaration in a library module (not a test module) of the proven packages, the generator checks that its axioms are a subset of `propext`, `Classical.choice` and `Quot.sound`. Any other axiom fails the run: `sorryAx`, a `native_decide` axiom, or a user `axiom`.

- **Alternative rejected:** check only the main theorems. A helper lemma with `sorry` would be found only if a main theorem used it.
- **Reason:** this turns the rule of [[decisions#Axiom-clean library]] into a check of the whole library, not of 61 samples.

### A lock for the axiom part only

`trust/manifest.lock.json` holds the `theorems` and `nativeDecide` sections, sorted, with only the fields that change with trust: name, package, axioms and `clean` for a theorem; name, module, `native_decide` axioms and reasons for a `native_decide` entry. Claims, files and line numbers stay out, or every edit above a theorem would need a lock update. The lock is written with sorted keys and two-space indentation by the generator itself, so its text is the same on every toolchain; the comparison is by entries, not text. The `trust` job regenerates them and fails on any difference, printing it. `leanrdf-trust manifest --update-lock` rewrites the lock. Digests, the commit and versions are not locked: they change with every commit.

- **Alternative rejected:** lock the whole manifest. Every commit would need a lock update.
- **Reason:** the lock makes a change of trust visible in review, as a diff of a small JSON file.

### Hand pins stay

The `#print axioms` pins in the test files are kept. The `trust` job reads every pin of the test libraries of the proven packages (an `info:` docstring of `#guard_msgs` naming `'X' depends on axioms: [..]`) and checks that `collectAxioms` reports the same axioms for `X`. Pins of test theorems (kernel replays, countermodel tests) are compared too, though they are not main theorems; a pin in a file named `Axioms.lean` must also name a listed theorem, which is how the list follows the pins.

- **Alternative rejected:** delete the pins and rely on the manifest. A package's own `lake test` would no longer catch an axiom change; only the `trust` job, which builds every package, would.
- **Reason:** the pins fail fast in the package that changed; the manifest gives the overview and catches what nobody pinned.

### Source digests per executable

For each trusted executable, the generator follows the imports of its root module (`CheckMain`, `SparqlMain`, the SHACL, statements and gate mains) within the project, and records each source file's path and `LeanRDF.Canon.sha256` of its contents, sorted by path. The executable's digest is the SHA-256 of the lines `<sha256>  <path>`, like `sha256sum` output. The manifest also records `lean-toolchain`, the SHA-256 of each `lake-manifest.json`, the git commit (from `GITHUB_SHA` or `git rev-parse HEAD`) and each package version.

- **Alternative rejected:** digests of the built binaries. They depend on the machine and the C compiler; reproducible builds are a separate F12 item.
- **Alternative rejected:** a digest of the whole repository. It would not say what a given executable contains.
- **Reason:** an auditor can rebuild from the listed sources and compare. The `trust` job cross-checks a sample of the file digests with `sha256sum`, so the unproven SHA-256 code is tested against coreutils. Constrained by [[constraints#SHA-256 (FIPS 180-4)]].

### A trust package above the proven packages

The generator is a new Lake package, `trust/` (`leanrdf-trust`), requiring the eight proven packages by path (`leanrdf-decide` of V1 included, since it landed first). It does not require `leanrdf-elpi`.

- **Alternative rejected:** put the generator in `check/`. `leanrdf-check` is the small trusted tool, and it would then require SPARQL, SHACL, statements and gate.
- **Reason:** follows [[decisions#Layers as packages in one repository]]. Motivated by [[constraints#Lake requires per package]]: only users of `leanrdf-trust` build all packages.

### Comparator configuration from the list

`leanrdf-trust comparator --out DIR` writes, per package, a `comparator.json` whose `theorem_names` are the `Challenge` copies (`<namespace>.Challenge.<name>`) of the theorems of `theorems.json` and `permitted_axioms` `propext`, `Quot.sound`, `Classical.choice`, in the format of `docs/perf-10x/paranoid/comparator/`. The challenge modules are still written by hand, since they copy a base statement.

- **Reason:** the comparator run and the manifest use one list of main theorems, so they cannot disagree on what is claimed.

## Constraints

- New: *native_decide adds an axiom per use*. On Lean 4.37.0-rc1 each `native_decide` adds `<decl>._native.native_decide.ax_<i>_<j>`. It constrains [[openspec:trust-manifest#native_decide dependencies]].
- [[constraints#Lean toolchain 4.37]] binds the format of those names and the `Lean.collectAxioms` API. A toolchain update must rerun the generator tests.
- [[constraints#Lake requires per package]] constrains *A trust package above the proven packages*.
- [[constraints#SHA-256 (FIPS 180-4)]] constrains [[openspec:trust-manifest#Trusted executables and source digests]].

## Risks / Trade-offs

- **Test libraries in another package.** The generator must import `Tests`, `OwlTests`, `SparqlTests`, `ShaclTests`, `StatementsTests`, `CheckTests` and `GateTests`, which Lake builds only on request. → The `trust` job builds them explicitly before running; module names are already distinct ([[decisions#Dependency-free core package]]).
- **Build time.** The job builds every package. → It reuses the caches of the package jobs and runs in parallel with them.
- **Auxiliary axiom names may change.** A new Lean version may name `native_decide` axioms differently, or go back to `Lean.ofReduceBool`. → The detector accepts both forms, and a generator test pins one known `native_decide` test theorem.
- **The list can be incomplete.** A new main theorem that nobody adds is not reported. → The library axiom check still covers it, and the review of a change that adds a soundness requirement asks for the list entry.

## Open Questions

- Should the manifest go into the release assets now? This change leaves `release` unchanged; the next release that bundles it can add the asset.

## Implementation notes

Recorded while implementing (2026-12-13, Lean 4.37.0-rc1 and 4.36.0).

- **Spike (task 1.2).** `Lean.collectAxioms` on an environment from `Lean.importModules` gives what the pins say for `checkQuery_sound` (`propext`, `Classical.choice`, `Quot.sound`), for `LeanRDF.Derives.owl_sound`, whose module uses the module system and does not expose its proof, and for `pets_not_tom_dog` (`…pets_not_tom_dog._native.native_decide.ax_1_1` besides the three). The per-module axiom table (`exportedAxiomsExt`) is filled only when the import runs with `loadExts := true`, which needs `enableInitializersExecution` first, so `main` is `unsafe`. Without it the table is empty and `collectAxioms` walks the private bodies that a `.private` import loads: the same answers, slower. So the manifest is built from the environment, as designed; no `#print axioms` run per package is needed. The auxiliary axiom is named the same on 4.36.0 and 4.37.0-rc1. A theorem elaborated with `Lean.Elab.process` (the library fixture) gets `…._native.native_decide.ax_1`, without the second index, so the detector matches the components `_native` and `native_decide`, not the suffix. Over the whole project: 13 673 declarations, 19 public ones depend on `native_decide`, none on any other axiom.
- **`TrustAll`.** One module, `trust/TrustAll.lean`, imports every module of the libraries and test libraries of the eight packages; the generator loads it with one `importModules` call. The generator fails when a source file of those libraries is not imported there, so the list cannot fall behind.
- **Test libraries are built in their own packages.** Test modules read their data relative to their package directory at build time (`ShaclTests/data/…`), so `lake build` from `trust/` cannot build them. `scripts/trust-prebuild.sh` builds each package and its test library in its own directory first; the `trust` job and `scripts/toolchain.sh` run it.
- **The schema is checked in Lean.** `LeanRDFTrust/Schema.lean` implements the subset of JSON Schema the schema uses (`type`, `properties`, `required`, `additionalProperties`, `items`, `enum`, `const`, `minItems`, `minLength`, local `$ref`) and fails on any other keyword, so the generator has no Python or other dependency.
- **The lock check is part of `manifest`.** `leanrdf-trust manifest` compares with the lock and exits 1 on a difference, printing each line (`~ theorems X: axioms [old] -> [new]`, `+ nativeDecide Y: …`); the `trust` job is that command.
- **Executables name their theorems.** Each executable entry lists the main theorems its verdicts stand for (`theorems`), and the run fails if one of them is not in `theorems.json`.
- **The library fixture is not a `.lean` file.** `TrustTests/data/FixtureLibrary.lean.in` holds the `sorry` and `native_decide` theorems of the library check scenarios; the extension keeps them out of every build and of `scripts/native_decide.py`. The test elaborates it on a fresh import of `Init`: elaborating it on the test file's own environment deadlocks, since `collectAxioms` waits for the kernel environment of the command that is running.
- **More modules than the proposal listed.** `Project.lean` (packages, environment loading), `Pins.lean` (the pin check), `Schema.lean` and `Cli.lean` were split out of the listed modules; the content is the one the tasks describe.
- **tg.md edges to this change's requirements.** `tg check` resolves `[[openspec:…]]` links from `tg.md/` only to requirements of archived specs, and `trust-manifest` exists only in this change. So the new constraint's `constrains::` edges, which task 5.2 points at `[[openspec:trust-manifest#…]]`, point instead at the decisions that realize those requirements, with a `note` naming the requirement. Code annotations (`@tg: implements::` and `verifies::`) do resolve, and `tg trace trust-manifest --gaps` reads them.

