## Why

Every theorem about concrete data in LeanRDF is obtained with `native_decide`. There are 35 such uses, all in test files: 21 run a certificate checker (`checkB`, `checkQueryB`, `checkRegimeB`, `checkClashB`) or a well-formedness check, 4 run the countermodel checker, 5 the SHACL validator, 4 statement-graph computations and 1 a fact about `String.toLower`. On Lean 4.37.0-rc1 each use adds an auxiliary axiom (`<decl>._native.native_decide.ax_N_M`), which stands for "the compiler and runtime computed this correctly". So the compiler is in the trusted base of every concrete theorem.

The kernel cannot run the checker today. `Graph` is a `Std.HashSet Triple`, and `String.hash` is an opaque `@[extern]` function ([[constraints#String hash is opaque to the kernel]]). [[decisions#Axiom-clean library]] accepted this for v0.x.

The second checker the project planned, CertifyingDatalog, is not run anywhere. `toDatalog` exists and `leanrdf-demo --datalog` writes its input, but no CI job feeds a certificate to it. The export also drops rule guards and the six Grdfs14 rules ([[simplifications#Proposition rules are not exported to Datalog]]), so even a run would check a weaker program.

This change gives small certificates a kernel path, with `decide +kernel` and no `native_decide`, and runs the CertifyingDatalog cross-check in CI on every recorded certificate. It is item F11 of `docs/ROADMAP.md`, minus the lean-elpi LF backend.

## What Changes

- New module `LeanRDF/Cert/Kernel.lean` (new names throughout): a checker over `List Triple` instead of `Graph`, with `Option` results instead of `Except String`, so the kernel can evaluate it. `checkK`, `checkQueryK`, `checkClashK` (clash certificates) and `Certificate.isSmallK`.
- The kernel checker accepts only rules whose guards are *kernel-safe*: `stringLiteral`, `langLiteral` and `dirLangLiteral`. `containerMembership` and `illTypedString` need `String.drop`, `String.toNat?` and `Xsd.isStringLexical`, which the kernel cannot reduce. A certificate that uses such a rule is rejected by the kernel path and stays on `native_decide`.
- Refinement theorems tie the kernel checker to the existing one: `checkK_ok`, `checkQueryK_ok` and `checkClashK_ok`. Soundness follows from the existing theorems, whose statements do not change: `checkK_sound`, `checkQueryK_sound`, `checkQueryK_sound_rdf`, `checkQueryK_sound_simple`, and in `check/` `checkRegimeK_sound`.
- A certificate is *small* when `Certificate.isSmallK` holds: at most 64 data triples, 8 query triples and 32 nodes, and only kernel-safe guards. The bounds are fixed by a measurement task before the code is written.
- Test theorems over small certificates and literal data move from `native_decide` to `decide +kernel`. Each remaining `native_decide` carries a `-- native: <reason>` comment from a fixed list, checked by a script.
- `leanrdf-check --emit-lean OUT.lean` writes an accepted small certificate, its data and its query as Lean literals, with a `decide +kernel` theorem. Every small certificate of the recorded corpus is replayed this way in `check/CheckTests/Kernel/`.
- `toDatalog` exports guards and triple terms as domain facts, so every rule of every rule list is exported. Graph triples and axiom nodes hang from a single atom `graph()`, because CertifyingDatalog's graph validation accepts any vertex without predecessors. This closes [[simplifications#Proposition rules are not exported to Datalog]].
- A new CI job, `datalog`, builds CertifyingDatalog at a pinned commit on its own toolchain, and checks every recorded certificate exported by a new helper, `leanrdf-datalog`. The expected outcome of each certificate is listed in `check/CheckTests/data/datalog.tsv`.

## Capabilities

### New Capabilities

- `kernel-check`: the kernel-reducible checker, its refinement and soundness theorems, the definition of a small certificate, kernel proofs in tests, the reasons for the remaining `native_decide` uses, and the emitted Lean replay of recorded certificates.

### Modified Capabilities

- `certificates`: `CertifyingDatalog export` now writes guards and triple terms as domain facts and leaves no rule out.
- `certificate-check`: a new requirement, `Datalog cross-check of the corpus`, runs CertifyingDatalog on every recorded certificate in CI.

## Impact

**Roadmap:** Ontology/verification track, item V2 (roadmap F11, without the LF backend). It depends on no other change of the track. `add-trust-manifest` (V4) reports the `native_decide` dependencies this change removes; the two can land in either order.

**Code:**
- core: `LeanRDF/Cert/Kernel.lean` (new), `LeanRDF/Cert/Datalog.lean`, `LeanRDF.lean`;
- tests: `Tests/Cert/Kernel.lean` (new), `Tests/Cert/Check.lean`, `Tests/Entailment/Propositions.lean`, `Tests/Cert/Axioms.lean`, `owl/OwlTests/Rules.lean`, `owl/OwlTests/EL.lean`, `owl/OwlTests/Clash.lean`, the `-- native:` comments in every other test file that keeps `native_decide`;
- `check/`: `LeanRDFCheck/Kernel.lean` (new, `checkRegimeK`), `LeanRDFCheck/Emit.lean` (new, `--emit-lean`), `LeanRDFCheck/Cli.lean`, `DatalogMain.lean` (new, `leanrdf-datalog`), `lakefile.lean`, `CheckTests/Kernel/` (generated), `CheckTests/data/datalog.tsv`;
- `crosscheck/datalog/` (new: the pinned CertifyingDatalog revision and `run.sh`);
- scripts: `scripts/native_decide.py` (new), `scripts/emit-kernel.sh` (new);
- CI: the `datalog` job, and the `native_decide.py` step in the `core` job;
- docs: `site/content/docs/certificates.md`, `site/content/docs/testing.md`.

**tg.md sections touched:**
- binding decisions: [[decisions#Axiom-clean library]] (amended), [[decisions#Own certificate format with a Datalog export]], [[decisions#Fast trusted code proven equal to its specification]], [[decisions#Elpi finds, Lean checks]], [[decisions#Own checker first, LF backend later]], [[decisions#Horn rules matched by the checker]], [[decisions#Layers as packages in one repository]];
- binding constraints: [[constraints#String hash is opaque to the kernel]], [[constraints#String toLower is opaque to decide]], [[constraints#CertifyingDatalog needs Mathlib]], [[constraints#Lean toolchain 4.37]], [[constraints#RDF 1.2 entailment patterns]];
- closed simplification: [[simplifications#Proposition rules are not exported to Datalog]];
- new decisions: *A list checker for the kernel beside the hash-set checker*, *Kernel soundness by refinement*, *Kernel-safe guards only*, *Small certificates by fixed bounds*, *decide +kernel for concrete proofs*, *Kernel replay of recorded certificates*, *Guards and triple terms as Datalog facts*, *CertifyingDatalog on its own toolchain in CI*;
- new constraint: *String slicing is opaque to the kernel*;
- `tg.md/changes.md` gains `shrink-trusted-base`.

**Requirements:**
- added: [[openspec:kernel-check#Kernel checker]], [[openspec:kernel-check#Kernel checker refines the checker]], [[openspec:kernel-check#Kernel checker soundness]], [[openspec:kernel-check#Small certificates]], [[openspec:kernel-check#Kernel proofs in tests]], [[openspec:kernel-check#Reasons for native_decide]], [[openspec:kernel-check#Kernel replay of recorded certificates]], [[openspec:certificate-check#Datalog cross-check of the corpus]];
- modified: [[openspec:certificates#CertifyingDatalog export]];
- depends on: [[openspec:certificates#Checker soundness]], [[openspec:certificate-check#Regime checker soundness]], [[openspec:certificate-check#Certificate corpus]].
