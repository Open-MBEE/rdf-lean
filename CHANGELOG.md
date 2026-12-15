# Changelog

Notable changes to LeanRDF, newest first. Each release is tagged `vX.Y.Z`; the milestone behind each entry is in `tg.md/changes.md` and its OpenSpec change under `openspec/changes/archive/`.

## 0.14.0 — 2026-12-15

Minimal certificates and faithful explanations (F16, `add-faithful-explanations`), and the MCP tool `explain` that F3 left out. Every package is at version 0.14.0. Without the new options, every command line prints what it printed before.

### Added

- **Minimal certificates** (`LeanRDF/Cert/Minimize.lean`): `Certificate.minimize q c` keeps the nodes the query's instances and the clash reach through premises, renumbered in order. Theorems: `minimize_accepted` (acceptance by `checkQuery` is kept, for every rule list), `minimize_accepted_clash`, `minimize_length_le`, `minimize_node` and `minimize_used` (reachability-minimal: every node is a goal, a clash premise or a premise of a later node). Not the smallest certificate over all derivations.
- **Faithful explanations** (`LeanRDF/Cert/Explain.lean`): `explanationOf` and `explain_faithful`, `explain_faithful_clash`: the explanation of an accepted certificate, minimized, has only its nodes, each derivable, with a step for every query triple. Axiom-clean and pinned; in `trust/theorems.json` and the lock.
- `leanrdf-check --minimize [--out FILE]` (with `--emit-envelope`, the minimized certificate gets a fresh envelope) and `--explain [--json]`: a tree of steps per goal (facts, rules with premises, domain rules marked as assumed), the JSON field `explanation`, the false query triples of an accepted countermodel, and none for a rejected certificate. `leanrdf-decide --explain`.
- The MCP tool `explain` (nine tools) and the `minimize` and `out` arguments of `check`; Python and TypeScript `explain()` and `check(minimize=, out=)`.
- `examples/explanations/`: a subclass chain, the NDA domain rules, a certificate of 84 nodes cut to 9 for one answer, a padded (12 → 9) and a tampered certificate, run by `scripts/examples.sh explanations` and in CI. Docs page [Explanations](site/content/docs/explanations.md).

## 0.13.1 — 2026-12-15

A fix release: every package is at version 0.13.1, with no change to any library, checker or command line.

### Fixed

- `scripts/assurance.py` builds `TrustAll` before running `leanrdf-trust manifest`. The v0.13.0 release run failed in its Linux leg, so v0.13.0 has no tarballs or assurance pack attached; 0.13.1 is the first release that carries them.

## 0.13.0 — 2026-12-15

The assurance pack (F12, `add-assurance-pack`). Every package is at version 0.13.0. From this release on, each release carries `leanrdf-VERSION-assurance.tar.gz`.

### Added

- **Assurance pack** (`add-assurance-pack`): `scripts/assurance.py` writes `assurance/` for a release: `trust-manifest.json` (from `leanrdf-trust manifest`) with a summary, `simplifications.json`/`.md` with each impact, `w3c-report.json`/`.md` (passed, failed, skipped per W3C suite, read from the counts each runner pins with `#guard_msgs` and checked against the suite indexes; SHACL from `lake test`), `release-digests.json`, `reproducibility.md`, `provenance.md`, `compliance-mapping.md` (an engineering mapping to EU AI Act Art. 12 and 15 and ISO/IEC 42001 Annex A, not legal advice), a README and `index.json` with every file's SHA-256. `--tarball` writes a byte-reproducible `leanrdf-VERSION-assurance.tar.gz`. The release workflow builds it in the Linux leg and attaches it with the tarballs, in `SHA256SUMS` and the SLSA provenance; the `trust` CI job builds a dry-run pack on every pull request (artifact `assurance-pack`). `scripts/test_assurance.py`, a release-contract check, and the docs page [Assurance pack](site/content/docs/assurance.md).
- Measured: two clean builds on macOS arm64 give byte-identical executables; the tarballs differ in file times (recorded in `reproducibility.md`).

## 0.12.0 — 2026-12-14

SPARQL under entailment regimes (F10, `add-sparql-entailment`). Every package is at version 0.12.0. Without `--regime` and `--axioms`, `leanrdf-sparql` prints what it printed before.

### Added

- **SPARQL under entailment regimes** (`add-sparql-entailment`): `leanrdf-sparql query --regime simple|rdf|rdfs [--axioms RULES.n3]` runs the proven evaluator over the closure of `leanrdf-decide` under the regime and the domain rules. Theorems: `closure_entails`, `bgp_entailed`, `positive_entailed` and `regimeRows_answer` (every row is entailed), and on the fragment `closure_complete` and `bgp_complete` under `VocabComplete` (decided by `vocabComplete?`, `vocabComplete?_iff`). The JSON verdict adds `regime`, `closureTriples`, `complete` (with `completeness` or the `incomplete` reason) and `axioms`; `complete: true` means `MINUS`, `NOT EXISTS` and aggregates are correct for the regime. Axiom-clean and pinned; in `trust/theorems.json` and the lock.
- The `regime` and `axioms` arguments of the MCP tool `query` and of the Python and TypeScript `query`.
- `examples/sparql-entailment/`: plain matching against RDFS, `MINUS` and `NOT EXISTS` marked complete, an unknown IRI marked not complete, and the NDA domain rules, run by `scripts/examples.sh sparql-entailment` and in CI. Docs page [SPARQL under entailment regimes](site/content/docs/sparql-entailment.md).

### Changed

- `leanrdf-sparql` requires `leanrdf-decide`. The regime modules form a second library, `LeanRDFSparqlEntail`; `import LeanRDFSparql` builds nothing more than before. `LeanRDF.Sparql.answerOf` is the answer of a query from its rows, shared by `executeWith` and the regime command.
- The release workflow retries a container image push up to five times: ghcr.io dropped the connection twice while publishing 0.11.0.

## 0.11.0 — 2026-12-14

Domain rules as declared axioms (F14, `add-domain-rules`). Every package is at version 0.11.0. Without `--axioms` nothing changes: every rules digest is unchanged, and 0.10.0 certificates are accepted as before.

### Added

- **Domain rules** in an N3 subset (`LeanRDF/Parse/Rules/N3.lean`): `@prefix`, the terms of Turtle, a `# name:` comment per rule, `?v` variables, one head triple, and `math:lessThan`, `notGreaterThan`, `equalTo`, `notEqualTo`, `notLessThan` and `greaterThan` as value guards. Unsafe rules, blank nodes and duplicate or regime rule names are errors with a line and a column.
- **Entailment under domain rules**: `SatisfiesRules`, `SimpleEntailsUnder`, `RDFEntailsUnder`, `RDFSEntailsUnder` and `OWLEntailsUnder`, with the theorems `checkQuery_sound_under` (and `_simple_under`, `_rdf_under`, `Derives.owlFor_sound_graph_under`, `Derives.elFor_sound_graph_under`, combined in `checkRegimeUnder_sound`), `checkClash_sound_rdfs_under`, `checkCountermodelUnder_sound_simple/rdf/rdfs` and `checkCountermodelUnder_consistent`; with no rules each is the regime's (`rdfsEntailsUnder_nil`, `checkQuery_under_nil`, `checkRegimeUnder_nil`). Axiom-clean and pinned; in `trust/theorems.json` and the lock.
- **Envelope `axioms`**: the rule names and the digest of their canonical text; the `rules` digest is that of the regime extended by them. `Envelope.verifyUnder` rejects a certificate with axioms checked without them or under other rules.
- **`--axioms RULES.n3`** for `leanrdf-check` (verdicts name the `_under` theorems and list the rules as trusted input), `leanrdf-decide` (`decideUnderWithin`; a countermodel must satisfy every rule, or the verdict is unknown), `leanrdf-policy decide` (`decideOnUnder`, `decide_permit_sound_under` and the others) and `leanrdf-datalog` (the export includes the rules; the CertifyingDatalog cross-check takes a fifth `axioms` column).
- The `axioms` argument for the MCP tools `check`, `check_countermodel`, `entail` and `policy_decide`, and for the Python and TypeScript wrappers.
- `examples/domain-rules/`: the NDA rule as a plain check and as a policy guard, run by `scripts/examples.sh domain-rules` and in CI. Docs page [Domain rules](site/content/docs/domain-rules.md).

## 0.10.0 — 2026-12-14

The agent surface (F3, `add-mcp-server`): LeanRDF's command lines as Model Context Protocol tools. Distribution (F13, `add-distribution`): the checkers and the MCP server without a Lean toolchain. Every package is at version 0.10.0. No Lean API changes, and every rules digest is unchanged, so 0.9.0 certificates are accepted as before.

### Added

- **`leanrdf-mcp`**, a new package (`mcp/`, requires `leanrdf`, `leanrdf-sparql`, `leanrdf-shacl`, `leanrdf-check`, `leanrdf-decide`, `leanrdf-gate` and `leanrdf-policy`; no Elpi): an MCP server over stdio (JSON-RPC 2.0, one message per line) with the tools `check`, `check_countermodel`, `impact`, `entail`, `validate`, `query`, `gate` and `policy_decide`. Each tool calls a command line's `run` in-process with `--json`; its result is that JSON, unchanged, as text and as `structuredContent`, with `isError` only for an input error. The server adds no verdict or theorem, and nothing to the trusted base beyond the mapping of arguments to flags.
- `leanrdf-shacl validate --json`: the report as a JSON verdict, `proven` (exit 0) or `rejected` (exit 1) with its results, undetermined focus nodes and theorems; `input-error` (exit 3).
- `leanrdf-sparql query --json`: the answer as a JSON verdict, `proven` with `executeRows_answer`, the form, and SPARQL Query Results JSON or N-Triples; `input-error` (exit 3) on standard output.
- `examples/mcp/`: a recorded MCP session, replayed by `scripts/examples.sh mcp`, and a client configuration. CI builds and tests `mcp/` and replays the session.
- **Release tarballs** (`add-distribution`): `scripts/dist.sh` builds `leanrdf-check`, `leanrdf-decide`, `leanrdf-shacl`, `leanrdf-sparql`, `leanrdf-gate`, `leanrdf-policy`, `leanrdf-sg` and `leanrdf-mcp`, strips them, checks that they link only system libraries, and packs `leanrdf-VERSION-OS-ARCH.tar.gz` with the licences, a README and `SHA256SUMS`; `scripts/dist-smoke.sh` runs them with an empty environment. The Elpi tools are not included.
- `.github/workflows/release.yaml`: tarballs for Linux x86_64 and macOS arm64 and the container image on every run; on a tag push only, the tarballs and `SHA256SUMS` are attached to the release with SLSA build provenance, and the image is pushed to `ghcr.io/volland/rdf-lean`. A manual run is a dry run by default.
- `Dockerfile`: a multi-stage image, the pinned toolchain in the build stage and only the executables in a slim Debian, run as a non-root user, with no entrypoint.
- **Wrappers** over the `--json` command lines, mapping arguments as `leanrdf-mcp` does: `leanrdf` for Python 3.9+ (`wrappers/python/`, standard library only) and `@leanrdf/client` for Node.js 18+ (`wrappers/typescript/`, no runtime dependencies). Only `input-error` raises; `unknown` never means `refuted`. Not published to PyPI or npm.
- CI job `dist`: builds and smoke-tests the tarball on Linux and runs both wrappers' tests against it. Docs page [Install without Lean](site/content/docs/install.md).

## 0.9.0 — 2026-12-14

Policy decisions (F9, `add-policy-decisions`): an agent's tool call is decided against an ODRL-style policy base, and PERMIT, DENY and INCONSISTENT are each a theorem about the decision graph. The release also carries the ontology and verification track: lexical checks, triple-term sorts, an RDFS decision procedure, RDF/XML, SPARQL datasets, differential testing against oxilite, a smaller trusted base with a trust manifest, RDFC-1.0 canonicity, recursive SHACL, the full OWL 2 conditions, list rules of every length, and D-entailment with datatype rules, countermodels and value comparisons. Every package is at version 0.9.0.

### Added

- **`leanrdf-policy`**, a new package (`policy/`, requires `leanrdf`, `leanrdf-shacl`, `leanrdf-check` and `leanrdf-decide`; no Elpi): the vocabulary `pol:` (`policy/vocab.ttl`) of permissions, prohibitions and value classes, and the policy shapes (`policy/policy-shapes.ttl`), checked with the verified SHACL validator (`checkPolicies_conforms`).
- **Value classes**: `pol:onProperty`, `pol:operator` (`pol:lt` … `pol:gt`) and `pol:value` define a class by a comparison of an asserted value, decided by the O1d comparison guards (`mem_valueFacts`), so numeric and temporal conditions such as a clearance level or an expiry date are policy constraints.
- **Decisions**: `decide policies data R ev` over the decision graph (policy base, data, purpose and value facts), with `decide_permit_sound`, `decide_deny_sound`, `permit_consistent` and `decide_inconsistent_sound`. Prohibitions override permissions; missing or rejected evidence is NOT DECIDED.
- **Decisions within the fragment**: `findEvidence` and `decideAuto` take their evidence from `leanrdf-decide`; `decideAuto_total` and `allowed_iff_permit` say that a request in V1's fragment is always decided, and allowed exactly when permitted.
- **`leanrdf-policy decide | patterns | graph`**, with JSON output and exit codes 0 permit, 1 not decided, 2 evidence rejected, 3 input error, 4 inconsistent, 5 deny. `examples/policy-guard/`: a tool-call guard with `leanrdf-decide` as finder.
- **A kernel path for small certificates** (`shrink-trusted-base`), `LeanRDF/Cert/Kernel.lean`: `checkK`, `checkQueryK` and `checkClashK` over `List Triple`, which `decide +kernel` evaluates, with `checkK_ok`, `checkQueryK_ok` and `checkClashK_ok` (they accept only what the compiled checker accepts) and the corollaries `checkK_sound`, `checkQueryK_sound` (`_rdf`, `_simple`); in `leanrdf-check`, `checkRegimeK_sound`. `Certificate.isSmallK`: at most 64 data triples, 8 query triples, 32 nodes, kernel-safe guards only. The certificate theorems of the core and OWL tests are now proven without `native_decide`.
- `leanrdf-check --emit-lean OUT.lean` writes the kernel replay of an accepted small certificate; `check/CheckTests/Kernel/` replays the nine small certificates of the corpus.
- `scripts/native_decide.py`: every remaining `native_decide` names its reason (`-- native: <reason>`); none in library code.
- The `datalog` CI job runs CertifyingDatalog, pinned in `crosscheck/datalog/REV`, on every recorded certificate (`check/CheckTests/data/datalog.tsv`), through the new helper `leanrdf-datalog`.
- **A trust-base manifest** (`add-trust-manifest`), new package `trust/` (`leanrdf-trust`): `lake exe leanrdf-trust manifest` writes `trust-manifest.json` from the Lean environment, with the 78 main theorems of `trust/theorems.json` and their axioms (`Lean.collectAxioms`), every declaration that depends on `native_decide` with its reason, the source files and SHA-256 digests of `leanrdf-check`, `-sparql`, `-shacl`, `-sg` and `-gate`, and the simplifications. It fails when a library declaration uses an axiom other than `propext`, `Classical.choice` and `Quot.sound`, when a `#print axioms` pin disagrees, and when the theorem and `native_decide` part differs from the committed `trust/manifest.lock.json`. `leanrdf-trust comparator` writes the `lake comparator --paranoid` configuration from the same list. The new `trust` CI job runs it and uploads the manifest.
- **List rules for every length** (`add-list-rule-expansion`), `leanrdf-owl`: the OWL 2 RL and EL rules with an `rdf:List` premise (`prp-spo2`, `prp-key`, `cls-int1`, `cls-int2`, `cls-uni`, `cls-oo`, `scm-int`, `scm-uni`, `el-int-e`, `el-int-i`, and the clash rules `prp-adp`, `cax-adc`, `eq-diff2`, `eq-diff3`) are templates, expanded per list length of the data by `owlRulesFor g`, `owlELRulesFor g` and `owlClashRulesFor g`, up to 64 members (16 for the pair rules). Every instance of every length is proven sound (`ListTemplate.instance_sound`).
  - `leanrdf-check`, `leanrdf-gate`, `leanrdf-decide` and the Elpi tools check and search under the expanded lists; verdicts name `Derives.owlFor_sound_graph`, `Derives.elFor_sound_graph`, `checkClash_sound_owlFor` and `checkClash_sound_elFor`. Skipped list lengths are reported.
- **Lexical checks** (`tighten-lexical-checks`): `Rfc3987.isAbsoluteIri` (RFC 3987 §2.2) and `Bcp47.WellFormed` with its decider `Bcp47.isWellFormed` (BCP 47 §2.1); the N-Triples, N-Quads, Turtle and TriG parsers and the canonical serializers reject what they reject. `DInterp` gains `strVal_lex` and `strVal_lex_some`, so `checkClash_sound_rdfs` no longer assumes well-typed strings.
- **Triple-term sorts** (`add-triple-term-sorts`): `Presentation.tripleSorts` gives a triple term the sort of its component sorts; the countermodel JSON gains an optional `tripleSorts`, and all four negative tests of the W3C RDF 1.2 semantics suite are refuted.
- **An RDFS decision procedure** (`add-rdfs-decision-procedure`), new package `decide/` (`leanrdf-decide`): saturation in Lean (`saturate_sound`, `saturate_closed`, `saturate_fixpoint`), certificate search (`certifyQuery_accepted`, `certifyClash_accepted`) and `decideEntailment` for `simple`, `rdf` and `rdfs`, which returns a certificate or a countermodel.
- **RDF/XML** (`add-rdf-xml`): `LeanRDF.Xml`, an XML 1.0 reader with namespaces, and `LeanRDF.RdfXml.parse` by RDF 1.1 XML Syntax §7 with the RDF 1.2 productions (`rdf:parseType="Triple"`, `rdf:annotation`, `its:dir`); the W3C RDF 1.1 and 1.2 RDF/XML suites run on `lake test`, and `leanrdf-sparql query` reads `.rdf`.
- **SPARQL datasets** (`complete-sparql-datasets`): `queryDataset` builds the dataset of `FROM` and `FROM NAMED` (SPARQL 1.1 §13.2), with `executeRows_answer`; `leanrdf-sparql query` resolves their IRIs as named graphs of the store or as `file:` IRIs.
- **Differential testing** (`add-differential-testing`), new package `fuzz/` (`leanrdf-fuzz`): generators for every document format and SPARQL, a self-consistency oracle, oxilite oracles for documents and queries, and certificate mutation testing; a weekly workflow runs it against oxilite. It found seven bugs, each fixed with a regression test.
- **RDFC-1.0 canonicity** (`prove-rdfc-canonicity`): steps 2 to 4 of RDFC-1.0 as pure functions, and `canonicalNQuadsWith_iso`: isomorphic datasets whose blank nodes have distinct first-degree hashes get equal canonical N-Quads.
- **Recursive SHACL** (`add-shacl-recursion`): `readSchema` reads any shapes graph, recursive ones included; `Typing` is the well-founded semantics, with three values, and is two-valued on stratified schemas.
- **The full OWL 2 RDF-Based conditions** (`complete-owl-conditions`), `owl/LeanRDFOwl/Full.lean`: `OWLCondsFull`, with every row of §5, `Graph.OWLFullEntails`, `OWLCondsFull.toOWLConds`, `checkRegime_owl_full`, and a kernel-checked model of the full conditions.
- **D-entailment** (`add-d-entailment`): `Xsd.DType`, `Xsd.DValue`, `XsdInterp ds`, `Graph.DEntailsOver`, `RDFEntailsOver` and `RDFSEntailsOver`, and value normalization `Graph.vnorm` with `satisfies_vnorm`.
- **Datatype rules** (`add-datatype-rules`): the guards `valueIn` and `containsIllTyped`, `rdfRulesOver ds` and `rdfsRulesOver ds`, `checkQueryOver` with its soundness theorems, the `d-clash` rules, and `leanrdf-check --datatypes LIST`; an envelope over `ds` binds the regime `<regime>+<ds>`.
- **Countermodels over datatypes** (`add-datatype-countermodels`): the sort kinds `integer`, `decimal`, `boolean` and `dateTime`, `Presentation.dinterpOver`, `checkCountermodelOver`, and `--datatypes` for countermodels.
- **Value comparisons** (`add-value-comparison-guards`): `DValue.Lt` and `Guard.valueCompare` (`lt` … `gt`) for domain rules and policies; the Datalog export has one predicate per operator.

### Changed

- **The countermodel checker prunes its query search** (`LeanRDF/Model/Check.lean`): `firstAssignmentP` skips every assignment whose assigned part already falsifies a query triple, proven equal to the full search (`firstAssignmentP_eq`), so `countermodelFailure_eq_spec` and every countermodel theorem are unchanged. A five-blank query over a 62-sort model is checked in 0.06 s instead of over two minutes.
- **`toDatalog` exports every rule**: guards become atoms over one predicate per guard kind and triple-term patterns atoms over `tt/4`, backed by facts, so the Grdfs14 rules are exported. Graph triples are rules `triple(s, p, o) :- graph()` and fact nodes have the predecessor `graph()`, so CertifyingDatalog rejects a fake fact.
- **`OWLConds` gains seven fields** (`unionOf`, `oneOf`, `hasKey`, `allDisjointClasses`, `allDisjointProperties`, `allDifferent`, `allDifferentDistinct`). A hand-built `OWLConds`, PROV-O code downstream included, must supply them, or build `OWLConds.ofNoLists base noLists` from the 0.7.0 fields (now `OWLConds.Base`) and an interpretation whose list vocabulary is empty. Each field follows from `OWLCondsFull` (`OWLCondsFull.toOWLConds`).
- **The `owl` and `el` rules digests change** (`Regime.digest = rulesDigestWith rules templates caps`; the `simple`, `rdf` and `rdfs` digests do not). An `owl` or `el` certificate written by 0.7.0 is rejected with `envelope: rules digest mismatch`; re-bind it: check it without its envelope and `--emit-envelope`, or write it again.
- **The Datalog export covers the value guards**: a guard with parameters gets one predicate per parameter (`valueIn_integer`, `containsIllTyped_integer`, `valueCompare_lt`), with facts for the guard kinds of the exported rules. The kernel checker rejects these guards, as it does `containerMembership`.
- **SPARQL keywords are read by the longest match** (SPARQL 1.1 §19.8, note 3): a keyword needs no white space before another keyword or a number, so `FROMNAMED<g>` is `FROM NAMED <g>` and `LIMIT1` is `LIMIT 1`; a prefixed name or a longer keyword still wins. Found by the weekly differential run against oxilite (seed 202651).


## 0.8.0 — 2026-12-13

Certified memory (F7, `add-proof-carrying-memory`): certificates that cite tiramemsu statement records, checked in a view of the store, with exact retraction impact. Every package is at version 0.8.0.

### Added

- **Memory certificates** (`leanrdf-statements`, `LeanRDFStatements.Memory`): `Citation`, `MemCert`, `checkMem rules sg v q mc` (citations against the records, the certificate against `sg.toRDF v`), with `checkMem_ok`, `checkMem_sound`, `checkMem_sound_rdf`, `checkMem_sound_simple`, `checkMem_cites` and `checkMemRDF_sound` (an exported file that decodes in the view entails the query).
- **Strict citations and retraction impact**: `isStrict` (`isStrict_iff`), `impact sg v₁ v₂ cs`, `unimpacted_checks` and `impacted_rejected`; `checkCert_congr` (the checker reads the graph only through its facts). An exhaustive impact test over 12,312,696 small cases.
- **Memory envelope fields** `view`, `export` and `citations` (`LeanRDFStatements.MemoryJson`).
- **`leanrdf-check --statements FILE.jsonl --view VIEW`** and **`leanrdf-check impact`**; `checkMemRegime_sound`, `unimpacted_checks_regime`. `examples/certified-memory/`.
- **`memCertificate`** in `leanrdf-elpi`: Elpi certificates with citations.

### Changed

- `leanrdf-check` and `leanrdf-elpi` require `leanrdf-statements`.

## 0.7.0 — 2026-12-12

A contributors' release, contributed by Nicolas Rouquette (@NicolasRouquette), with Devin (Cognition AI) as collaborator, in #10 and #11: OWL 2 RL property chains, and OWL rule definitions that importing packages can unfold, both needed to prove PROV-O entailments downstream. Every package is at version 0.7.0. The digest of `owlRules` changes, so a certificate issued against the 0.6.x rule set is rejected; reissue it.

### Added

- **Property chains** (#11; `prp-spo2` of OWL 2 RL), `leanrdf-owl`: `owlRules` gains `prp-spo2-2` and `prp-spo2-3`, for `owl:propertyChainAxiom` over a list of two and of three properties, each proven sound. `OWLConds` gains the field `propertyChain` (OWL 2 RDF-Based Semantics §5.11, for a chain of any length), so a hand-built `OWLConds` needs that field. `owlRLDerivationRules` has 51 rules. Longer chains have no rule.
  - `listOf_two` and `listOf_three` moved from `LeanRDFOwl.ELSoundness` to `LeanRDFOwl.Lists`, beside the new `Chain`.

### Changed

- **The rule definitions of `leanrdf-owl` are exposed** (#10) (`LeanRDFOwl.Rules`, `LeanRDFOwl.EL`, `LeanRDFOwl.Clash`), so another package can prove that a rule is in `owlRules`, `owlELRules` or `owlClashRules` and apply it in a `Derives` proof. Their pattern helpers are public in the namespace `LeanRDF.Owl.Build`.

## 0.6.1 — 2026-12-08

A contributors' release: everything below is by Nicolas Rouquette (@NicolasRouquette), with Devin (Cognition AI) as collaborator, in #7, #8 and #9. Every package is at version 0.6.1.

### Added

- **Skolemization** (#9; RDF 1.1 Concepts §3.5), `LeanRDF/Core/Skolem.lean`: `skolemize base` and `unskolemize base` on `Term`, `Triple`, `Quad`, `Graph` and `Dataset` replace blank nodes by IRIs under `base ++ "/.well-known/genid/"` and back, in every position and inside triple terms; `unskolemize` leaves predicates as they are.
  - Theorems: `unskolemize_skolemize` on terms, triples and quads and `mem_unskolemize_skolemize` on graphs and datasets, for data without skolem IRIs of that authority outside predicates and without blank predicates (`SkolemFree`); `ground_skolemize`, skolemized data has no blank node.

### Changed

- **Lean module system** (#7, closes #6): every file of `LeanRDF`, `LeanRDFOwl` and `LeanRDFShacl` is a module, so packages written with the module system can import them. Definitions are exposed unless they use a private helper; `Graph` and `Dataset` stay abstract. No theorem statement changes.
  - Now public: `Vocab.rdf.mk`, `Vocab.rdfs.mk`, `Owl.o`, `Shacl.cc`, and the pattern helpers `v`, `c`, `tt`, `abc`, `abcProposition` of `LeanRDF.RDFS`.
- **Lean 4.36.0 is supported** (#7) beside the pinned 4.37.0-rc1: CI builds and tests every package on it (`scripts/toolchain.sh v4.36.0`). On 4.36 deeply nested JSON is rejected at the end of the input, not at level 10,000, because that limit is Lean 4.37's.

### Fixed

- **RDFC-1.0 stops at its work limit before it runs out of memory** (#8). Hash N-Degree Quads built the list of all orders of a group of related blank nodes with one hash, `k!` lists for a group of `k`, before it counted any of them against the limit. Two stars of 12 blank leaves (groups of 11) took 7.8 GB, and 13 leaves ran out of memory. It now reads one order at a time (`nthPermutation`), in the same sequence (`permutations_eq_map_nthPermutation`), and does not compute the number of orders past the limit (`factorialMin`), so labels, digests and the datasets that reach the limit are unchanged.

## 0.6.0 — 2026-12-02

### Added

- **The write gate**, package `gate/` (`leanrdf-gate`, F6): admission control for agent writes to a statement-graph memory. A delta is admitted only when the post-state conforms to the shapes (proven SHACL validator), every derived triple has a version-2 certificate the verified checker accepts against the post-state, and no supplied clash certificate is accepted. Under `--policy require-model`, a model of the post-state is also checked.
  - Theorems: `admit_conforms`, `admit_derived`, `admit_consistent`, `reject_sound`, and `checkModel_sound`.
  - Admitted writes become statement records in one transaction: added triples, retractions, and a provenance record `urn:leanrdf:certifiedBy` citing each certificate's SHA-256.
  - Exit codes 0 admitted, 1 rejected, 2 certificate rejected, 3 input error, 4 inconsistent; `--json` verdicts; `examples/write-gate/`.
- Every package is at version 0.6.0; CI builds and tests `gate/`.

### Changed

- **Lean 4.37.0-rc1** in every package (#5, with the documentation of #2). `lakefile.lean` sets `backward.match.sparseCases := false`, because in 4.37 a `match` with a wildcard adds `Classical.choice` to a declaration's axioms. No theorem statement changes. Tagged `v0.5.0-lean4.37.0-rc1`.
- **Performance** (#4): every tool is about 370× to 1,300× faster on the benchmark workloads, and proofs and verdicts are unchanged. The full report is in `docs/perf-10x.md`.
  - Elpi saturation is semi-naive, runs over interned terms, is driven from Lean, and is bounded in time and memory. Transitive rules leave Elpi's joins once the closure passes a size threshold. This search is untrusted, and the proven checker still decides every result.
  - In the trusted core, `checkQuery`, the countermodel checker and RDFC-1.0 use hash indexes and caches, each proven equal to its original definition. SHA-256 is faster.
  - SPARQL, SHACL and statement graphs use indexed matching, hash joins and semi-naive path closures, proven equal to the reference lists. `p+` and `p*` with a constant endpoint search from that endpoint.

### Fixed

- **Input handling** (#4): parsing reads the input in place and interns IRIs. Triple-term nesting is limited to 1,024 levels, malformed input exits with code 3, and the values `leanrdf-check` echoes are bounded.
- **RDF 1.2 directional literals in SPARQL** (#1): the string functions (`STRLEN`, `SUBSTR`, `UCASE`, `LCASE`, `CONTAINS`, `STRSTARTS`, `STRENDS`, `STRBEFORE`, `STRAFTER`, `CONCAT`, `REGEX`, `REPLACE`, `ENCODE_FOR_URI`) and `GROUP_CONCAT` accept `rdf:dirLangString` literals and keep their language and direction. Argument compatibility compares `(tag, direction)` exactly (SPARQL 1.2 §17.4.3.1). Queries parse `LANG_DIR` literals such as `"x"@en--ltr`.
- **BCP 47 subtag length** (#1): language subtags longer than 8 characters are rejected by the N-Triples serializer and the Turtle parser, so round-trips are stable.

## 0.5.0 — 2026-11-21

### Added

- Clash certificates: when one is accepted, the data has no model. The fixed-arity OWL 2 RL rules that conclude `false`, and the `inconsistent` verdict (exit 4).
- Finite countermodels checked by a verified model checker, so `refuted` (exit 5) proves non-entailment in the simple, RDF and RDFS regimes.

## 0.4.0 — 2026-11-20

### Added

- Package `leanrdf-check`: the verified certificate checker with no search, five regimes, `checkRegime_sound`, and a JSON verdict.
- SHA-256 and RDFC-1.0 canonicalization in the core, with an isomorphism theorem, plus graph digests.
- Certificate version 2, with an untrusted envelope that `leanrdf-check` verifies.

## 0.3.1 — 2026-10-31

### Changed

- Statement graphs export valid time as `tm:validFromMs` and `tm:validToMs`. tiramemsu's `tm export --format sg-nt12` output is checked byte for byte.

## 0.3.0 — 2026-10-31

### Added

- Package `leanrdf-statements`: bitemporal statement records, views, the exact reifier export to RDF 1.2, the kernel, criterion, history and quoting results, and `leanrdf-sg`.

## 0.2.0 — 2026-10-31

### Added

- RDF 1.2 core and syntax: triple terms, directional language strings, N-Triples, N-Quads, Turtle and TriG 1.2 on the W3C suites.
- RDF 1.2 semantics: `rdf:dirLangString`, `rdfs:Proposition`, the new axioms, and rdfs14 and rdfs14a proven sound.
- Datasets (N-Quads, TriG), XSD values with proven canonical forms, the oxilite bridge, `leanrdf-sparql` (algebra, proven evaluator, parser, W3C suite), `leanrdf-owl` (OWL 2 RL and EL classification) and `leanrdf-shacl` (SHACL Core with a proven validator).

## 0.1.0 — 2026-10-30

### Added

- The RDF model, N-Triples and Turtle parsers, RDF and RDFS entailment rules proven sound, the Elpi bridge, certificates with `check_sound`, and `leanrdf-demo`.
- Licensed `MIT OR Apache-2.0`, with CI for every package.
