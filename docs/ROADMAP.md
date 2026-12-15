# LeanRDF roadmap: from certified reasoning to certified agents

*Status: proposal, 2026-11-20. Baseline: v0.3.1 (`b407b97`). Progress: F1 and F2 released as v0.4.0; F4 and F5 released as v0.5.0; F6 released as v0.6.0; contributors' releases v0.6.1 and v0.7.0; F7 released as v0.8.0 (`add-proof-carrying-memory`); F9 and the ontology and verification track (§8, proposed on 2026-12-12) released as v0.9.0; F3's MCP server released as v0.10.0 (`add-mcp-server`), without `classify` and `explain`; F13 released as v0.10.0 (`add-distribution`): release tarballs for Linux x86_64 and macOS arm64, a container image, Python and TypeScript wrappers, without Windows, the Elpi tools or registry publishing; F14 released as v0.11.0 (`add-domain-rules`): domain rules in an N3 subset as named axioms, `--axioms` for the checker, the decider, the policy decisions and the Datalog export; F10 released as v0.12.0 (`add-sparql-entailment`): SPARQL over the certified closure under RDF, RDFS and domain rules, complete on the fragment, without OWL 2 RL; F12 released as v0.13.0, its first assurance pack attached to v0.13.1 (`add-assurance-pack`): a per-release assurance pack, attached and attested with the tarballs; F16 released as v0.14.0 (`add-faithful-explanations`): reachability-minimal certificates and explanations read off accepted certificates, with the MCP tool `explain`. §9 (2026-12-15) lists the open topics after v0.14.0, ranked.*

The roadmap on the site ([`site/content/roadmap.md`](../site/content/roadmap.md)) records what was built, P0 to S2. This file is the next plan. It ranks the gaps that stand between today's LeanRDF and its stated purpose, *the proof layer that agentic flows run through*, and says what to build next and why.

## 1. Where the product stands

LeanRDF is strong on the inside and thin at its edges.

| Layer | State | Assessment |
|---|---|---|
| Semantics (RDF 1.1/1.2, RDFS, OWL 2 RL/EL, SPARQL 1.1, SHACL Core) | Transcribed, axiom-clean, W3C-tested | Strong; no work needed to start agentic features |
| Checkers and proven engines | `checkQuery_sound`, `evalN_perm`, `validate_conforms`, `decode_toRDF` | Strong |
| Untrusted finders | Elpi saturation, oxilite bridge, classifier | Good for test-sized data |
| **Certificate as an artifact that travels** | JSON proof DAG, version 1; no binding to the graph, rule set or regime it was checked against | **Gap.** A certificate cannot be checked by a second party without out-of-band agreement |
| **Verdicts** | Exit codes 0/1/2/3; "not derived" is never "false" | **Gap.** No certified "no"; no detection of an inconsistent knowledge base, under which every ENTAILED is vacuous |
| **Agent interface** | Six CLIs with human-oriented text output | **Gap.** No structured verdict output, no tool server, no prebuilt binaries |
| **Memory integration** | Exact statement-graph export/decode with tiramemsu | **Gap.** Certificates and statement records do not refer to each other; no "certified as of time t" |
| **Certifiability (for auditors)** | Axioms pinned in tests; simplifications in `tg.md/` | **Gap.** No machine-readable trust-base manifest, no signed or reproducible release artifacts |

## 2. Gaps found

Each gap is a place where the product, as described in [`docs/articles/certified-reasoning-for-agentic-flows.md`](articles/certified-reasoning-for-agentic-flows.md), promises more than the code delivers, or where an agent would act wrongly on a correct LeanRDF answer.

1. **No standalone verifier.** "Pattern 6: certificates as messages between agents" says agent B checks agent A's certificate with the verified checker. No executable does this: `--cert` writes a certificate, but nothing reads one back and checks it against data. The executables are `leanrdf-demo`, `-oxilite`, `-classify`, `-sparql`, `-shacl` and `-sg`.
2. **Certificates are unbound.** A `Certificate` holds nodes, goals and a mapping. It does not record which graph, which rule set (`rdfsRules`, `owlRules`, regime), which checker version or which toolchain it was checked under. A certificate checked against the wrong graph can still pass if that graph happens to contain the facts it uses. Without a content hash this cannot be detected.
3. **No canonical graph identity.** Canonical N-Triples exists, but RDF Dataset Canonicalization (RDFC-1.0) does not, so two graphs that differ only in blank-node labels cannot get the same digest. (SHA-256 exists, in `sparql/LeanRDFSparql/Hash.lean`, but not in the core package.)
4. **Inconsistency is invisible.** OWL 2 RL's rules that conclude `false` (`cax-dw`, `cls-nothing2`, `prp-irp`, `prp-asyp`, `prp-pdw`, `eq-diff1`, `cls-com`, …) are left out ([Simplifications § OWL 2 RL without list rules](../tg.md/simplifications.md)). If the knowledge base has no model, every certified ENTAILED is still true, but vacuously so. An agent then acts on "proven" facts that carry no information. **This is the most dangerous gap for agents.**
5. **No certified "no".** Every reasoning verdict is ENTAILED or NOT DERIVED. Agents need REFUTED (a countermodel exists) to tell "I do not know" apart from "no". Without it, either they treat unknown as no (unsound) or they never conclude no (useless for policy checks).
6. **Reasoning and querying do not compose.** The proven SPARQL evaluator runs over asserted data. SPARQL under RDFS or OWL entailment, the question agents actually ask, has no guarantee.
7. **Datatype values stay out of entailment.** `LeanRDF.Xsd` computes values, but the semantics recognises only three datatypes. Rules such as "age ≥ 18" or "expires before now" cannot be certified, and 9 W3C RDF 1.2 semantics tests are not run.
8. **No write path.** Patterns 3 ("gate the write") and 5 ("memory that knows when") are built by hand from separate tools. Nothing admits a delta atomically with its SHACL report, its certificates and its statement record.
9. **The compiled path trusts the compiler.** `native_decide` (28 uses) puts the Lean compiler and runtime in the trusted base of every theorem about concrete data. CertifyingDatalog is a second checker, but it is not run in CI, and it cannot check certificates that use the rdfs14 rules.
10. **Distribution.** Using LeanRDF needs elan and a `lake build` of several packages. Agent frameworks (Python, TypeScript, MCP clients) cannot adopt it as a dependency.
11. **Traceability debt.** `tg trace --gaps` lists ADR 0001 as unimplemented and undocumented. This is trivial, but it is the only red line in an otherwise clean trace.

## 3. Ranking criteria

Every feature is scored from 1 (low) to 5 (high) on six criteria. The weights reflect the product focus: agentic AI first, then verifiable, then certifiable.

| Criterion | Weight | Question it answers |
|---|---|---|
| **A** Agentic impact | 25% | Does it change what an agent can safely do, or how cheaply it can do it? |
| **V** Verifiability gain | 20% | Does it extend what is proven, or close a soundness or vacuity hole? |
| **C** Certifiability | 15% | Does it help a third party (auditor, regulator, another agent) accept the result without trusting us? |
| **G** Gap severity | 15% | How wrong is an agent's behaviour today without it? |
| **U** Unlock | 10% | How many later features depend on it? |
| **E** Ease (inverse effort) | 15% | 5 means days with existing pieces; 1 means new theory and a quarter of work |

Score = 0.25·A + 0.20·V + 0.15·C + 0.15·G + 0.10·U + 0.15·E.

## 4. Features, ranked

| Rank | ID | Feature | A | V | C | G | U | E | **Score** | Closes gap |
|---:|---|---|---:|---:|---:|---:|---:|---:|---:|---|
| 1 | F1 | `leanrdf-check`: a standalone verifier | 5 | 4 | 4 | 5 | 5 | 5 | **4.65** | 1 |
| 2 | F2 | Certificate envelope v2 with RDFC-1.0 digests | 5 | 4 | 5 | 4 | 5 | 3 | **4.35** | 2, 3 |
| 2 | F4 | Certified inconsistency detection | 5 | 5 | 4 | 5 | 3 | 3 | **4.35** | 4 |
| 4 | F5 | Certified "no": countermodel certificates | 5 | 5 | 4 | 5 | 4 | 2 | **4.30** | 5 |
| 5 | F7 | Proof-carrying memory: certified as of time t | 5 | 4 | 5 | 4 | 2 | 3 | **4.05** | 8 |
| 6 | F6 | `leanrdf-gate`: admission control for agent writes | 5 | 3 | 4 | 3 | 3 | 4 | **3.80** | 8 |
| 7 | F9 | Certified policy decisions (tool-call guard) | 5 | 4 | 4 | 3 | 2 | 2 | **3.60** | 5, 7 |
| 8 | F3 | Agent surface: `--json` verdicts and an MCP server | 5 | 2 | 2 | 4 | 4 | 4 | **3.55** | 10 |
| 9 | F10 | SPARQL under entailment regimes | 4 | 4 | 3 | 3 | 3 | 3 | **3.45** | 6 |
| 9 | F12 | Assurance pack: trust-base manifest, signed reproducible releases | 3 | 3 | 5 | 3 | 3 | 4 | **3.45** | 9, 10 |
| 11 | F14 | Domain rules as declared axioms | 4 | 3 | 3 | 3 | 3 | 3 | **3.25** | — |
| 12 | F8 | D-entailment over XSD values | 4 | 3 | 3 | 3 | 3 | 2 | **3.10** | 7 |
| 12 | F13 | Prebuilt binaries and Python/TypeScript wrappers | 4 | 1 | 2 | 4 | 4 | 4 | **3.10** | 10 |
| 14 | F11 | Shrink the trusted base: kernel path, LF terms, a second checker in CI | 2 | 4 | 5 | 2 | 2 | 2 | **2.85** | 9 |
| 14 | F16 | Minimal certificates and faithful explanations | 4 | 2 | 3 | 2 | 1 | 4 | **2.85** | — |
| 16 | F17 | Scale: checker benchmarks, streaming check, compact certificates | 3 | 2 | 2 | 3 | 3 | 3 | **2.65** | — |
| 17 | F15 | OWL 2 RL list rules (keys, property chains, n-ary intersections) | 3 | 3 | 2 | 2 | 2 | 3 | **2.60** | — |
| 18 | F18 | SHACL recursion (done in O4), SHACL-SPARQL, SHACL rules | 3 | 3 | 2 | 2 | 1 | 2 | **2.35** | — |
| — | F19 | Close ADR 0001 in the trace | — | — | — | — | — | — | chore | 11 |

## 5. Feature cards

### F1 · `leanrdf-check`: a standalone verifier (4.65)

**What.** An executable and a library entry point that read a certificate, the data and a rule-set name, run the verified checker, and print a verdict with the usual exit codes. `leanrdf-check --data g.nt --query q.nt --rules rdfs|rdf|simple|owl --cert c.json`.

**Why first.** It turns the published Pattern 6 claim into a shipped tool, it costs days (`checkQuery` and `Certificate.parse` already exist), and it is the receiving side of every other feature. It is also the smallest trusted program in the product, which makes it the right thing for agents and auditors to install.

**Done when.** Round-trip tests pass: every certificate written by `leanrdf-demo`, `leanrdf-oxilite` and `leanrdf-classify` is accepted. Tampered certificates (wrong premise, wrong rule, fact not in the graph, wrong mapping) are rejected with exit 2, and the theorem the check stands for is named in the output.

### F2 · Certificate envelope v2 with RDFC-1.0 digests (4.35)

**What.** `version: 2` adds a header that binds the proof to its context: a `graph` digest (SHA-256 over RDFC-1.0 canonical N-Quads), a `query` digest, the `rules` identifier with a digest of the rule list, the `regime`, the checker version, the Lean toolchain, and the theorem name (`checkQuery_sound`, `owl_sound`, …). F1 recomputes every digest and rejects any mismatch. The header is untrusted metadata, and the checker never relies on it for soundness. It exists so that a second party knows exactly *what* was proven.

**Also.** Move SHA-256 from `leanrdf-sparql` to the core. Implement RDFC-1.0 (a W3C Recommendation, with a test suite) and prove the easy half: the canonical form is isomorphic to the input. Leave canonicity, "isomorphic inputs get equal outputs", as a tested claim recorded in `simplifications.md` until it is proven.

**Why.** Without binding, a certificate is a proof of *something* about *some* graph. With binding, it becomes a portable claim: "graph `sha256:…` RDFS-entails query `sha256:…`". Agents can cache it, log it, sign it and exchange it. Every later feature (memory, gate, policy, audit) carries this envelope.

### F4 · Certified inconsistency detection (4.35)

**What.** A new certificate goal kind, `clash`. It is a derivation whose last node fires a rule with head `false`. The theorem is `checkClash_sound : … → ¬ ∃ I, I ⊨ g`. Add the fixed-arity OWL 2 RL `false` rules and the RDF D-clash, an ill-typed literal of a recognised datatype. Every reasoning tool first asks Elpi for a clash and reports `INCONSISTENT` (a new exit code, 4) before anything else.

**Why.** It closes the vacuity hole. Today LeanRDF can hand an agent a correct but meaningless theorem. The rules are already Horn-shaped, and soundness proofs follow the existing pattern, so the risk lies in the semantic statement (`OWLConds` must expose the disjointness and irreflexivity conditions), not in the machinery.

**Done when.** The W3C OWL 2 RL inconsistency cases that fall in the fixed-arity fragment are certified. The classifier's two unsatisfiable classes are reported through the same mechanism.

### F5 · Certified "no": countermodel certificates (4.30)

**What.** For RDF, RDFS and simple entailment, the finder emits a *finite interpretation*: domain, `IR`/`IP`/`IEXT` tables, the literal and triple-term maps, and a blank-node assignment for `g`. A verified model checker confirms that the interpretation satisfies the regime's conditions and `g`, and that no assignment makes `q` true. The theorem is `checkCountermodel_sound : … → ¬ g.RDFSEntails q`. The verdict becomes `REFUTED`. The canonical model built from the saturated closure is the obvious candidate, and the existing small-model family (vacuity tests) is the starting code.

**Why.** It turns LeanRDF's verdicts from two values into four: PROVEN / REFUTED / UNKNOWN / INCONSISTENT. That is the minimum an agent needs to make a decision instead of only an assertion. It follows the house rule, *untrusted finds, Lean checks*, so no completeness proof for the rule set is required.

**Risk.** The infinite conditions (`rdf:_n` container axioms, all literals) need a finite representation with an "everything else" element. Prototype on simple entailment first, then RDF, then RDFS. OWL countermodels are out of scope.

### F7 · Proof-carrying memory: certified as of time t (4.05)

**What.** Join `leanrdf-statements` and certificates. A `fact` node may cite a statement record `eid`. A check takes a view (now, as of transaction `t`, valid at time `v`) and proves `(view g).RDFSEntails q`. Retraction impact is the set of certificates that cite a record no longer live in the view. It is computed exactly, because certificates name their premises.

**Why.** This is the "what did the agent know, and when" story with proofs attached. When a premise is corrected in tiramemsu, the agent learns exactly which conclusions lost their support. This is truth maintenance without trusting the store. It is also the strongest audit artifact the product can offer: a decision, its proof, and the bitemporal state the proof held in.

**Depends on.** F2 (the envelope carries the view and the export digest).

### F6 · `leanrdf-gate`: admission control for agent writes (3.80)

**What.** One command with one verdict for a proposed delta: SHACL-validate the post-state (proven validator), require an F2 certificate for every triple marked as derived, run the F4 clash check on the post-state, and on success emit tiramemsu statement records whose provenance cites the certificates. On failure, return the SHACL results and the rejected nodes as a repair target.

**Why.** "No proof, no entry" stops being an essay and becomes a single call that agent frameworks put in front of memory.

### F9 · Certified policy decisions as a tool-call guard (3.60)

**What.** A small policy profile: permissions, prohibitions and duties as RDF, with rules and shapes. A decision procedure returns `PERMIT` with a permission certificate *and* certified absence of a matching prohibition (F5 or the proven SPARQL evaluator over a certified closure), `DENY` with a prohibition certificate, or `NOT DECIDED`. Ship it with an example agent whose tool calls go through the guard.

**Why.** It is the flagship agentic demo: an agent that cannot call a tool unless a theorem says it may. It exercises F1, F2, F4 and F5 end to end. An ODRL subset is the natural target vocabulary. Start with a minimal vocabulary and map to ODRL later.

### F3 · Agent surface: `--json` verdicts and an MCP server (3.55)

**What.** Every CLI gets `--json`: `{verdict, exit, theorem, envelope, certificate | countermodel | report}`. `leanrdf-mcp` exposes `entail`, `check`, `validate`, `query`, `classify`, `gate` and `explain` as MCP tools whose results are those JSON verdicts.

**Status.** `--json` shipped with F1 in `leanrdf-check`, then in `leanrdf-gate`, `leanrdf-decide` and `leanrdf-policy`, and in `leanrdf-shacl` and `leanrdf-sparql` with `add-mcp-server`. The MCP server `leanrdf-mcp` (`add-mcp-server`) serves `check`, `check_countermodel`, `impact`, `entail`, `validate`, `query`, `gate` and `policy_decide`; `explain` followed with F16 (`add-faithful-explanations`); `classify` needs Elpi or a faster Lean closure (see `tg.md/simplifications.md`).

**Why.** It is cheap, and it removes the step where an LLM parses human text, the place where certified results would turn back into untrusted ones. Ship `--json` together with F1, and the MCP server after F4 and F5, so the tool contract carries all four verdicts from day one.

### F10 · SPARQL under entailment regimes (3.45)

The proven evaluator runs over a closure whose every triple is certified. Answers are then sound under RDFS or OWL 2 RL. With F5, absence-sensitive operators (`MINUS`, `NOT EXISTS`, aggregates) become correct for the regime on the closure fragment.

**Status.** Implemented, unreleased (`add-sparql-entailment`): `leanrdf-sparql query --regime simple|rdf|rdfs [--axioms RULES.n3]` runs the evaluator over the saturation of `leanrdf-decide`; every row is entailed (`bgp_entailed`, `regimeRows_answer`), and under `VocabComplete` the closure holds every entailed triple over its vocabulary (`closure_complete`, `bgp_complete`), which the verdict reports as `complete`. The MCP tool `query` and the wrappers take `regime` and `axioms`. Not done: OWL 2 RL, saturated named graphs, property paths under a regime, and completeness under domain rules (see `tg.md/simplifications.md`).

### F12 · Assurance pack (3.45)

Per release: a machine-readable trust-base manifest (each main theorem, its axioms, `native_decide` usage, the trusted executables and their source digests), the simplifications with their impact, the W3C pass report, reproducible builds, signed binaries with SLSA provenance, and a short mapping to EU AI Act record-keeping and accuracy obligations (Art. 12, 15) and ISO/IEC 42001 controls. Most of the content exists already. This feature packages it so that a third party can read it.

**Status.** Implemented, unreleased (`add-assurance-pack`): `scripts/assurance.py` builds `leanrdf-VERSION-assurance.tar.gz` with the trust-base manifest, the simplifications with their impact, the W3C report, release digests, provenance and reproducibility instructions, and the Art. 12/15 and ISO/IEC 42001 mapping; the release workflow attaches and attests it with the tarballs, and CI builds a dry-run pack on every pull request. Reproducible builds are measured, not guaranteed: two clean macOS arm64 builds gave identical executables, the tarballs differ in file times, and Linux is not yet compared. Binaries are covered by SLSA provenance, not code-signed (see `tg.md/simplifications.md`).

### F14 · Domain rules as declared axioms (3.25)

Agents run on business rules ("a contractor with an active NDA may read design docs") that no W3C semantics covers. Let users declare Horn rules, in Datalog or N3 syntax, as *named axioms*. The certificate theorem is then `g ∪ R ⊨ q`, with `R` listed in the envelope. This also covers oxilite's Datalog programs, an item already on the "Later" list. It is honest about where trust moves: to the rules the user wrote.

**Status.** Implemented, unreleased (`add-domain-rules`): rules in an N3 subset (one head triple, `math:` comparisons as value guards), entailment under them (`RDFSEntailsUnder` and the others) with `checkQuery_sound_under`, `checkClash_sound_rdfs_under` and `checkCountermodelUnder_sound_rdfs`, an `axioms` field in the envelope, and `--axioms` for `leanrdf-check`, `leanrdf-decide`, `leanrdf-policy decide` and `leanrdf-datalog`, the MCP tools and the wrappers. Not done: a Datalog syntax and oxilite's programs, domain rules with `--datatypes` or memory certificates, and completeness under domain rules (see `tg.md/simplifications.md`).

### F8 · D-entailment over XSD values (3.10)

Recognise `xsd:integer`, `decimal`, `boolean`, `dateTime` and `string` in the semantics, using the proven `LeanRDF.Xsd` value spaces. Add value-comparison guards. This unlocks numeric and temporal conditions in F9 and the 9 W3C tests that are not run today.

### F13 · Distribution (3.10)

Release binaries for macOS and Linux, a container image, and thin Python and TypeScript wrappers over the `--json` CLIs. No Lean toolchain is needed to *check*.

**Status.** Implemented by `add-distribution`: `scripts/dist.sh` and `.github/workflows/release.yaml` build tarballs of the seven command lines and `leanrdf-mcp` for Linux x86_64 and macOS arm64, with `SHA256SUMS` and SLSA provenance, and the image `ghcr.io/volland/rdf-lean`; `wrappers/python/` (`leanrdf`) and `wrappers/typescript/` (`@leanrdf/client`) wrap the `--json` command lines. Not done: Windows, the Elpi tools, and publishing the wrappers to PyPI and npm (see `tg.md/simplifications.md`).

### F11 · Shrink the trusted base (2.85)

A kernel-reducible path for small certificates (`decide` instead of `native_decide`, working around [String hash is opaque to the kernel](../tg.md/constraints.md)). Run the CertifyingDatalog cross-check in CI on every recorded certificate. Then lean-elpi LF proof terms as a second backend. This matters most to the certification audience, less to agents.

### F16 · Minimal certificates and faithful explanations (2.85)

**What.** Cut a certificate down to what its answers need, with a proof that it is still accepted, and explain a verdict from the certificate the checker accepted, never from a separate story.

**Status.** Implemented (`add-faithful-explanations`, unreleased): `Certificate.minimize` with `minimize_accepted`, `minimize_length_le` and `minimize_used` (reachability-minimal, not globally smallest); `explanationOf` with `explain_faithful`; `leanrdf-check --minimize [--out]` and `--explain [--json]`, `leanrdf-decide --explain`, the MCP tool `explain` and the wrappers' `explain`; `examples/explanations/`. Left out: smallest certificates over all derivations, explanations of memory certificates and of `--datatypes` countermodels.

**Why.** An agent or reviewer asks why; oxilite's `why` trees can be circular, and only a checked certificate gives an answer that cannot be wrong.

### F15–F18 · Coverage

These are completeness work, each recorded today as a simplification: list rules and property chains for OWL 2 RL, arbitrary-length EL intersections, SHACL-SPARQL (recursive shapes are done, by O4), checker benchmarks and compact certificates at oxilite scale. Schedule them when a user's ontology needs them, not before.

## 6. Plan

```
v0.4  Proof-carrying answers     F1 + F2 + --json (F3, part)        ← build next
v0.5  Four-valued verdicts       F4 + F5                            ← the agentic safety release
v0.6  Agent surface              F3 (MCP) + F6 + F13
v0.7  Proof-carrying memory      F7 (with tiramemsu)
v0.8  Certified decisions        F9 + F8 + F14 (+ F10)
cont. Certifiability track       F12 every release; F11 when an auditor asks
later Coverage                   F15–F18 on demand
```

Each line is one OpenSpec change (two for v0.5), following the project's existing practice: a proposal, specs with scenarios, tasks, `tg.md/` decisions and simplifications, archive, release.

## 7. What to build next, and why

**Build v0.4: `leanrdf-check` with certificate envelope v2 (F1 + F2), and `--json` output on the way.**

1. **It makes the published claim true.** The agentic article sells certificates as messages between agents. Today half of that exchange has no tool. Shipping F1 closes the distance between the story and the product before anyone else notices it.
2. **It is the cheapest high-value step.** The checker, the parser, SHA-256 and canonical N-Triples all exist. The new proof obligation (RDFC-1.0 output is isomorphic to its input) is modest, and the hard part (canonicity) can be recorded as a simplification first.
3. **Everything else depends on it.** Memory (F7), the gate (F6), policy (F9), the MCP tools (F3) and the assurance pack (F12) all carry the envelope and end in `leanrdf-check`. Building them first would mean retrofitting the format later.

**Then v0.5 (F4 + F5), immediately.** It is the release that matters most for safety. Until LeanRDF can say INCONSISTENT and REFUTED, an agent that uses it can still be confidently wrong: through a vacuous proof, or by reading "not derived" as "no". If only one proof-heavy feature can be funded this year, it is F4. It is smaller than F5, and it closes the only hole through which a *certified* answer can mislead.

**Deliberately not next:** more OWL or SHACL coverage (F15, F18), and scale work (F17). They make LeanRDF a better reasoner. The roadmap above makes it a better *proof layer for agents*, which is the gap no other project fills.

## 8. Ontology and verification track (2026-12-12)

The agentic features above sit on a semantic core with known limits, each recorded in [`tg.md/simplifications.md`](../tg.md/simplifications.md). This track improves that core. The O items concern modelling and semantics; the V items concern the trusted base and assurance. Each item is one OpenSpec change under `openspec/changes/`. All sixteen were archived on 2026-12-14 and released together in v0.9.0; later releases bundle whichever changes are archived.

| ID | Change | What it closes | Roadmap link |
|---|---|---|---|
| O1a | `add-d-entailment` | Three recognized datatypes: `XsdInterp ds`, the `Over` relations, value normalization | F8 |
| O1b | `add-datatype-rules` | Datatype rules and `--datatypes`; certificates over `ds` | F8 |
| O1c | `add-datatype-countermodels` | Countermodels over `ds` | F8 |
| O1d | `add-value-comparison-guards` | Numeric and temporal conditions in rules | F8, F9 |
| O2 | `add-list-rule-expansion` | OWL 2 RL list rules; EL intersections beyond three; one rule per chain length | F15 |
| O3 | `complete-owl-conditions` | The subset of the OWL 2 RDF-Based conditions; the base for OWL countermodels | — |
| O4 | `add-shacl-recursion` | Recursive shapes rejected. Applied: `readSchema` and `validateSchema` under the well-founded fixpoint, proven; the gate validates against a schema | F18 |
| O5 | `add-triple-term-sorts` | All triple terms share one sort in countermodels | — |
| O6 | `tighten-lexical-checks` | `IsWellTyped` as an assumption; IRIs and language tags checked partially | — |
| V1 | `add-rdfs-decision-procedure` | UNKNOWN for simple, RDF and RDFS entailment within a stated fragment | F5 follow-up |
| V2 | `shrink-trusted-base` | `native_decide` in every concrete proof; the Datalog cross-check not run in CI | F11 |
| V3 | `prove-rdfc-canonicity` | Canonicity tested, not proven | F2 follow-up |
| V4 | `add-trust-manifest` | Axioms pinned by hand in tests | F12 |
| V5 | `add-differential-testing` | Unproven parsers and certificate reader covered by fixed tests only | — |
| V6a | `add-rdf-xml` | No RDF/XML reader; 10 W3C subquery tests skipped. Implemented: `RdfXml.parse` on `LeanRDF.Xml`, both W3C RDF/XML suites pass, the SPARQL skip list is empty | — |
| V6b | `complete-sparql-datasets` | `FROM` / `FROM NAMED` ignored. Implemented: `queryDataset` (§13.2) with its membership theorems and `executeRows_answer`; the command line loads `FROM` graphs from the store, then `file:` IRIs; all 254 evaluation tests compared with oxilite | — |

**Order.** O6 and O5 first. Both are small, and both change the countermodel layer (`Presentation.dinterp`, `Canonical.build`) that V1's completeness proof is about. Landing them before V1 means V1 is proven once, against the final model layer: without the `IsWellTyped` hypothesis (O6), and with triple terms partly inside its fragment (O5). V1 next: it turns the RDFS verdicts into a decision procedure, and it makes F9's PERMIT/DENY total in its fragment. O1 after it, because F9's numeric and temporal policies wait for it, in the order O1a, O1b, then O1c and O1d (O1c also needs O5 and V1). O1 leaves `DInterp`, `rdfsRules` and the base relations unchanged and adds `Over` relations beside them, so it does not reopen V1's proofs. Then the assurance items V2 and V4, which are cheap and serve auditors. O2, O3 and O4 are coverage, with O2 before O3 so that `OWLCondsFull.toOWLConds` is written once over the final `OWLConds`. V3, V5 and V6 are hardening. Schedule those when a user needs them; within V6, `add-rdf-xml` is archived before `complete-sparql-datasets`, whose `sparql-syntax` delta is written over it.

**Shared surfaces.** The changes are independent in scope, but several edit the same definitions. Whichever lands second rebases its delta and re-proves what the first one moved:

| Surface | Changes | What the second one must do |
|---|---|---|
| `Canonical.build` | O5, V1, O1c | V1 restates `build` as pure functions with lemmas; O5 (per-key triple sorts) must keep those lemmas, or land before V1; O1c's literal kinds go through `kindOfLitOver ds`, with `WellFormed := WellFormedOver []`, so the D₀ lemmas stand |
| `Presentation`, `countermodels#Model presentations`, `#Negative entailment conformance` | O1c, O5, O6 | rebase the delta; the conformance counts in the spec are the sum of all three |
| `DInterp` | O6, O1a, O1c | O1 does not change `DInterp`, but `XsdInterp ds` extends it: O6 adds `strVal_lex`, and every model O1 builds (O1a's non-vacuity model, O1c's `dinterpOver` and `ds` small models) must then prove it |
| `OWLConds` | O2, O3 | O2 adds seven fields; `OWLCondsFull.toOWLConds` must cover them |
| `rules.digest` of recorded envelopes | O2 | `owl` and `el` envelopes are re-bound with `--emit-envelope`; no other change of the track moves a digest |
| `nativeDecide` list | V2, V4 | V4's lock shrinks when V2 lands; regenerate it with `--update-lock` |
| main theorem list | V4 and every proof change | V4's `trust/theorems.json` gains the new theorems of V1, V3, O1a–O1d, O3, O4 and V2's kernel theorems |
| parser generators | V5, V6a, V6b, O6 | V5's generators add RDF/XML after V6a and `FROM` after V6b, and follow O6's stricter IRI and language-tag checks |
| `sparql-syntax` command line and differential run | V6a, V6b | V6b's MODIFIED text includes V6a's; archive V6a first |

## 9. Open topics after v0.14.0 (2026-12-15)

Every feature ranked in §4 is now built: F1 to F14 are released, and F16 (minimal certificates, faithful explanations and the MCP tool `explain`) is released as v0.14.0. No OpenSpec change is active on `main`. What remains comes from three sources:
- the 29 simplifications in [`tg.md/simplifications.md`](../tg.md/simplifications.md);
- the non-goals that earlier changes wrote down;
- what the last releases taught.

This section lists each open topic, why it matters, and why it is worth the work, scored with the criteria of §3. None has an OpenSpec change yet. Each feature below would start with a proposal, as every feature so far has.

### 9.1 Ranking

| Rank | ID | Topic | A | V | C | G | U | E | Score |
|---|---|---|---|---|---|---|---|---|---|
| 1 | N1 | OWL 2 RL as a SPARQL regime | 4 | 4 | 3 | 3 | 3 | 2 | **3.30** |
| 2 | N3 | Completeness under domain rules | 4 | 5 | 3 | 3 | 2 | 1 | **3.25** |
| 3 | N2 | A fast certified closure, and the MCP tool `classify` | 4 | 2 | 2 | 2 | 4 | 3 | **2.85** |
| 4 | N8 | Wrappers on PyPI and npm | 4 | 1 | 2 | 2 | 1 | 5 | **2.65** (blocked on the owner) |
| 5 | N9 | Prove the query-side conditions of `complete: true` | 2 | 4 | 3 | 2 | 1 | 3 | **2.60** |
| 5 | N10 | Exercise the release path before a tag | 1 | 1 | 4 | 4 | 2 | 5 | **2.60** |
| 7 | N4 | Canonicity beyond first-degree hashes | 2 | 4 | 4 | 2 | 1 | 1 | **2.45** |
| 8 | N7 | Distribution hardening | 2 | 1 | 4 | 2 | 1 | 4 | **2.30** |
| 8 | N11 | Explanation follow-ups | 3 | 2 | 2 | 2 | 1 | 3 | **2.30** |
| 10 | N5 | A second checker (the rest of F11) | 1 | 4 | 5 | 1 | 1 | 1 | **2.20** |
| 10 | N6 | Scale (F17) | 3 | 1 | 1 | 3 | 2 | 3 | **2.20** |

### 9.2 Topic cards

#### N1 · OWL 2 RL as a SPARQL regime (3.30)

**Finding.** `leanrdf-sparql --regime` offers `simple`, `rdf` and `rdfs`. The OWL 2 RL closure is certified in `leanrdf-owl`, but it is not a saturation trace of `leanrdf-decide`, so the regime theorems of F10 (`closure_entails`, `bgp_entailed`) do not cover it. The simplification "No OWL 2 RL regime for SPARQL" records this.

**Why it matters.** Real ontologies use OWL: inverse, transitive and symmetric properties, `owl:sameAs`, property chains, keys. An agent that asks "which parts belong to this assembly?" over a transitive `partOf` gets the direct parts only, under every regime LeanRDF offers today. The answer looks complete and is not. A query must currently be run plain or under RDFS, and an agent cannot tell from the verdict that the ontology's own semantics were ignored.

**Why it is worth it.** It closes F10's largest gap, and it reuses two proven pieces: the certified OWL closure (`Derives.owlFor_sound_graph`) and the regime evaluator of F10. The new work is the bridge between them: a theorem that each triple of the OWL closure is OWL-entailed, in the form `bgp_entailed` needs. Completeness under OWL 2 RL is out of reach (there is no OWL decision procedure), so every OWL answer would honestly be `complete: false`. That is still a large step: every row an agent acts on would be entailed under the ontology's own semantics.

**Effort.** Medium to high: one proof bridge, the regime plumbing, examples. It depends on N2 for speed on anything beyond test-sized data.

#### N3 · Completeness under domain rules (3.25)

**Finding.** With `--axioms`, every SPARQL answer is `complete: false`, with the reason "there is no completeness theorem under domain rules". The countermodel check ignores comparison guards, so it is sound but incomplete. Both are recorded in the simplifications.

**Why it matters.** Domain rules are where business logic lives, and absence is where business questions are: "which contractors hold no active NDA?" is a `NOT EXISTS` over a derived class. Today LeanRDF answers it, and every row it returns is entailed. But it cannot say the list is complete, so an agent must treat an empty answer as "unknown", which defeats the question. Policy decisions get around this with per-decision countermodels (`decide_permit_sound_under`), but queries cannot.

**Why it is worth it.** It extends the completeness result of F10 (`closure_complete`, `bgp_complete`) from the fixed RDFS rules to RDFS plus safe Horn rules. Safe rules introduce no new terms, so saturation stays finite. The proof would mostly generalize `VocabComplete` to a rule set, rather than start from nothing. It is the step that makes domain rules usable for the questions people actually ask.

**Effort.** High: proof work in `decide` and `sparql`. The guard-aware countermodel check is a separate, smaller part.

#### N2 · A fast certified closure, and the MCP tool `classify` (2.85)

**Finding.** `classify` is the last tool the MCP server lacks. It does not strictly need Elpi: decide's Lean `saturate`, with the 181 rules of `owlELRulesFor`, classified the `owl-el-anatomy` example (716 triples, 228 subsumptions). But it took 131,602 ms, which is too slow for a tool an agent calls.

**Why it matters.** Classification is the first thing an agent does with an ontology: what is a subclass of what, which classes are unsatisfiable. Without the tool, an agent either runs an unchecked reasoner or does without.

**Why it is worth it.** Speed here unlocks three things:
- `classify` as a tool;
- N1 on realistic data;
- faster `leanrdf-decide` everywhere.

The checker does not need to change: a faster finder (indexed joins, semi-naive evaluation) only produces the same trace sooner, and the existing checker still verifies it. So the speed comes without enlarging the trusted base.

**Effort.** Medium: engineering, not proof, since the result is checked.

#### N8 · Wrappers on PyPI and npm (2.65, blocked)

**Finding.** The Python and TypeScript wrappers install from a Git tag only (`pip install "git+…@v0.13.1#subdirectory=wrappers/python"`).

**Why it is worth it.** `pip install leanrdf` and `npm install @leanrdf/client` are how most agent builders will find and adopt LeanRDF. The packages already exist and are tested; publishing them is configuration plus a release step.

**Blocked on.** The owner's PyPI and npm accounts or tokens, and a decision on package names. Trusted publishing from the release workflow would avoid long-lived tokens.

#### N9 · Prove the query-side conditions of `complete: true` (2.60)

**Finding.** `complete: true` rests on two kinds of condition:
- **Data conditions** (`VocabComplete`): decided by a checker proven equivalent to them (`vocabComplete?_iff`).
- **Query conditions** (no property paths, no `GRAPH`, every query IRI and literal in the regime graph): checked by code, not by a theorem.

Above basic graph patterns, the operators rest on the evaluator's algebra theorem.

**Why it is worth it.** `complete: true` is the strongest claim LeanRDF makes to an agent: an empty answer means a real absence. Every other verdict of that weight is backed end to end by a theorem. Proving the query-side check, and stating completeness for the whole algebra over a complete graph, removes the last unproven step under that claim. The pieces exist: the evaluator is proven against the semantics, and `bgp_complete` covers the leaves.

**Effort.** Medium: proof work on code that already exists.

#### N10 · Exercise the release path before a tag (2.60)

**Finding.** The v0.13.0 release run failed after its tag was pushed:
- the assurance step built the `leanrdf-trust` executable but not `TrustAll`, which the executable loads at run time;
- CI did not catch it, because its `trust` job builds every default target, and the PR check builds only a dry-run pack;
- the result was a published release with no files, fixed by v0.13.1 a few hours later.

Two related lessons from the same releases:
- the container image push failed twice on network errors before a retry was added;
- the weekly oxilite cross-check had last run before the parser fix it prompted (`3a80397`); a manual run on `eaabf9f` passed (H2).

**Why it is worth it.** The release is the artifact that auditors and users actually consume (§F12), and each failure so far was found only after tagging. A scheduled or per-PR dispatch of `release.yaml` with `dry_run: true`, building the full assurance pack, would have caught the v0.13.0 failure before the tag. It costs CI time and no design work.

**Effort.** Low: a workflow trigger and a path filter.

#### N4 · Canonicity beyond first-degree hashes (2.45)

**Finding.** RDFC-1.0 canonicity is proven where distinct blank nodes have distinct first-degree hashes (`canonicalNQuadsWith_iso`): 33 of the 64 W3C rdf-canon tests. Beyond that, where Hash N-Degree Quads runs, it is tested. `prove-rdfc-canonicity` left this as a non-goal, because `hashNDegree` is `partial`.

**Why it matters.** Envelope digests bind a certificate to its data. If two isomorphic graphs could get different digests, a valid certificate would be rejected. A false accept is impossible: a different digest never matches. But for graphs with symmetric blank-node structure (lists of anonymous nodes, reified statements), the binding rests on testing, not proof.

**Why it is worth it.** It is the largest remaining trust gap in the envelope, the piece every certificate carries. It matters most to the certifiability audience (C = 4), and less to agents day to day.

**Effort.** High: a terminating reformulation of Hash N-Degree Quads, then a proof about the choice among permutations.

#### N7 · Distribution hardening (2.30)

**Finding.** Recorded as simplifications or measured:
- no Windows builds;
- executables not code-signed beyond the Sigstore build provenance;
- no attestation for the container image;
- release tarballs not bit-reproducible: the executables are, on macOS arm64, but tar records file times and owners;
- no Elpi tools in the release.

**Why it is worth it.** Each item is small, and together they move the release from "verifiable by someone with `gh`" to "verifiable by standard tooling". Specifically:
- an image attestation (`actions/attest-build-provenance` on the pushed digest);
- deterministic tar options (`--mtime`, `--owner`, `--sort=name`);
- macOS notarization.

This is what a security review checks first. Windows widens who can run the checker at all.

**Effort.** Low to medium per item; notarization needs an Apple developer account.

#### N11 · Explanation follow-ups (2.30)

**Finding.** F16 explains:
- accepted certificates;
- refutations, but only by the ground query triples the countermodel makes false.

It does not explain:
- refutations with one witness per blank-node assignment;
- `--datatypes` countermodels;
- memory certificates.

Minimization is reachability-minimal, not globally smallest.

**Why it is worth it.** Explanations are what a human reviewer of an agent's action reads. The gaps are in the cases where explanations are most needed: a "no" over data with blank nodes, and decisions about stored memory. Each follow-up reuses `explanationOf` and its faithfulness theorem.

**Effort.** Low to medium per case.

#### N5 · A second checker: the rest of F11 (2.20)

**Finding.** `shrink-trusted-base` delivered a kernel path for small certificates and the CertifyingDatalog cross-check in CI. It left as non-goals:
- Lean proof terms produced by the lean-elpi bridge, as an independent second checker;
- kernel paths for the countermodel checker, the SHACL validator and statement graphs, which still use `native_decide` through hash maps.

**Why it is worth it.** A second, independently built checker is the strongest answer to "what if the checker itself is wrong". It matters to a regulator or a high-assurance user, and not to day-to-day agent use. Hence the low score despite C = 5.

**Effort.** High: new theory and a quarter of work, as §3 defines E = 1.

#### N6 · Scale (F17) (2.20)

**Finding.** There are no checker benchmarks, no streaming check, and no compact certificate format. Certificates are JSON proof DAGs; F16's minimization cut one example from 84 nodes to 9, which shows how much redundancy unminimized certificates carry.

**Why it is worth it.** Not yet. §7's reasoning still holds: scale makes LeanRDF a better reasoner, not a better proof layer. Schedule it when a user brings data at oxilite scale, and start with benchmarks, so the first optimization is measured.

### 9.3 Housekeeping

These need no spec:

- **H1 · A blog post on explanations.** F16 shipped in v0.14.0 without one.
- **H2 · Re-run the oxilite cross-check on `main`.** Done on 2026-12-15 at `eaabf9f`, seed 202651, 2,000 cases per format: 0 unclassified failures, 451 classified differences, so the parser fix of #34 holds. The weekly run continues.
- **H3 · Remove finished worktrees and merged branches.** There are 26 local worktrees and about 40 merged branches on GitHub.
- **H4 · Fill in the ISO/IEC 42001 references.** `compliance-mapping.md` cites Annex A controls by number from an engineering reading. Check them against the standard's text before anyone relies on them.

### 9.4 Recommended order

```
now    N10 + H1 (blog)                    cheap, and N10 prevents a repeat of v0.13.0
next   N2 then N1                         the fast closure first, so the OWL regime is usable; classify ships with N2
then   N3, with N9                        completeness under rules, and the proof of the query-side conditions
any    N8 when the owner sets up the registries; N7 and N11 in small changes
later  N4, N5, N6                         for auditors, and when data grows
```

**Why this order.**
- **N2 before N1:** the OWL regime without a fast closure would work only on examples.
- **N3 after N1:** both extend the regime machinery of F10, and N3 is the harder proof, better done once the plumbing has settled.
- **N10 first:** it is a few hours of work that guards every later release.
