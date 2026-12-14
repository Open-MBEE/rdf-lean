## Context

- `checkNode`, `checkCert`, `check` and `checkQuery` (`LeanRDF/Cert/Check.lean`) run over `Graph`, whose representation is a private `Std.HashSet Triple` with a cached sorted list (`LeanRDF/Core/Graph.lean`). `checkQuery` also builds a `Std.HashSet Triple` of the accepted conclusions and reads the mapping through `muFast`. All of this hashes strings.
- `check_sound`, `checkQuery_sound`, `checkQuery_sound_rdf`, `checkQuery_sound_simple` and `checkRegime_sound` are the soundness theorems. Their axioms are pinned in `Tests/Cert/Axioms.lean` and `check/CheckTests/Regime.lean`.
- The Boolean forms `checkB`, `checkQueryB`, `checkClashB`, `checkCountermodelB` and `checkRegimeB` exist so that tests can use `native_decide`, because `Except` has no decidable equality ([[decisions#Own certificate format with a Datalog export]]).
- Observed on Lean 4.37.0-rc1 (`leanprover--lean4---v4.37.0-rc1`):
  - `native_decide` adds an axiom per use, for example `t._native.native_decide.ax_1_1`;
  - `decide` reduces `String` equality and `List.lookup` over string keys;
  - `decide` and `decide +kernel` get stuck on `("…#_3".drop 44).toString.toNat?`, which is what `containerIndex?` computes, and on `hash "a"`;
  - `decide +kernel` on a string lookup depends only on `propext`, `Classical.choice` and `Quot.sound`.
- `Tests/Entailment/Propositions.lean` already proves list membership of literal triples with `decide` (`rw [g3, Graph.mem_ofList]; decide`), so the derived `DecidableEq Triple` reduces in the kernel.
- Test data built by a parser (`nt "…"`, `ttl "…"`) cannot be reduced by the kernel: the parsers are `partial` ([[decisions#Recursive-descent N-Triples parser]]).
- `toDatalog` drops every guard of a rule, and every rule with a triple-term pattern over variables. The six Grdfs14 rules have such patterns. In each of them, the triple term in the head also occurs in the body.

## Goals / Non-Goals

**Goals:**
- A theorem about a small certificate on literal data, obtained with no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.
- No change to the statement of any existing soundness theorem.
- Every recorded certificate is checked a second time: by the kernel when it is small, and by CertifyingDatalog when it is a query certificate.
- A reason for every `native_decide` that remains.

**Non-Goals:**
- A kernel path for the countermodel checker, the SHACL validator or statement graphs. They are built on hash maps (`Presentation.index`, `GIdx`) and stay on `native_decide`.
- A kernel path for `containerMembership` and `illTypedString` guards. See the open questions.
- Changing `Graph` itself.
- The lean-elpi LF backend of roadmap F11 ([[decisions#Own checker first, LF backend later]]). It stays later work.
- Removing the Boolean forms (`checkB` and others). Large certificates still need them.

## Decisions

### A list checker for the kernel beside the hash-set checker

`LeanRDF/Cert/Kernel.lean` defines `checkNodeK`, `checkCertK`, `checkK` and `checkQueryK`. They mirror `checkNode`, `checkCert`, `check` and `checkQuery`, with these differences:
- the graph and the query are `List Triple`;
- graph membership is `List.elem` under the derived `DecidableEq Triple`;
- accepted conclusions are a `List Triple`;
- the mapping is `Certificate.mu`, a list lookup, not `muFast`;
- results are `Option` (and `Bool` at the top), with no error strings.

```lean
def checkK (rules : List Rule) (gl : List Triple) (c : Certificate) (t : Triple) : Bool
def checkQueryK (rules : List Rule) (gl ql : List Triple) (c : Certificate) : Bool
```

- **Alternative rejected:** a kernel-reducible `Graph` (a sorted list or a red-black tree). Every graph proof and the indexed checkers of [[decisions#Fast trusted code proven equal to its specification]] would change, and the tools would get slower.
- **Alternative rejected:** a `Hashable` instance with a structural string hash. `Std.HashSet` uses the instance it is given, but `Term`'s derived `Hashable` calls `String.hash`, and replacing it changes every hash set in the library.
- **Alternative rejected:** `Except String` results, as in the compiled checker. The kernel would have to build every error message, including `Nat.repr` of node ids.
`checkClashK rules clashes gl c` is `checkClash` over the same list form, so the clash theorems of `owl/OwlTests/Clash.lean` move to the kernel path too (added during implementation: task 3.2 lists `Clash.lean`, and without it no clash theorem could move).

- **Reason:** motivated by [[constraints#String hash is opaque to the kernel]]. The new code is about 100 lines and is used only for concrete proofs. It amends [[decisions#Axiom-clean library]], which said "No kernel-reducible checker in v0.x".

### Kernel soundness by refinement

The kernel checker gets no soundness proof of its own. Instead, it is proven to accept only what the compiled checker accepts:

```lean
theorem checkK_ok      : checkK rules gl c t = true → check rules (Graph.ofList gl) c = .ok t
theorem checkQueryK_ok : checkQueryK rules gl ql c = true →
    checkQuery rules (Graph.ofList gl) (Graph.ofList ql) c = .ok ()
theorem checkClashK_ok : checkClashK rules clashes gl c = true →
    checkClash rules clashes (Graph.ofList gl) c = .ok ()
```

The soundness theorems are corollaries:

```lean
theorem checkK_sound : checkK rules gl c t = true → Derives rules (Graph.ofList gl) t
theorem checkQueryK_sound : checkQueryK RDFS.rdfsRules gl ql c = true →
    (Graph.ofList gl).RDFSEntails (Graph.ofList ql)
theorem checkQueryK_sound_rdf : checkQueryK RDFS.rdfRules gl ql c = true →
    (Graph.ofList gl).RDFEntails (Graph.ofList ql)
theorem checkQueryK_sound_simple (hq : ∀ t ∈ ql, t.WellFormed) :
    checkQueryK RDFS.simpleRules gl ql c = true → (Graph.ofList gl).SimpleEntails (Graph.ofList ql)
-- check/LeanRDFCheck/Kernel.lean
theorem checkRegimeK_sound : checkRegimeK r gl ql c = true → r.Entails (Graph.ofList gl) (Graph.ofList ql)
```

The proofs go node by node: `checkNodeK` returning `some t` on `done` implies `checkNode` returning `.ok t` on `done.toArray`, using `Graph.mem_ofList`, `Graph.mem_toList` and `Std.HashSet.contains_ofList`.

- **Alternative rejected:** a direct proof that `checkQueryK` gives `Derives`. It would repeat `checkNode_sound` and the regime lemmas, and the two checkers could drift apart.
- **Alternative rejected:** an equivalence (`↔`). Soundness needs one direction only. The other direction, for certificates with kernel-safe guards, is tested on the corpus instead of proven.
- **Reason:** the theorems an auditor reads (`checkQuery_sound` and the others) stay the only statements about semantics. Follows [[decisions#Fast trusted code proven equal to its specification]].

### Kernel-safe guards only

`Guard.kernelSafe : Guard → Bool` (new) holds for `stringLiteral`, `langLiteral` and `dirLangLiteral`. These guards only match on a term and compare an IRI with `xsd.string`. `checkNodeK` rejects a node whose rule has any other guard. `containerMembership` calls `containerIndex?`, which uses `String.drop` and `String.toNat?`. `illTypedString` calls `Xsd.isStringLexical`. The kernel does not reduce either.

- **Alternative rejected:** rewrite `containerIndex?` over `String.toList`. On 4.37 a `String` is a `ByteArray`, and the UTF-8 decoding behind `String.toList` may not reduce either. This is an open question, not part of the first step.
That these three guards reduce was confirmed by task 1.1: `decide +kernel` evaluates `xsd.string` equality and a `GrdfD1-string` node over a 32-character literal, with only the three standard axioms; `containerIndex? (rdf.member 3)`, `Xsd.isStringLexical "abc"` and `hash "a"` get stuck. Had it failed, `Guard.kernelSafe` would hold for no guard, and only guard-free rules would qualify. Guards added later (for example the value guards of the `add-d-entailment` series) are not kernel-safe until a test shows they reduce.

- **Reason:** motivated by the new constraint *String slicing is opaque to the kernel*. Certificates that use container rules (`Tests/Entailment/FullRules.lean`) or the datatype clash (`Tests/Cert/Clash.lean`) keep `native_decide`, with the reason `guard`. The theorems of `decide/DecideTests/` (added by `add-rdfs-decision-procedure`, after this design was written) run over data parsed by `nt "…"` and keep `native_decide` with the reason `parsed-data`.

### Small certificates by fixed bounds

`Certificate.isSmallK rules gl ql c` holds when `gl.length ≤ 64`, `ql.length ≤ 8`, `c.nodes.length ≤ 32`, and every node's rule other than `fact` is in `rules` and kernel-safe. It takes the rule list, which the first draft left out: kernel safety is a property of the rule a node names. The bounds keep each kernel proof under 10 seconds on CI. The first task measures kernel time on generated chains of growing size, and fixes the bounds in the definition and in the decision before the rest is written.

Measured (task 1.1, Lean 4.37.0-rc1, Apple silicon, kernel time after the ~0.9 s import): `rdfs11` chains of 5, 17, 33, 65 and 129 nodes take 0.05, 0.15, 0.4, 1.3 and 4.3 s under `rdfsRules`, and the same under `owlELRules` (rdfs11 is found early in every list). At the bounds (64 data triples, 8 query triples, 33 nodes with a `stringLiteral` guard, `owlELRules`) the whole file takes 1.6 s. The bounds 64/8/32 stand.

- **Alternative rejected:** no bound; let `decide +kernel` run as long as it takes. A slow kernel proof makes the whole build slow, and the failure ("deep recursion" or a timeout) says nothing about the certificate.
- **Reason:** `--emit-lean` needs a clear rule for when to write a kernel theorem and when to fall back to `native_decide`.

### decide +kernel for concrete proofs

Tests write `checkQueryK_sound (by decide +kernel)`. The `+kernel` option skips the elaborator's reduction and asks the kernel to check `checkQueryK … = true` by evaluation.

- **Alternative rejected:** plain `decide`. It first reduces with the elaborator at default transparency, which is slower, and can fail where the kernel succeeds.
- **Reason:** the result depends only on the standard three axioms, which was checked on 4.37.0-rc1. Motivated by [[constraints#Lean toolchain 4.37]].

### Kernel replay of recorded certificates

`leanrdf-check --emit-lean OUT.lean` writes, for an accepted small certificate:
- the data, the query and the certificate as Lean literals;
- a theorem `<name>_kernel : (Graph.ofList gl).<Regime>Entails (Graph.ofList ql)` proven by `checkRegimeK_sound (by decide +kernel)`;
- a `#guard` that the literal data and query have the same triples as the files they came from, reading them with `include_str`;
- with `--emit-lean-tag TAG`, a `@tg: verifies::` edge above the theorem (`scripts/emit-kernel.sh` passes it for the pet replay).

The `#guard` runs compiled code, but it is not part of the theorem. It only ties the literal to the file for the reader. `scripts/emit-kernel.sh` regenerates `check/CheckTests/Kernel/` from `corpus.tsv`, and the `check` job fails if the result differs from the committed files.

The kernel path checks the certificate body only. It never verifies a version-2 envelope: the envelope's digests are SHA-256 over RDFC-1.0 canonical N-Quads, and neither reduces in the kernel. `checkRegimeK` therefore takes the regime as an argument rather than reading it from the envelope, and the kernel theorem says nothing about digests. Binding a certificate to its graph stays the job of the compiled `leanrdf-check`, which runs `Envelope.verify` before it emits the Lean file.

- **Alternative rejected:** run the kernel on parsed data. The parsers are `partial`, so the kernel cannot evaluate them.
- **Reason:** the theorem the kernel proves is about the literal graph, and it says so. The emitter is untrusted: a wrong emitter yields a theorem about other data, which the `#guard` catches.

### Guards and triple terms as Datalog facts

`toDatalog` keeps its `triple/3` atoms and adds:
- for each guard kind, a unary predicate (`stringLiteral/1`, `langLiteral/1`, `dirLangLiteral/1`, `containerMembership/1`, `illTypedString/1`). It has a fact for every term of the graph and of the certificate's conclusions that the guard's `check` accepts, and the guard becomes a body atom of its rule;
- a predicate `tt/4` with a fact `tt(c, s, p, o)` for every triple term `c = <<( s p o )>>` that occurs, nested or not, in the graph or in a conclusion. A triple-term pattern over variables becomes a fresh variable `?T` and a body atom `tt(?T, …)`. A head triple term is replaced by the same variable as the identical body pattern;
- the facts as vertices with no predecessors, listed as predecessors of the nodes that use them;
- one atom `graph()`. CertifyingDatalog's `-g` validation (`checkDagValidityWithUnivDatabase` at the pinned revision) checks against the universal database, so it accepts every vertex without predecessors whatever it is. Every graph triple is therefore the rule `triple(s, p, o) :- graph()`, every rule with an empty body gets the body `graph()`, and a node for a fact or an axiom has `graph()` as its predecessor. A fake fact matches no rule and is rejected; the only leaves taken on trust are `graph()` and the guard and `tt` facts the exporter computed. (Found during implementation: with graph triples as empty-body rules, `owl-fake-fact.json` was accepted.)

A rule is still left out when a head triple-term pattern does not occur in its body. No rule of `rdfsRules`, `owlRules` or `owlELRules` has one, and a `#guard` keeps it that way.

- **Alternative rejected:** keep dropping guards and Grdfs14 rules. CertifyingDatalog would then check a more permissive program, and certificates with triple terms would not be checked at all.
- **Reason:** the cross-check becomes a check of the same rules. The guard facts are computed by untrusted exporter code, which is acceptable because the export is not part of the trusted base ([[decisions#Own certificate format with a Datalog export]]). This closes [[simplifications#Proposition rules are not exported to Datalog]], which deviates from [[constraints#RDF 1.2 entailment patterns]].

### CertifyingDatalog on its own toolchain in CI

`crosscheck/datalog/REV` pins a commit of knowsys/CertifyingDatalog. The `datalog` CI job:
1. builds `leanrdf-datalog`, a new executable in `check/` that is not a default target and not part of the trusted tool, like `leanrdf-io-bench`;
2. exports every certificate listed in `check/CheckTests/data/datalog.tsv`;
3. clones CertifyingDatalog at `REV`, fetches the Mathlib cache with `lake exe cache get`, and builds it on its own `lean-toolchain`;
4. runs its graph validation on each export, and compares the outcome with the expected one.

`datalog.tsv` lists every certificate of the corpus and of `examples/certificate-check/`, with one of `agree`, `reject` (a tampered certificate both checkers must refuse) or `not-exportable: <reason>`: `clash`, `countermodel`, `envelope` (`leanrdf-check` rejects only the envelope, and the body is checked in another row) and `input` (the file is not a certificate). The driver checks the list itself first: every corpus row and example certificate has a row, and every clash certificate is `not-exportable: clash`. CertifyingDatalog checks the derivations, not the query: whether the conclusions cover the query stays LeanRDF's check.

- **Alternative rejected:** require CertifyingDatalog from a LeanRDF package. It needs Mathlib and a different toolchain ([[constraints#CertifyingDatalog needs Mathlib]]), and a Lake `require` would pull both into every user's build.
- **Reason:** LeanRDF never depends on the second checker, so [[decisions#Own certificate format with a Datalog export]] and [[decisions#Dependency-free core package]] hold. A disagreement fails CI and is a bug in the exporter, in LeanRDF's checker or in CertifyingDatalog. Each case is investigated, never silenced.

## Constraints

- [[constraints#String hash is opaque to the kernel]] constrains *A list checker for the kernel beside the hash-set checker* and [[openspec:kernel-check#Kernel checker]].
- New: *String slicing is opaque to the kernel*. `String.drop`, `String.toNat?` and `Xsd.isStringLexical` do not reduce under `decide` or `decide +kernel` (observed on Lean 4.37.0-rc1). It constrains *Kernel-safe guards only* and [[openspec:kernel-check#Small certificates]].
- [[constraints#String toLower is opaque to decide]] keeps the `native_decide` in `Tests/Semantics/Rdf12.lean`, with the reason `string-op`.
- [[constraints#CertifyingDatalog needs Mathlib]] constrains *CertifyingDatalog on its own toolchain in CI*.
- The CertifyingDatalog `GraphProblemInput` format, at the pinned revision, constrains [[openspec:certificates#CertifyingDatalog export]].

## Risks / Trade-offs

- **Kernel time.** The kernel evaluates `rules.find?` over the full rule list for every node, and the string comparisons are byte by byte. The OWL lists have more than 140 rules. → The bounds are measured first. OWL certificates may need smaller bounds, or may be left on `native_decide`.
- **The theorem is about a literal.** `checkQueryK_sound` proves entailment for `Graph.ofList gl`. That the literal is the content of `pets.nt` is a compiled `#guard`, not a kernel fact. → Stated in the generated file and in `site/content/docs/testing.md`.
- **CI cost of Mathlib.** The `datalog` job downloads the Mathlib cache and builds CertifyingDatalog: several minutes and a few GB. → A separate job with its own cache, not blocking the other jobs.
- **Upstream changes.** A new CertifyingDatalog commit may change its input format. → The revision is pinned, and updating it is a separate pull request.
- **Guard facts make exports larger.** One fact per term per guard kind. → Corpus certificates are small, and the facts are limited to terms of the graph and of the conclusions.

## Open Questions

- Can `containerIndex?` be written so the kernel reduces it, for example by comparing the IRI with `rdf.member n` for `n` read from its last characters through `String.toList`? If so, container rules join the kernel path.
- ~~What is the exact command line of CertifyingDatalog's graph validation at the pinned revision?~~ Answered by task 5.1: at `04182ba` (Lean 4.36.0, Mathlib v4.36.0) it is `certifyingDatalog -g FILE.json`, which prints `Valid result` and exits 0, or prints the reason and exits 1; recorded in `crosscheck/datalog/run.sh`.
