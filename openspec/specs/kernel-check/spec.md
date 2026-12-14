# kernel-check Specification

## Purpose

A checker over lists of triples that `decide +kernel` evaluates, proven to accept only what the compiled checker accepts, so small certificates are proven without trusting the compiler; every remaining `native_decide` states its reason.

## Requirements

### Requirement: Kernel checker
`LeanRDF.Cert.Kernel` SHALL define `checkK rules gl c t` and `checkQueryK rules gl ql c`, returning `Bool`, over graphs and queries given as `List Triple`. They SHALL use no hash set, hash map or string hash, and SHALL reject a node whose rule has a guard that is not kernel-safe. Kernel-safe guards SHALL be `stringLiteral`, `langLiteral` and `dirLangLiteral`.

#### Scenario: The kernel accepts a small certificate
- **WHEN** the five-node certificate of `Tests/Cert/Check.lean` (rdfs11 then rdfs9) is checked with `checkQueryK rdfsRules` on its literal graph and the query `_:who rdf:type ex:C`
- **THEN** `decide +kernel` proves that the result is `true`

#### Scenario: A container guard is not kernel-safe
- **WHEN** a certificate uses a rule with a `containerMembership` guard
- **THEN** `checkQueryK` returns `false`, and the compiled `checkQuery` still accepts it

### Requirement: Kernel checker refines the checker
`checkK_ok` SHALL prove `checkK rules gl c t = true → check rules (Graph.ofList gl) c = .ok t`. `checkQueryK_ok` SHALL prove `checkQueryK rules gl ql c = true → checkQuery rules (Graph.ofList gl) (Graph.ofList ql) c = .ok ()`. `checkClashK_ok` SHALL prove `checkClashK rules clashes gl c = true → checkClash rules clashes (Graph.ofList gl) c = .ok ()`. All three SHALL hold for every rule list.

#### Scenario: Refinement theorems are axiom-clean
- **WHEN** the axioms of `checkK_ok`, `checkQueryK_ok` and `checkClashK_ok` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: Kernel and compiled checkers agree on the corpus
- **WHEN** every query certificate of `check/CheckTests/data/` whose rules are kernel-safe is run through `checkQueryK` and `checkQuery`
- **THEN** both accept or both reject each one

### Requirement: Kernel checker soundness
`checkK_sound`, `checkQueryK_sound`, `checkQueryK_sound_rdf` and `checkQueryK_sound_simple` SHALL give `Derives`, RDFS, RDF and simple entailment of `Graph.ofList ql` by `Graph.ofList gl` from an accepted kernel check. `checkRegimeK_sound` SHALL give `r.Entails` for every regime of `leanrdf-check`. They SHALL use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

#### Scenario: A kernel proof of RDFS entailment
- **WHEN** `g_entails_q` of `Tests/Cert/Check.lean` is proven with `checkQueryK_sound (by decide +kernel)`
- **THEN** its printed axioms are among `propext`, `Classical.choice` and `Quot.sound`, with no `native_decide` axiom

#### Scenario: Kernel soundness theorems are axiom-clean
- **WHEN** the axioms of `checkK_sound`, `checkQueryK_sound`, `checkQueryK_sound_rdf`, `checkQueryK_sound_simple` and `checkRegimeK_sound` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: The existing theorems are unchanged
- **WHEN** the change is applied
- **THEN** the statements and pinned axioms of `check_sound`, `checkQuery_sound`, `checkQuery_sound_rdf`, `checkQuery_sound_simple` and `checkRegime_sound` are unchanged

### Requirement: Small certificates
`Certificate.isSmallK rules gl ql c` SHALL hold exactly when the data has at most 64 triples, the query at most 8, the certificate at most 32 nodes, and every node's rule other than `fact` is in `rules` and has only kernel-safe guards. The bounds SHALL be the ones fixed by the kernel-time measurement, and each kernel test of a small certificate SHALL check in under 10 seconds on CI.

#### Scenario: A certificate over the bounds is not small
- **WHEN** a certificate has 33 nodes
- **THEN** `isSmallK` is `false`, and `--emit-lean` writes no kernel theorem for it

#### Scenario: Kernel time on the largest small certificate
- **WHEN** a generated `rdfs11` chain certificate at the bounds is checked by `decide +kernel`
- **THEN** the test builds in under 10 seconds on CI

### Requirement: Kernel proofs in tests
Every test theorem that obtains an entailment or `Derives` from a small certificate over literal data SHALL use the kernel path, not `native_decide`. This SHALL cover the certificate theorems of `Tests/Cert/Check.lean` and `Tests/Entailment/Propositions.lean`, and those of `owl/OwlTests/` whose rules are kernel-safe and within the bounds, clash certificates included (through `checkClashK_ok`).

#### Scenario: Proposition certificates are kernel-checked
- **WHEN** `reified_is_proposition`, `nested_is_proposition`, `rdfs14_query` and `rdfs14a_empty` are built
- **THEN** none of them depends on a `native_decide` axiom

### Requirement: Reasons for native_decide
Each remaining `native_decide` in a test file SHALL be preceded by a comment `-- native: <reason>`, with a reason among `hash-index`, `parsed-data`, `guard`, `string-op` and `size`. No `native_decide` SHALL appear in library code. `scripts/native_decide.py` SHALL check both, and the `core` CI job SHALL run it.

#### Scenario: An unexplained native_decide fails CI
- **WHEN** a test adds `by native_decide` without a `-- native:` comment
- **THEN** `scripts/native_decide.py` exits non-zero and names the file and line

#### Scenario: The countermodel proofs keep native_decide with a reason
- **WHEN** `scripts/native_decide.py` reads `Tests/Model/Countermodels.lean`
- **THEN** each of its four `native_decide` uses has the reason `hash-index`

### Requirement: Kernel replay of recorded certificates
`leanrdf-check --emit-lean OUT.lean` SHALL write, for an accepted small certificate, the data, query and certificate as Lean literals, a theorem proven by `checkRegimeK_sound (by decide +kernel)`, and a `#guard` that the literals have the triples of the input files. `check/CheckTests/Kernel/` SHALL hold one such file per small accepted query certificate of the corpus, and the `check` CI job SHALL fail when regenerating them changes a file.

#### Scenario: The pet certificate is replayed in the kernel
- **WHEN** `check/CheckTests/Kernel/` is built
- **THEN** it contains a theorem that `pets.nt` as a literal RDFS-entails `query-mammal-owner.nt` as a literal, with no `native_decide` axiom

#### Scenario: A stale replay file fails CI
- **WHEN** a corpus certificate changes and `scripts/emit-kernel.sh` is not rerun
- **THEN** the `check` job reports the generated file that differs
