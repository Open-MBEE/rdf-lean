## MODIFIED Requirements

### Requirement: Canonical isomorphism
`canonicalLabels_injective` SHALL prove that the canonical labeling is injective on the blank nodes of its input. `canonical_iso` SHALL prove that relabeling the input by it gives a dataset isomorphic to the input. Both SHALL use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. That isomorphic inputs give equal outputs SHALL be proven where first-degree hashes are distinct, and tested beyond, as recorded in a simplification.

#### Scenario: Isomorphism theorems are axiom-clean
- **WHEN** the axioms of `canonicalLabels_injective` and `canonical_iso` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: Canonicity beyond the fragment is tested
- **WHEN** two relabeled and reordered copies of a W3C test dataset that is outside the fragment are canonicalized
- **THEN** both give the expected canonical N-Quads of the suite

### Requirement: RDFC-1.0 conformance
The W3C rdf-canon test suite SHALL be vendored. Every evaluation test SHALL produce the expected canonical N-Quads, and every negative test SHALL produce an error. The driver SHALL print how many evaluation tests have distinct first-degree hashes, for which canonicity is proven.

#### Scenario: The W3C rdf-canon suite passes
- **WHEN** the core test driver runs the vendored suite
- **THEN** all evaluation and negative tests pass, and the count is printed

#### Scenario: The proven fragment is counted
- **WHEN** the core test driver runs the vendored suite
- **THEN** it prints the number of evaluation tests for which `firstDegreeDistinct sha256` holds, and that number equals the recorded one

## ADDED Requirements

### Requirement: Canonicity for distinct first-degree hashes
`canonicalNQuadsWith_iso` SHALL prove, for every hash function `hash`, that `Dataset.Iso d e` and `FirstDegreeDistinct hash d` imply `canonicalNQuadsWith hash d = canonicalNQuadsWith hash e`. `Dataset.digest_iso` and `Graph.digest_iso` SHALL give equal digests for SHA-256. The theorems SHALL assume nothing about the hash and use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

#### Scenario: No N-degree hashing in the fragment
- **WHEN** `canonicalLabelsWith_distinct` is applied to a dataset with distinct first-degree hashes
- **THEN** it gives `.ok` with the blank nodes in code-point order of their first-degree hashes, for every work limit

#### Scenario: Isomorphic copies get equal digests by proof
- **WHEN** a Lean test relabels and reorders a dataset with three blank nodes of distinct first-degree hashes, and applies `Dataset.digest_iso` with `firstDegreeDistinct sha256` decided by `native_decide`
- **THEN** a theorem states that the two digests are equal

#### Scenario: Canonicity theorems are axiom-clean
- **WHEN** the axioms of `canonicalLabelsWith_distinct`, `firstDegreeSignature_iso`, `firstDegreeDistinct_iso`, `canonicalNQuadsWith_iso`, `Dataset.digest_iso` and `Graph.digest_iso` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: Triple-term blank nodes are covered
- **WHEN** `ex:r rdf:reifies <<( _:x ex:p ex:o )>> . ex:s rdf:reifies <<( _:y ex:q ex:o )>> .` and a copy with `_:x` and `_:y` renamed are canonicalized
- **THEN** `firstDegreeDistinct sha256` holds for both and `canonicalNQuadsWith_iso` applies

### Requirement: Canonicity from distinct first-degree signatures
`canonicalNQuadsWith_iso_of_signatures` SHALL prove the canonicity of `canonicalNQuadsWith hash` for isomorphic datasets whose blank nodes have pairwise distinct first-degree signatures, under the explicit hypothesis that `hash` is injective on the signatures of the input. No Lean `axiom` SHALL state that SHA-256 or any hash is injective.

#### Scenario: Injectivity is a hypothesis
- **WHEN** the statement of `canonicalNQuadsWith_iso_of_signatures` is printed
- **THEN** hash injectivity on the input's signatures appears as a hypothesis, and its axioms are among `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: Equal signatures leave the fragment
- **WHEN** a dataset holds only `_:x a ex:Thing .` and `_:y a ex:Thing .`
- **THEN** `_:x` and `_:y` have the same first-degree signature, and neither canonicity theorem applies

### Requirement: Canonicity fragment decision
`firstDegreeDistinct hash d` SHALL decide `FirstDegreeDistinct hash d`, with `firstDegreeDistinct_iff` as its proof. `firstDegreeDistinct_iso` SHALL prove that the fragment is closed under dataset isomorphism. Steps 2 to 4 of RDFC-1.0 SHALL be computed by named pure functions whose output is byte-identical to the previous loop.

#### Scenario: The decision is exact
- **WHEN** `firstDegreeDistinct sha256` is computed for the two scenario datasets above
- **THEN** it is `true` for the three-node dataset and `false` for the two `ex:Thing` nodes

#### Scenario: Digests are unchanged by the refactor
- **WHEN** the W3C suite, the scenario tests and the certificate corpus are run after steps 2 to 4 become pure functions
- **THEN** every canonical output and every recorded digest is byte-identical to before
