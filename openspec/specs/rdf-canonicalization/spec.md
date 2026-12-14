# rdf-canonicalization Specification

## Purpose
TBD - created by archiving change add-certificate-envelope. Update Purpose after archive.

## Requirements

### Requirement: Canonical labeling
`canonicalLabels` SHALL implement the RDFC-1.0 algorithm (W3C Recommendation, 2024) over a dataset:
- first-degree hashes;
- the N-degree hash for shared first-degree hashes;
- the canonical issuer assigning `c14n0`, `c14n1`, … in the order RDFC-1.0 prescribes;
- SHA-256 as the hash.

It SHALL fail with an error, not loop, when the work limit on N-degree hashing is exceeded, as RDFC-1.0 §4.4 permits.

#### Scenario: Two isomorphic graphs get the same labels
- **WHEN** a graph and a copy with every blank-node label renamed are canonicalized
- **THEN** both give the same canonical N-Quads

#### Scenario: Poison graphs are refused
- **WHEN** a dataset that needs more N-degree hash calls than the work limit is canonicalized
- **THEN** canonicalization returns an error naming the limit

### Requirement: Canonical N-Quads
`canonicalNQuads` SHALL write the dataset with canonical blank-node labels, one quad per line in canonical N-Quads form, in code-point order of the lines, each line ending in a line feed.

#### Scenario: Output is sorted canonical N-Quads
- **WHEN** a three-quad dataset with two blank nodes is canonicalized
- **THEN** the output is three canonical N-Quads lines in code-point order using `_:c14n0` and `_:c14n1`

### Requirement: Canonical isomorphism
`canonicalLabels_injective` SHALL prove that the canonical labeling is injective on the blank nodes of its input. `canonical_iso` SHALL prove that relabeling the input by it gives a dataset isomorphic to the input. Both SHALL use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. That isomorphic inputs give equal outputs SHALL be proven where first-degree hashes are distinct, and tested beyond, as recorded in a simplification.

#### Scenario: Isomorphism theorems are axiom-clean
- **WHEN** the axioms of `canonicalLabels_injective` and `canonical_iso` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: Canonicity beyond the fragment is tested
- **WHEN** two relabeled and reordered copies of a W3C test dataset that is outside the fragment are canonicalized
- **THEN** both give the expected canonical N-Quads of the suite

### Requirement: Triple terms in canonicalization
For a blank node that occurs inside a triple term, the hash-related quads SHALL be the quads in which it occurs at any depth. The serialization of such a quad for hashing SHALL replace the reference blank node by `_:a` and every other blank node by `_:z` at every depth.

#### Scenario: A blank node only inside a triple term is labeled
- **WHEN** `ex:r rdf:reifies <<( _:x ex:p ex:o )>> .` and the same triple with `_:y` are canonicalized
- **THEN** both give `<<( _:c14n0 <http://example.org/p> <http://example.org/o> )>>` in their output

### Requirement: Graph digests
`Graph.digest` and `Dataset.digest` SHALL return `sha256:` followed by the lower-case hexadecimal SHA-256 of the canonical N-Quads, with a graph treated as a dataset with only a default graph.

#### Scenario: Digests ignore blank-node labels and order
- **WHEN** a graph is read from two files that differ in triple order and blank-node labels
- **THEN** both give the same digest, and adding one triple changes it

### Requirement: RDFC-1.0 conformance
The W3C rdf-canon test suite SHALL be vendored. Every evaluation test SHALL produce the expected canonical N-Quads, and every negative test SHALL produce an error. The driver SHALL print how many evaluation tests have distinct first-degree hashes, for which canonicity is proven.

#### Scenario: The W3C rdf-canon suite passes
- **WHEN** the core test driver runs the vendored suite
- **THEN** all evaluation and negative tests pass, and the count is printed

#### Scenario: The proven fragment is counted
- **WHEN** the core test driver runs the vendored suite
- **THEN** it prints the number of evaluation tests for which `firstDegreeDistinct sha256` holds, and that number equals the recorded one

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
