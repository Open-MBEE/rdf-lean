## Why

Graph and dataset digests are `sha256:` of the RDFC-1.0 canonical N-Quads. Two parties that hold isomorphic data must compute the same digest, or a good certificate is rejected for a digest mismatch. Today only half of this is proven. `canonical_iso` proves that canonicalization never merges or invents blank nodes. That isomorphic inputs give equal outputs is tested on the W3C rdf-canon suite, not proven ([[simplifications#Canonicity is tested, not proven]]).

Most datasets in practice do not need the hard part of RDFC-1.0. When every blank node has its own first-degree hash (§4.6), the algorithm never runs Hash N-Degree Quads (§4.8): step 4 of §4.4.3 issues every canonical label in hash order, and step 5 has nothing to do. On that fragment canonicity can be proven about the code as it runs, without a proof about `hashNDegree`, which is `partial`.

This change proves it. It also shows that the hash function needs no assumption on this fragment: the first-degree hash of a blank node is computed from a serialization that is the same for its image under an isomorphism. An injectivity hypothesis on the hash appears only in a corollary that states the fragment without hashes, by first-degree signatures. It is a hypothesis of that theorem, not a Lean `axiom`.

## What Changes

- `LeanRDF.Canon`: steps 2 to 4 of `canonicalLabelsWith` become named pure functions over lists and hash maps (`bnodeQuads`, `firstDegreeHashes`, `hashGroups`, all new), proven equal to what the loop computed. The output is byte-identical: the W3C suite and every recorded digest are unchanged.
- New definitions:
  - `firstDegreeHash hash d b`, the hash §4.6 computes for `b` in `d`;
  - `firstDegreeSignature d b`, the string it hashes;
  - `FirstDegreeDistinct hash d`: distinct blank nodes of `d` have distinct first-degree hashes, with a Boolean decision `firstDegreeDistinct`.
- New theorems:
  - `canonicalLabelsWith_distinct`: on the fragment, RDFC-1.0 returns `.ok`, and its issue order is the blank nodes sorted by first-degree hash;
  - `firstDegreeHash_iso`: an isomorphism keeps first-degree hashes, for any hash function;
  - `canonicalNQuadsWith_iso`: isomorphic datasets in the fragment have equal canonical N-Quads, for any hash function;
  - `digest_iso`: the same for `Dataset.digest` and `Graph.digest`;
  - `canonicalNQuadsWith_iso_of_signatures`: the fragment stated by distinct first-degree signatures, under the explicit hypothesis that the hash is injective on the signatures of the input.
- The W3C rdf-canon driver reports how many evaluation tests are in the fragment.
- [[simplifications#Canonicity is tested, not proven]] is narrowed: canonicity is proven on the fragment, tested beyond it.

## Capabilities

### New Capabilities

None.

### Modified Capabilities

- `rdf-canonicalization`: the canonical isomorphism requirement records the proven fragment; new requirements for canonicity on the fragment, the signature corollary, and the fragment decision.

## Impact

**Roadmap:** Ontology/verification track, item V3. No dependency on other changes. `add-trust-manifest` (V4) lists the new theorems once both are in.

**Code:**
- `LeanRDF/Canon/Rdfc.lean` (steps 2 to 4 as named functions, the fragment, the theorems), `LeanRDF/Canon/Label.lean` (lemmas on `swapsFor` and on renamed datasets), `LeanRDF/Canon/Hash.lean` (serialization lemmas under renaming), `LeanRDF/Canon/Digest.lean` (`digest_iso`);
- `LeanRDF/Core/Dataset.lean` (`toList` has no duplicates; two datasets with the same members have permuted `toList`);
- tests: `Tests/Canon/Scenarios.lean`, `Tests/Canon/Canonicity.lean` (new), `Tests/Canon/W3C.lean`.

**tg.md sections touched:**
- binding decisions: [[decisions#RDFC-1.0 written in the core, with an isomorphism theorem]], [[decisions#RDFC orders of a hash group read one at a time]], [[decisions#Digests over RDFC-1.0 canonical N-Quads]], [[decisions#Fast trusted code proven equal to its specification]];
- binding constraints: [[constraints#RDFC-1.0]], [[constraints#SHA-256 (FIPS 180-4)]];
- simplifications: [[simplifications#Canonicity is tested, not proven]] is narrowed; [[simplifications#Canonical labels for blank nodes in triple terms]] is unchanged, and the theorems cover the extension as implemented;
- new decisions: *Canonicity proven where first-degree hashes are distinct*, *No hash assumption on the fragment; injectivity as a hypothesis of the corollary*, *Steps 2 to 4 of RDFC as pure functions*, *The fragment as a Boolean the tools can report*.

**Requirements:**
- added: `rdf-canonicalization#Canonicity for distinct first-degree hashes`, `#Canonicity from distinct first-degree signatures`, `#Canonicity fragment decision`;
- modified: [[openspec:rdf-canonicalization#Canonical isomorphism]], [[openspec:rdf-canonicalization#RDFC-1.0 conformance]];
- depends on: [[openspec:rdf-canonicalization#Canonical labeling]], [[openspec:rdf-canonicalization#Graph digests]], [[openspec:rdf-canonicalization#Triple terms in canonicalization]].
