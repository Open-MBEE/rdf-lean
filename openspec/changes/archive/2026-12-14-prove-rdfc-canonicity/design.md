## Context

- `LeanRDF.Canon.canonicalLabelsWith hash limit d` runs RDFC-1.0 §4.4.3 as one `do` block. Step 2 builds `quadsOf` and the list `nodes` of blank nodes. Step 3 computes `hashFirstDegree` (§4.6) for each node and groups nodes by hash in `byHash`. Step 4 issues `c14n` labels, in code-point order of the hashes, to the nodes whose hash is shared by no other node. Step 5 runs `hashNDegree` (§4.8) for the shared hashes. The result is `{ order := canonical.order }`.
- `hashNDegree` is a `partial def`. Nothing can be proven about what it returns.
- The relabeling is `swapsFor order`, a composition of swaps. `applySwaps_bijective` gives `canonicalLabels_injective` and `canonical_iso` for every order ([[decisions#RDFC-1.0 written in the core, with an isomorphism theorem]]).
- `Dataset.Iso d e` is `∃ f, Bijective f ∧ ∀ q, q ∈ d ↔ q.renameBNodes f ∈ e`. Renaming reaches blank nodes inside triple terms and graph names.
- `canonicalNQuadsWith hash d` writes the relabeled dataset as sorted lines (`nquadsSorted`). `Dataset.digest` is `sha256:` of `canonicalNQuadsWith sha256 d`.
- `Canon.sha256` is executable code tested against the NIST vectors and not proven against FIPS 180-4. The theorems here hold for every function `String → String`, so they do not depend on it.
- The blank nodes of LeanRDF's extension to triple terms ([[simplifications#Canonical labels for blank nodes in triple terms]]) are hashed by the same functions, so the theorems cover the extension as implemented.

## Goals / Non-Goals

**Goals:**
- A theorem: isomorphic datasets whose blank nodes have distinct first-degree hashes get equal canonical N-Quads, and equal digests.
- The theorem is about the code that runs, `canonicalNQuadsWith` and `Dataset.digest`, not about a separate model of the algorithm.
- The hash assumption, where one is needed, is a hypothesis of a theorem.
- A way to tell, for a given dataset, whether the theorem covers it.

**Non-Goals:**
- Canonicity when Hash N-Degree Quads runs. It needs a proof about `hashNDegree`, which is `partial`, and about the choice of path among permutations. It stays tested.
- Proving `Canon.sha256` against FIPS 180-4.
- The converse at the string level, that equal canonical N-Quads strings come from isomorphic datasets. It needs the N-Quads serialization to be injective. Isomorphism of a dataset to its canonical form is already `canonical_iso`.
- Conformance of the triple-term extension to a future W3C canonicalization for RDF 1.2.

## Decisions

### Canonicity proven where first-degree hashes are distinct

The fragment is `FirstDegreeDistinct hash d`: two different blank nodes of `d` never have the same first-degree hash. On it, `byHash` has only groups of one, step 4 issues every label, and step 5 runs over an empty list. `canonicalLabelsWith_distinct` states this as the exact result:

```lean
def datasetBNodes (d : Dataset) : List BlankNode := (d.toList.flatMap quadBNodes).eraseDups
def firstDegreeSignature (d : Dataset) (b : BlankNode) : String :=
  String.join (sortStrings ((d.toList.filter (b ∈ quadBNodes ·)).map
    (quadWith fun x => if x = b then "a" else "z")))
def firstDegreeHash (hash : HashFn) (d : Dataset) (b : BlankNode) : String :=
  hash (firstDegreeSignature d b)
def FirstDegreeDistinct (hash : HashFn) (d : Dataset) : Prop :=
  ∀ b ∈ datasetBNodes d, ∀ c ∈ datasetBNodes d,
    firstDegreeHash hash d b = firstDegreeHash hash d c → b = c

theorem canonicalLabelsWith_distinct (hash : HashFn) (limit : Nat → Nat) (d : Dataset)
    (h : FirstDegreeDistinct hash d) :
    canonicalLabelsWith hash limit d =
      .ok { order := (datasetBNodes d).mergeSort
              (fun b c => decide (firstDegreeHash hash d b ≤ firstDegreeHash hash d c)) }
```

The proof never unfolds `hashNDegree`. The canonicity theorem follows from three facts:
1. `firstDegreeSignature_iso`: for a bijection `f` with `q ∈ d ↔ q.renameBNodes f ∈ e`, `firstDegreeSignature e (f b) = firstDegreeSignature d b`. The quads that mention `f b` in `e` are the images of those that mention `b` in `d`, and `quadWith` writes `_:a` and `_:z` for both alike. Their lines are sorted, so the order of `toList` does not matter.
2. The issue order of `e` is the issue order of `d` mapped by `f`. Both are sorted by the same distinct keys.
3. `swapsFor_apply_get`: for an order without duplicates, the relabeling sends the `i`-th node to `c14n i`. So the relabeling of `e` after `f` agrees with the relabeling of `d` on the blank nodes of `d`, and the two canonical datasets have the same members.

```lean
theorem canonicalNQuadsWith_iso (hash : HashFn) {d e : Dataset} (hi : Dataset.Iso d e)
    (hd : FirstDegreeDistinct hash d) :
    canonicalNQuadsWith hash d = canonicalNQuadsWith hash e

theorem Dataset.digest_iso {d e : Dataset} (hi : Dataset.Iso d e)
    (hd : Canon.FirstDegreeDistinct Canon.sha256 d) : d.digest = e.digest
```

`firstDegreeDistinct_iso` shows that the fragment is closed under isomorphism, so it does not matter which of the two datasets is tested.

- **Alternative rejected:** prove canonicity of the whole algorithm. It needs `hashNDegree` as a total function with a termination proof under the work limit, and a proof that the chosen path is independent of the input labels across permutations and recursion. That is a research-sized proof, and every change to the N-degree code (such as [[decisions#RDFC orders of a hash group read one at a time]]) would reopen it.
- **Alternative rejected:** canonicity for a separate, idealized model of RDFC-1.0. The digest that certificates carry comes from the code, so a theorem about a model would leave the gap where it is.
- **Reason:** the fragment is decided by the code itself, and the theorem is about the function that computes digests. Motivated by [[decisions#RDFC-1.0 written in the core, with an isomorphism theorem]] and [[decisions#Digests over RDFC-1.0 canonical N-Quads]]. Constrained by [[constraints#RDFC-1.0]], whose §4.4.3 steps 2 to 4 and §4.6 the pure functions follow.

### No hash assumption on the fragment; injectivity as a hypothesis of the corollary

`canonicalNQuadsWith_iso` holds for every `hash : String → String`. A hash is a function, so equal signatures give equal hashes, and the fragment is stated by the hashes themselves. No collision resistance is used.

A hash-free statement of the fragment needs one. Distinct first-degree signatures give distinct hashes only if the hash tells them apart. The corollary takes this as an explicit hypothesis, restricted to the signatures of the input:

```lean
theorem canonicalNQuadsWith_iso_of_signatures (hash : HashFn) {d e : Dataset}
    (hi : Dataset.Iso d e)
    (hsig : ∀ b ∈ datasetBNodes d, ∀ c ∈ datasetBNodes d,
      firstDegreeSignature d b = firstDegreeSignature d c → b = c)
    (hinj : ∀ b ∈ datasetBNodes d, ∀ c ∈ datasetBNodes d,
      hash (firstDegreeSignature d b) = hash (firstDegreeSignature d c) →
        firstDegreeSignature d b = firstDegreeSignature d c) :
    canonicalNQuadsWith hash d = canonicalNQuadsWith hash e
```

- **Alternative rejected:** an `axiom` that SHA-256 is injective. It is false, since SHA-256 maps an infinite set to a finite one, and it would make the library inconsistent and break the pinned axiom lists.
- **Alternative rejected:** assume collision resistance in a computational sense. Lean has no cost model in which that statement means anything here.
- **Reason:** a hypothesis restricted to the finitely many strings of one input is true or false of that input, and for SHA-256 nobody knows a counterexample. For a concrete dataset, `FirstDegreeDistinct Canon.sha256 d` is decidable, so the main theorem applies with no hypothesis at all. Constrained by [[constraints#SHA-256 (FIPS 180-4)]] only in that the hash is whatever `Canon.sha256` computes.

### Steps 2 to 4 of RDFC as pure functions

Steps 2 to 4 move out of the `do` block into named functions over lists and `Std.HashMap`:
- `bnodeQuads d`, the blank-node-to-quads map and the node list;
- `firstDegreeHashes hash d`, the hash of each node;
- `hashGroups hash d`, the nodes by hash.

`canonicalLabelsWith` calls them and keeps step 5 as it is. Each gets a lemma that states its result through `datasetBNodes`, `firstDegreeSignature` and `firstDegreeHash`.

- **Alternative rejected:** prove the theorems about the `for` loops directly, through `forIn` invariants. Such proofs depend on how `do` notation elaborates, which changes between Lean releases.
- **Alternative rejected:** keep the loops and add a separate specification with an equality proof. It doubles the code for no gain, since the pure functions are as fast as the loops.
- **Reason:** the functions are what the proofs need, and the output is unchanged. The W3C suite and every recorded digest check that it is byte-identical. Motivated by [[decisions#Fast trusted code proven equal to its specification]]: the theorem is about the code that runs.

### The fragment as a Boolean the tools can report

`firstDegreeDistinct hash d : Bool` decides the fragment, with `firstDegreeDistinct_iff`. The W3C driver prints how many evaluation tests are in the fragment. Tests prove canonicity for concrete pairs by `native_decide` on `firstDegreeDistinct` and the main theorem.

- **Alternative rejected:** a new field in digests or envelopes saying whether canonicity is proven. It changes the envelope format, and a digest is not more or less correct for being in the fragment.
- **Reason:** readers can see how much of the suite the proof covers. The envelope format stays as it is.

## Constraints

- [[constraints#RDFC-1.0]] (W3C Recommendation, 21 May 2024, §4.4.3 steps 2 to 6, §4.5, §4.6) binds the pure functions and the order of issue. It constrains the new decisions with strength must.
- [[constraints#SHA-256 (FIPS 180-4)]] binds `Canon.sha256`, which the theorems do not depend on.
- RDF 1.1 Concepts §4 (graph isomorphism) binds `Dataset.Iso`, which is unchanged.

## Risks / Trade-offs

- **Coverage:** a dataset with two blank nodes that look alike at first degree, such as two `_:x a ex:Thing .` with no other quads, is outside the fragment. So is every dataset with a non-trivial automorphism. → The W3C count says how much the proof covers. The rest stays tested, and the simplification says so.
- **Refactoring the trusted path:** a mistake in steps 2 to 4 could change digests. → The W3C suite, the scenario tests and the recorded digests of the certificate corpus must be byte-identical before the change is accepted.
- **Proof cost:** the proofs need lemmas about `Std.HashMap` folds, `List.mergeSort` of permuted lists with distinct keys, and `eraseDups`. → They are general, and go in `LeanRDF/Canon/Label.lean` and `LeanRDF/Core/Dataset.lean` where later proofs can reuse them.
- **Toolchain:** the lemma names of `Std.HashMap` move between Lean releases. → The proofs use `getD_insert` and `mem_toList`, which `Label.lean` already uses on v4.37.0-rc1.

## Implementation notes

Choices made while implementing, within the decisions above:

- **Signatures of steps 2 to 4.** `bnodeQuads d` takes the dataset; `firstDegreeHashes hash quadsOf nodes` and `hashGroups firstDegree nodes` take the outputs of the step before, so that no step is computed twice. `firstDegreeHashes_spec` and `hashGroups_spec` are stated on `bnodeQuads d`, so they still speak of `d`. Step 4 is `uniqueByHash`, the groups of more than one node are `sharedGroups`, and step 5, unchanged, is `issueShared`.
- **Step 4 issues with `Issuer.issueFresh`.** `Issuer.issue` looks the node up in a `Lean.PersistentHashMap`, which has no lemmas in core. In step 4 every node is issued once, so the lookup always missed; `issueFresh` skips it and `order_issueFresh` gives the order. The issuer handed to step 5 is the same.
- **No array-literal pattern in step 4.** `if let #[b] := bs` became `if bs.size = 1 then bs[0]? else none`: Lean 4.37 cannot generate the equation lemmas of the literal pattern. The result is the same.
- **Where the lemmas live.** `c14n_injective` and `swapsFor_apply_get` are in `Rdfc.lean`, beside `c14n` and `swapsFor`, which `Label.lean` cannot import. `Hash.lean` now imports `Label.lean`, for `Quad.renameBNodes`, so the renaming lemmas over `quadBNodes` (`Quad.renameBNodes_congr`, `quadBNodes_renameBNodes`) are in `Hash.lean`; `Dataset.renameBNodes_congr` in `Label.lean` takes agreement on every quad. `Dataset.Iso.symm` and `Dataset.Iso.exists_of_mem` were added to `Label.lean`.
- **The Boolean decision.** `firstDegreeDistinct` decides that the first-degree hashes of `datasetBNodes d` have no duplicate. It is quadratic, which suits the W3C driver and the tests.
- **Coverage.** 33 of the 64 W3C evaluation tests are in the fragment; the driver checks that count.
- **tg.md edges.** The new decisions link to decisions, the constraint and the change only; no `tg.md/` edge points at a requirement that exists only in this change. Code annotations carry the links to the new requirements.

## Open Questions

- Is the fragment worth widening to datasets whose shared hashes are all resolved by one round of Hash Related Blank Node (§4.7), without recursion? That needs a total version of the first level of `hashNDegree`, and is left for a later change.
