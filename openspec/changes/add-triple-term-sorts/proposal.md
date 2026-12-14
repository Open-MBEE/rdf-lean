## Why

A countermodel presentation gives every triple term one sort, `tripleSort` ([[simplifications#All triple terms share one sort]]). Two triple terms are then in the same classes and relations, so a countermodel cannot tell two propositions apart. On the W3C RDF 1.2 semantics suite, three of the four negative tests are reported unknown for this reason:
- `triple-terms-no-spurious`: `:a1 :p1 <<( :a :b :c )>>` does not entail `:a1 :p1 <<( :a :b :d )>>`;
- `bnodes-in-triple-term-subject-and-object-fail`: it does not entail `:a1 :p1 <<( _:x :b _:x )>>`;
- `constrained-bnodes-in-triple-term-fail`: `test004a` does not entail `:a1 :p1 <<( _:x :b :c )>> . _:x :label "C" .`

In each case the canonical candidate makes the query true, because the query's triple term lands in the one triple sort that the data's triple term occupies.

`IT` is the free constructor `tt` on the carrier `CDom`, so it is already injective. Only the *sort* of a triple term is coarse. This change keys the sort of a triple term by the sorts of its three components, with a default sort for keys that are not listed. Truth still depends only on sorts, so the model checker stays a finite check.

## What Changes

- `Presentation` gains `tripleSorts : List ((Nat × Nat × Nat) × Nat)`, a table from component-sort keys to sorts of kind `triple`. The existing field `tripleSort` becomes the *default* triple sort, for every key not in the table.
- `Presentation.sortOf (.tt x y z)` becomes `P.ttSort (P.sortOf x) (P.sortOf y) (P.sortOf z)` (new `ttSort`: the table entry for the key, or the default). `sden` computes the sort of a triple term from the sorts of its components in the same way.
- Well-formedness requires that every table entry has a key in range, a sort of kind `triple` that is a resource, and no key listed twice. `TripleOK` covers every triple sort.
- The sort-level proposition condition is checked for every triple sort, not only the default.
- The countermodel JSON gains an optional `tripleSorts` member. A countermodel without it reads as an empty table, so every recorded countermodel stays valid and gets the same verdict.
- `Canonical.build` gives each distinct key of a closure triple term its own triple sort. The representative triple term `repTriple` keeps the default sort.
- The suite runner records all four negative tests of the W3C RDF 1.2 semantics suite as refuted.
- No soundness theorem changes its statement. `checkCountermodel_sound_simple`, `_rdf`, `_rdfs` and `checkCountermodel_consistent` are re-proven over the new `sortOf`.

## Capabilities

### New Capabilities

None.

### Modified Capabilities

- `countermodels`: presentations with a triple-sort table, the lifting of conditions over triple terms through it, the JSON form, the finder, and the conformance counts of the negative tests.

## Impact

**Roadmap:** Ontology/verification track, item O5. Archive after `tighten-lexical-checks` (O6), which comes first in the track order O6 → O5 → V1 → O1. The two changes modify different `countermodels` requirements (O6 only `Presentation interpretations`, which this change leaves alone), so neither delta restates the other's; this change's proofs build on O6's presentation, in which an ill-typed `xsd:string` has sort 0. `add-d-entailment` (O1) also modifies `countermodels#Model presentations` and `#Negative entailment conformance` (new literal kinds, the datatype tests); O1 comes after this change in the track order and writes its delta against it. `add-rdfs-decision-procedure` (V1) is archived after this change: both edit `Canonical.build`, and V1 proves lemmas about `build` as this change leaves it (`docs/ROADMAP.md` §8, *Shared surfaces*).

**Code:**
- `LeanRDF/Model/Presentation.lean` (`tripleSorts`, `ttSort`, `sortOf`, `TripleOK`, a new `TripleSortsOK`), `LeanRDF/Model/Interp.lean` (`sden`, `holds_iff`), `LeanRDF/Model/Index.lean` (`sdenX`, the index of the table, `sdenX_eq`), `LeanRDF/Model/Lift.lean` (`RDFSSorts.proposition`), `LeanRDF/Model/Check.lean` (proofs only), `LeanRDF/Model/Canonical.lean` (`build`), `LeanRDF/Model/Json.lean`;
- `Tests/Model/Countermodels.lean`, `elpi/BridgeTests/Countermodel.lean`;
- `site/content/docs/countermodels.md`.

**tg.md sections touched:**
- binding decisions: [[decisions#Countermodels as finite presentations]], [[decisions#Sort-level conditions with lifting lemmas]], [[decisions#Exhaustive sort search for the query]], [[decisions#Canonical presentation from the closure]], [[decisions#IT is part of SimpleInterp from the first change]], [[decisions#Elpi finds, Lean checks]], [[decisions#Fast trusted code proven equal to its specification]];
- binding constraints: [[constraints#Triple-term denotation]], [[constraints#RDF 1.2 RDFS conditions]], [[constraints#W3C negative entailment tests]];
- new decisions: *Triple-term sorts keyed by component sorts*, *A default triple sort for unlisted keys*;
- removed simplification: [[simplifications#All triple terms share one sort]], closed by this change.

**Requirements:**
- added: `countermodels#Triple-term sort table`;
- modified: [[openspec:countermodels#Model presentations]], [[openspec:countermodels#Lifting lemmas]], [[openspec:countermodels#Countermodel format]], [[openspec:countermodels#Countermodel finder]], [[openspec:countermodels#Negative entailment conformance]];
- depends on: [[openspec:countermodels#Countermodel soundness]] (statements unchanged), [[openspec:rdf-semantics#Simple interpretations]].
