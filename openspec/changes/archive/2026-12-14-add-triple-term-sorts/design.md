## Context

- A `Presentation` (`LeanRDF/Model/Presentation.lean`) is a finite description of an infinite interpretation over the free carrier `CDom := base i | lit l | tt x y z`. `Presentation.interp` sets `IT := .tt`, so `IT_inj` holds by constructor injectivity ([[decisions#Countermodels as finite presentations]]).
- Every element has a sort. Today `sortOf (.tt _ _ _) = P.tripleSort` for every triple term. `sden` mirrors it: a triple term whose components denote into `IR × IP × IR` gets `some P.tripleSort`.
- `holds_iff` and `sHolds_congr` make truth depend only on sorts. `not_satisfies_q` turns the enumeration of resource sorts for the query's blank nodes into `¬ I.Satisfies q` ([[decisions#Exhaustive sort search for the query]]).
- `RDFSSorts.proposition` checks one fact, `P.E (P.sI rdf.type) P.tripleSort (P.sI rdfs.Proposition)`, and `isRDFS_of` lifts it to every `IT x y z`.
- The checker decides conditions through hash indexes (`LeanRDF/Model/Index.lean`), proven equal to the list definitions by `countermodelFailure_eq_spec` ([[decisions#Fast trusted code proven equal to its specification]]).
- `Canonical.build` gives each IRI, blank node and literal of the closure its own sort, and all triple terms `sTriple` ([[decisions#Canonical presentation from the closure]]).
- On the W3C suite, `runRefutations` in `elpi/BridgeTests/Countermodel.lean` records `triple-term-not-asserted` as refuted and the other three negative tests as unknown, each because "the query holds under the assignment …".

## Goals / Non-Goals

**Goals:**
- A countermodel can put two triple terms with different component sorts in different classes and relations.
- The model checker stays a finite, decidable check, and its soundness theorems keep their statements.
- Every recorded countermodel stays valid.
- The three unknown negative tests of the W3C RDF 1.2 semantics suite are refuted.

**Non-Goals:**
- Separating two triple terms whose components have the same sorts. The finder gives every closure atom its own sort, so this does not arise for closure terms. A hand-written presentation that needs it can split the component sorts.
- OWL countermodels. None exist yet; `complete-owl-conditions` (O3) is their base.
- A completeness theorem for the finder. That is `add-rdfs-decision-procedure` (V1).

## Decisions

### Triple-term sorts keyed by component sorts

`Presentation.tripleSorts : List ((Nat × Nat × Nat) × Nat)` maps a key `(a, b, c)` of component sorts to a sort. The new `ttSort a b c` is `(P.tripleSorts.lookup (a, b, c)).getD P.tripleSort`, and `sortOf (.tt x y z) = P.ttSort (P.sortOf x) (P.sortOf y) (P.sortOf z)`. `sden` uses `ttSort` on the component sorts where it now returns `P.tripleSort`. The new lemma `sortOf_tt` states the equation, and `holds_iff`, `sden_some` and `sHolds_congr` keep their statements.

- **Alternative rejected:** a sort per triple term, keyed by the term itself. The carrier has infinitely many triple terms, and the query's blank nodes range over sorts, not terms, so the query search would no longer be finite.
- **Alternative rejected:** a finite quotient of `CDom` as carrier, with `IT` defined on classes. `IT` would no longer be a free constructor, and `IT_inj` would need a proof per presentation.
- **Reason:** `IT` stays `.tt`, so injectivity is untouched, and the sort of a triple term is still a function of sorts, so truth still factors through `sortOf`. Motivated by [[constraints#Triple-term denotation]] and [[decisions#Countermodels as finite presentations]]; amends [[decisions#Sort-level conditions with lifting lemmas]].

### A default triple sort for unlisted keys

The existing field `tripleSort` stays, with a new meaning: the sort of every triple term whose key is not in the table. `Canonical.build` never lists the key of the representative triple term `repTriple`, so the default sort carries the facts that all unlisted triple terms need, as the other default sorts do for unlisted IRIs and literals.

- **Alternative rejected:** a required entry for every key over the sorts. That is `n³` entries for `n` sorts.
- **Reason:** the default keeps the JSON form backward compatible. A countermodel without `tripleSorts` has an empty table and means exactly what it meant before. Motivated by [[decisions#Canonical presentation from the closure]].

### Conditions over triple terms are checked on every triple sort

`TripleOK` becomes: the default and every table sort have kind `triple` and are resources. The new `TripleSortsOK` requires every key component to be below `n` and no key to be listed twice. `RDFSSorts.proposition` becomes `∀ k ∈ P.tripleSortList, P.E (P.sI rdf.type) k (P.sI rdfs.Proposition)`, where `tripleSortList = P.tripleSort :: P.tripleSorts.map (·.2)`. The lifting lemma `isRDFS_of` uses `sortOf_tt` and the new `ttSort_mem : P.ttSort a b c ∈ P.tripleSortList`.

- **Alternative rejected:** check the proposition condition only on keys `(a, b, c)` with `IR a`, `IP b` and `IR c`. That is the exact domain of the condition, but it costs `n³` checks, and checking every triple sort only rejects more.
- **Reason:** like the other sort-level conditions, checking all sorts rather than the inhabited ones needs no inhabitation proof. Motivated by [[constraints#RDF 1.2 RDFS conditions]] and [[decisions#Sort-level conditions with lifting lemmas]].

### The finder keys closure triple terms

`Canonical.build` assigns, for each triple term of the closure (at any depth) whose key is not yet listed, a fresh sort of kind `triple`, and records the key. The positions inside triple terms still set the IR and IP flags. The finder is untrusted ([[decisions#Elpi finds, Lean checks]]): a wrong table can only make the checker reject.

## Constraints

- RDF 1.2 Semantics §5 binds `IT`: injective from `IR × IP × IR` into `IR` ([[constraints#Triple-term denotation]]). It constrains `countermodels#Triple-term sort table` (must).
- RDF 1.2 Semantics §9 binds the proposition condition ([[constraints#RDF 1.2 RDFS conditions]]). It constrains `countermodels#Lifting lemmas` (must).
- The W3C RDF 1.2 semantics suite binds the finder and the checker together: no positive test may be refuted ([[constraints#W3C negative entailment tests]]). It constrains `countermodels#Negative entailment conformance` (must).

## Risks / Trade-offs

- **Larger presentations.** One triple sort per closure triple term adds one sort per term to the RDF and RDFS checks, which quantify over all sorts. → Closure triple terms are few in practice. The suite and the demo examples are timed in the test driver before and after.
- **Query search cost is unchanged.** The search still enumerates resource sorts for the query's blank nodes. Triple sorts are resources, so `irSorts` grows by the number of table entries. → The step budget bounds it, as before.
- **A wrong REFUTED is still impossible.** The soundness theorems are re-proven over the new `sortOf`; the risk is only a proof that takes longer than planned, not a weaker theorem.
- **Conflict with O1.** `add-datatype-countermodels` (O1c) adds literal kinds to the same structures. → Whichever change is archived second rebases its `countermodels` delta; the two touch different fields.

## Open Questions

- Should `leanrdf-check` print the triple-sort table in its human-readable REFUTED output? The JSON form carries it either way.
