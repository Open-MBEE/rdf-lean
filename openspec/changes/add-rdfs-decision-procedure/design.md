## Context

- `checkQuery rules g q c` with `checkQuery_sound`, `checkQuery_sound_rdf` and `checkQuery_sound_simple` proves entailment from an accepted certificate. `checkCountermodel r g q P budget` with `checkCountermodel_sound_rdfs`, `_rdf` and `_simple` proves non-entailment from an accepted `Presentation`. `checkClash RDFS.rdfsRules rdfsClashRules g c` with `checkClash_sound_rdfs` proves that `g` has no RDFS model. This change is written against the library as `tighten-lexical-checks` (O6) and `add-triple-term-sorts` (O5) leave it, and is archived after both. After O6, `checkClash_sound_rdfs` has no `IsWellTyped` conjunct, and every `DInterp` gives a value to exactly the well-typed `xsd:string` literals (`strVal_lex`, `strVal_lex_some`). After O5, a presentation keys the sort of a triple term by the sorts of its components. There is no clash theorem for the RDF regime: `dClashString_sound` is stated under `RDFSClashCore` only.
- The rule lists are `RDFS.simpleRules` (empty), `RDFS.rdfRules` and `RDFS.rdfsRules`. Every rule is range-restricted. Heads hold only body terms and rule constants, and `Grdfs14-in-*` take subterms. So the closure of a finite graph is a set of triples over a finite universe: the subterms of the graph and of the rule constants.
- Saturation exists only in `leanrdf-elpi`: the rounds of [[decisions#Lean-driven rounds over interned terms]] and the Lean pair closure of [[decisions#Transitive rules in Lean past a threshold]]. Both are untrusted and unproven, and the package requires lean-elpi. The countermodel finder (`findCountermodel`) adds `Canonical.repTriples q` to the data, saturates in Elpi, and calls `Canonical.build`.
- `Canonical.build`, after O5, gives every IRI, blank node and literal value of the closure a sort of its own, and every distinct component-sort key of a closure triple term a triple sort of its own. It adds default sorts for unlisted IRIs (sort 0, also the sort of `repIri`), unlisted `rdf:_n` (the sort of `repCmp`), the four literal kinds and unlisted triple-term keys (the sort of `repTriple`). After O6 an ill-typed `xsd:string` gets sort 0. It is an `Id.run do` block over hash maps.
- `checkCountermodel` checks `WellFormed`, `RDFSorts` (rdf and rdfs), `RDFSSorts` (rdfs), `DataHolds g` and `QueryFails q`. `QueryFails` enumerates every assignment of resource sorts to the query's blank nodes, `irSorts.length ^ bnodes` of them, and fails over `budget`.
- RDFS completeness of rule calculi is delicate. As ter Horst observed (J. Web Semantics 3, 2005), the RDFS rules need generalized RDF and the axiomatic triples of the `rdf:_n` of both graphs. LeanRDF's rules are generalized. Its other simplifications ([[simplifications#Container axioms only for occurring rdf:_n]], [[simplifications#Datatype rules see asserted positions only]]) each lose completeness somewhere.

## Goals / Non-Goals

**Goals:**
- A total function that decides simple, RDF and RDFS entailment on a stated fragment, and runs on every input.
- Every outcome other than UNKNOWN carries evidence that the existing checkers accept. Their theorems give its meaning, and their statements do not change.
- A completeness theorem with a fragment that is decidable, named condition by condition, and traced to the simplification or model feature that needs it.
- No Elpi in the package, and no search in `leanrdf-check`.

**Non-Goals:**
- OWL 2 RL and EL. Their countermodels need the full OWL conditions (`complete-owl-conditions`, O3) and list rules (`add-list-rule-expansion`, O2).
- Closing the simplifications themselves: container axioms for every `rdf:_n`, GrdfD1 at every position, triple-term sorts (`add-triple-term-sorts`, O5), datatypes beyond three (`add-d-entailment`, O1). Each is a fragment condition here.
- New rules in `rdfsRules`. The rule digest of every recorded certificate would change.
- Speed comparable to the Elpi engine. The Lean saturation is for the decision procedure and its proofs. The demo and the finders keep Elpi.

## Decisions

### A decision procedure that only produces checked evidence

`decideEntailment r g q : Outcome` for `r : Model.CRegime`. `Outcome` (new) is `inconsistent (c : Certificate) | proven (c : Certificate) | refuted (P : Presentation) | unknown (reason : String)`. It runs:
1. `C_g := saturate (rulesOf r) g`;
2. for `rdf` and `rdfs`, a clash instance of `dClashString` in `C_g`, which gives `inconsistent` with the certificate `certifyClash`, checked by `checkClash (rulesOf r) rdfsClashRules`;
3. an instance of `q` in `C_g` (`findInstance`), which gives `proven` with the certificate `certifyQuery`;
4. `C_m := saturate (rulesOf r) (g ∪ seeds r q)` and `P := cand C_m`, which gives `refuted P`; when the checker rejects `cand C_m`, `Canonical.build C_m` is tried next, within the same budget;
5. after each of steps 2 to 4, the existing checker runs on the evidence. If the checker rejects, the procedure goes on, and in the end returns `unknown` with the checker's reason.

`rulesOf` and `Entails` (new) map `simple`, `rdf` and `rdfs` to the three rule lists and to `SimpleEntails`, `RDFEntails` and `RDFSEntails`. The soundness theorems are corollaries of the checkers' theorems:

```lean
theorem decideEntailment_proven (h : decideEntailment r g q = .proven c) : Entails r g q
theorem decideEntailment_refuted (h : decideEntailment r g q = .refuted P) : ¬ Entails r g q
theorem decideEntailment_inconsistent (h : decideEntailment r g q = .inconsistent c) :
    r ≠ .simple ∧ ¬ ∃ I : DInterp, IsRegimeInterp r I ∧ I.Satisfies g
theorem decideEntailment_inconsistent_entails
    (h : decideEntailment r g q = .inconsistent c) : Entails r g q
```

`IsRegimeInterp` (new) maps `rdf` to `DInterp.IsRDF` and `rdfs` to `DInterp.IsRDFS`. The `rdfs` case is `checkClash_sound_rdfs` as O6 states it. The `rdf` case needs a clash theorem the library does not have, so this change adds three things in `LeanRDFDecide/Clash.lean`, all new: `RDFClashCore I := RDFCore I ∧ I.WellTypedStrings`, `dClashString_sound_rdf : dClashString.SoundIn RDFClashCore` (the proof of `dClashString_sound` reads only the second conjunct), and

```lean
theorem checkClash_sound_rdf {g : Graph} {c : Certificate}
    (h : checkClash RDFS.rdfRules rdfsClashRules g c = .ok ()) :
    ¬ ∃ I : DInterp, I.IsRDF ∧ I.Satisfies g
```

through `checkClash_unsat`, `rdfRules_sound`, `DInterp.IsRDF.toRDFCore` and O6's `DInterp.isWellTyped`. Without the RDF step, a graph with an ill-typed string would have no RDF model (after O6), so it RDF-entails every query, while its candidate presentation fails `DataHolds`: the outcome would be UNKNOWN inside the fragment, and the completeness theorems would be false for `rdf`. The theorems could move to `LeanRDF/Cert/Clash.lean` in a later change to `inconsistency`.

- **Alternative rejected:** a decider that returns a Boolean with a proof that it agrees with entailment. Its trust would rest on the whole proof of the procedure, and its answers could not be checked by `leanrdf-check` or by anyone else.
- **Reason:** the trusted base does not grow. A bug in the saturation, the instance search or the model construction shows up as UNKNOWN, never as a wrong verdict. Motivated by [[decisions#Elpi finds, Lean checks]], [[decisions#One verdict vocabulary for every tool]] and [[decisions#Regimes as a closed inductive with a soundness theorem]]. INCONSISTENT comes first, as in [[decisions#Inconsistency is checked before entailment]], for every regime that has a clash rule.

### Completeness relative to a decidable fragment

`Fragment r g q` (new) is a conjunction of eleven conditions. Each is decidable, and `fragment? r g q : Bool` decides it with `fragment?_iff`. D9 reads `C_g`, and D8 and D11 read `C_m` too; the procedure computes both anyway.

| | Condition | Regimes | Why it is needed |
|---|---|---|---|
| D1 | every triple of `q` is well-formed | simple | `checkQuery_sound_simple` needs it |
| D2 | no triple term occurs in `g` or `q` | all | GrdfD1 and rdfs4 do not reach inside triple terms ([[simplifications#Datatype rules see asserted positions only]]); `build_queryFails` is proven only for queries without triple terms, even with O5's keyed sorts |
| D3 | every language tag in `g` and `q` is lowercase | all | `normLit` gives `"a"@EN` and `"a"@en` one sort; certificates compare terms |
| D4 | no IRI of `g` or `q` starts with `urn:leanrdf:model:` or is `Canonical.repCmp`, and no literal has a lexical form starting with `urn:leanrdf:model:` | all | the representatives must be fresh |
| D5 | every IRI of `g` or `q` that starts with `rdf:_` is some `rdf.member (n + 1)`, and is the predicate of a triple of `g` | rdf, rdfs | [[simplifications#Container axioms only for occurring rdf:_n]]; `memberSorts` holds every listed IRI that starts with `rdf:_` |
| D6 | every literal of `g` or `q` is the object of a triple of `g` | rdf, rdfs | [[simplifications#Datatype rules see asserted positions only]]; the datatype classes must hold every literal sort |
| D7 | every IRI of `q` occurs in `g` or in an axiomatic triple of `rdfsRules` | rdfs | `x rdf:type rdfs:Resource` is entailed for every IRI `x`, but rdfs4 types only the terms of `g` |
| D8 | in `C_m`, every `x rdf:type D` with `D` one of `xsd:string`, `rdf:langString`, `rdf:dirLangString` has `x` a literal of datatype `D` | rdf, rdfs | otherwise `g` puts a non-literal in a datatype class: either inconsistent with no clash rule to show it, or consistent only by equating an IRI with a value, which presentations cannot express ([[simplifications#Three recognized datatypes with abstract values]]) |
| D9 | every blank node of `q` is the subject or object of a triple of `q` whose predicate is an IRI `p`; for rdf and rdfs, `p` is in neither the `rdf:` nor the `rdfs:` namespace; for rdfs, no IRI of those namespaces is a subproperty of `p` in `C_g` | all | the calculus has no witness for the values every interpretation has: `_:b rdf:type rdf:langString` is entailed by the empty graph (`langVal` is total, so `langString_class` puts `langVal "" ""` in the class), and nothing derives it; after O6 the same holds for `xsd:string`, through `strVal_lex_some`; a blank node that only meets vocabulary could fall on a default sort |
| D10 | no literal of `g` is an ill-typed `xsd:string` | simple | after O6 a presentation gives an ill-typed `xsd:string` no value (sort 0), so no candidate satisfies such a graph; a simple interpretation may give it a value, so the graph has simple models, and simple entailment has no clash rule that would decide it instead. Under `rdf` and `rdfs` the clash step decides it (INCONSISTENT). Added during implementation: the procedure returned UNKNOWN on `examples/inconsistency/bad-string.nt` under `simple`, inside D1 to D9 |
| D11 | the seeds are conservative: every triple of `C_m` with no representative term (the seven representatives and `repProp`) at a position is in `C_g`, and no triple of `C_m` with one has a predicate of `q`, except, for rdf and rdfs, a vocabulary IRI | all | `queryFails` turns a satisfying assignment into an instance in `C_g` through it. Added during implementation in place of the theorem `seeds_conservative`: every generated pair and every hand-made vocabulary case inside D1 to D10 met it, but its proof from D1 to D10 needs a rule-by-rule account of the representative triples, left to a later change |

The theorem:

```lean
theorem decideEntailment_complete {r : CRegime} {g q : Graph} (hf : Fragment r g q) :
    ∀ s, decideEntailment r g q ≠ .unknown s

theorem entails_iff_proven (hf : Fragment r g q) :
    Entails r g q ↔
      (∃ c, decideEntailment r g q = .proven c) ∨ (∃ c, decideEntailment r g q = .inconsistent c)
```

The right-hand side lists INCONSISTENT because an inconsistent graph entails every query. No model hypothesis is needed: after O6 the only inconsistency the fragment allows is an ill-typed string (D8 excludes the others), and the clash step finds it for `rdf` and `rdfs`.

The proof has five lemmas:
1. `certifyQuery_accepted` and `certifyClash_accepted`: an instance in `C_g` gives a certificate that the checker accepts, for `rdfRules` and `rdfsRules` in the clash case. They need completeness of `matchTPat` and `matchBody` (`matchBody_complete`, new) and of `Guard.check` on container IRIs (`containerIndex?_member`, new).
2. D11 (checked, in place of a lemma `seeds_conservative`): the triples of `C_m` that mention no representative term are triples of `C_g`, and those that do never carry an anchoring predicate of `q`.
3. `rdfFacts`, `rdfsFacts`, `litsNormal` (`Complete.lean`): under D2, D3, D5, D6 and D8, and when `g` has no ill-typed string (otherwise step 2 has returned), `cand C_m` is `WellFormed` (`cand_wellFormed`) and satisfies `RDFSorts` and `RDFSSorts` (`RDFFacts.rdfSorts`, `RDFSFacts.rdfsSorts`), by `saturate_closed`, field by field: rdfs2 and rdfs3 give `domain` and `range`, rdfs5 to rdfs13 the hierarchy fields, rdfD2 `IP_iff`, rdfs4 `resource`, GrdfD1 the three datatype classes, rdfs14a `proposition`, the axiom rules and the seeds `axioms` and `axioms_member`.
4. `cand_dataHolds`: every triple of `g` is in `C_m`, so `DataHolds g`.
5. `queryFails`: under D2, D4, D6, D9 and D11, if `q` has no instance in `C_g`, then `QueryFails q`. A sort assignment that satisfies `q` maps each query blank node to the term of its sort, and puts each instantiated query triple in `C_m` (`ext_iff`). A blank node mapped to a representative would put it beside its anchoring predicate, which D9 and D11 exclude; the other constants are not representatives (D4, and D6 or, under simple, D11 for literals outside the data). So every instantiated triple is free of representatives, in `C_g` by D11, and the assignment is an instance in `C_g`.

The budget of `checkCountermodel` is set to `P.searchSize q`, so the query search never runs out inside `decideEntailment`.

- **Alternative rejected:** completeness for every input. It is false for the current rules. The empty graph RDFS-entails `_:b rdf:type rdf:langString` (and, after O6, `_:b rdf:type xsd:string`) and `rdf:_7 rdf:type rdfs:ContainerMembershipProperty`, and no derivation from the empty graph has any of them.
- **Alternative rejected:** a fragment stated only on `g` and `q`. D8 and the subproperty part of D9 depend on what the rules derive. Syntactic approximations of them would exclude common ontologies, such as any with `rdfs:range xsd:string`.
- **Alternative rejected:** witness rules in the style of rdfs14a, such as `"" rdf:type xsd:string`, added to `rdfsRules`. They would drop most of D9, but they change `rulesDigest` and so every recorded envelope. That is left as an open question.
- **Reason:** the theorem says exactly what it proves, and the decision of the fragment tells a user before the run whether UNKNOWN is possible. Motivated by [[decisions#Demo never claims non-entailment]], [[decisions#Small-model family for vacuity]] and [[decisions#Exhaustive sort search for the query]]. Constrained by [[constraints#Entailed blank nodes are existential]] and [[constraints#RDFS interpretation conditions]].

### Representatives that add no facts to the data's vocabulary

`seeds r q` (new) replaces `Canonical.repTriples q` in the decision procedure:
- the four literal representatives and `repTriple` are objects of `repProp`;
- every IRI of `q` is the subject of a `repProp` triple, as before;
- `repCmp` is never used as a predicate. For `rdf` it gets `repCmp rdf:type rdf:Property`. For `rdfs` it also gets `rdf:type rdfs:ContainerMembershipProperty`, `rdfs:domain rdfs:Resource` and `rdfs:range rdfs:Resource`. For `simple` it gets nothing.

`Canonical.repTriples` emits `⟨repIri, repCmp, repLang⟩` so that the container rules fire for `repCmp`. That gives the default `rdf:_n` sort a non-empty extension. Then, whenever `g` has `rdfs:member rdfs:subPropertyOf ex:p`, rdfs12 makes `repCmp` a subproperty of `rdfs:member` and rdfs5 and rdfs7 put `repIri ex:p repLang` in the closure, so the candidate's `IEXT` has an `ex:p` pair that no triple of `g` entails, and the query `_:a ex:p _:b` is true in the candidate. `checkCountermodel` then rejects the candidate (`QueryFails` does not hold), and the outcome is UNKNOWN. This is a loss of completeness, not of soundness: no wrong REFUTED verdict can come from it, since the checker is what decides REFUTED.

- **Alternative rejected:** change `Canonical.repTriples` for the Elpi finder too. It would change the recorded countermodels of `leanrdf-elpi`. It can follow in a later change.
- **Reason:** with seeds, the default sorts carry only the facts that every interpretation forces, plus facts with the fresh `repProp`. That is what `seeds_conservative` and `build_queryFails` need. Refines [[decisions#Canonical presentation from the closure]].

### Saturation in Lean with a universe bound

`saturate rules g` runs naive rounds. Each round matches every rule body against the current set with `matchBody`, keeps the instances whose guards check, and records each new triple with its rule and premises, premises first. The number of rounds is at most `universe(g, rules).length ^ 3 + 1`. Each round before the fixpoint adds a triple, and every triple is over the universe (`saturate_subset_universe`). So the definition is structural on that fuel, and `saturate_fixpoint` proves the last round adds nothing.

```lean
theorem saturate_sound (h : t ∈ (saturate rules g).triples) : Derives rules g t
theorem saturate_closed (hr : r ∈ rules) (hg : ∀ gd ∈ r.guards, gd.check σ = true)
    (hb : ∀ b ∈ r.body, b.apply σ ∈ (saturate rules g).triples) :
    r.head.apply σ ∈ (saturate rules g).triples
```

- **Alternative rejected:** use the Elpi closure as input, checked entry by entry. The procedure would require lean-elpi, and completeness would depend on Elpi finding the whole closure, which nothing proves.
- **Alternative rejected:** semi-naive rounds, as in Elpi. The proof of closure is harder, and it can come later as a faster version proven equal to the naive one, as [[decisions#Fast trusted code proven equal to its specification]] does.
- **Reason:** termination is a theorem, not a budget, and `saturate_closed` is what the model lemmas need. Motivated by [[decisions#Dependency-free core package]] and [[decisions#Elpi finds, Lean checks]].

### A list-based candidate, with `Canonical.build` as fallback

The procedure's countermodel is `cand C_m` (new, `LeanRDFDecide/Candidate.lean`): its sorts are the indices of `sortTerms C_m`, the seven representatives first and then the other terms at positions of `C_m`. Every sort is a resource, a sort is a property when it is a predicate or typed `rdf:Property`, `IEXT` is the image of `C_m`, and the triple-sort table is empty. The completeness proof is about `cand` alone. When the checker rejects `cand C_m`, which happens outside the fragment, for example on triple terms, `Canonical.build C_m` is tried, so that the refutations of O5 outside the fragment remain. `Canonical.build` is left unchanged.

- **Alternative rejected:** restate `build` as named pure functions with lemmas, keeping its output byte-identical. Its hash maps, per-key triple sorts and value overrides would all have to be reasoned about, though the fragment excludes triple terms.
- **Alternative rejected:** `cand` alone. The W3C negative tests with triple terms would become UNKNOWN.
- **Reason:** a list presentation over `sortTerms` makes membership in `IEXT` equal to membership in `C_m` (`ext_iff`), and each condition a rule of the closure. Motivated by [[decisions#Fast trusted code proven equal to its specification]].

### A decision package beside the checker

The library and `leanrdf-decide` go in a new package `decide/`. It requires `leanrdf` and `leanrdf-check`, for `Verdict`, `Report` and the input readers, and has no Elpi. `leanrdf-check` stays a tool with no search. `leanrdf-decide` prints the verdict, the theorem, and whether the input is in the fragment. With `--evidence` it writes the certificate or countermodel, which `leanrdf-check` checks on its own.

The pure `decideEntailment` has no limits, and its completeness is about it. The executable adds `--max-triples` (default 2²², as the Elpi saturation) and `--max-assignments` (default 10⁶, as `checkCountermodel`). Hitting either gives `unknown` with the reason `resource limit`, which the report keeps apart from `outside the fragment`.

- **Alternative rejected:** a `decide` subcommand of `leanrdf-check`. The checker would then search, and its package description says it never does.
- **Alternative rejected:** the library in the core. The core would gain a saturation engine that nothing in it uses.
- **Reason:** follows [[decisions#Layers as packages in one repository]]. An agent installs the checker alone when it only checks evidence.

## Constraints

- RDF 1.2 Semantics §5 (simple interpretations and entailment), through [[constraints#Simple interpretations]] and [[constraints#Entailed blank nodes are existential]]: constrains `decideEntailment_complete` and `entails_iff_proven` with strength must.
- RDF 1.2 Semantics §7.1, §8 and §9, through [[constraints#Ill-typed literals have no denotation]], [[constraints#RDF 1.2 RDF interpretations]] and [[constraints#RDFS interpretation conditions]]: constrains `entails_iff_proven`, `checkClash_sound_rdf` and the model lemmas with strength must.
- RDF 1.2 Semantics §8.1.1 and §9.2.1, through [[constraints#RDF 1.2 entailment patterns]]: the rule lists are used as they are.
- RDF 1.2 Semantics §5 on triple terms, through [[constraints#Triple-term denotation]]: binds D2.

## Risks / Trade-offs

- **Proof size:** the model lemmas cover every field of `RDFSorts` and `RDFSSorts` over the closure, and `queryFails` needs a careful account of the default sorts. This is the largest proof in the library so far. → It is split into the five lemmas above, each in its own module. The fragment may be adjusted while proving. Any change to D1 to D10 is made in this change's spec before it is archived. D10 was added this way.
- **The fragment is narrow for RDF 1.2 data:** D2 excludes every graph with triple terms, so most of the W3C RDF 1.2 semantics tests are outside it. → O5's keyed triple sorts make relaxing D2 possible; that needs `build_queryFails` for queries with triple terms and is left to a later change. The test driver reports how many tests are in the fragment.
- **D9 excludes some natural queries,** such as `?x rdf:type ex:C` with `?x` blank and no other triple. → Outside the fragment the procedure still runs and often decides. The open question below would remove most of D9.
- **Dependence on O6:** the clash step, `decideEntailment_inconsistent_entails` and `entails_iff_proven` rely on O6's `DInterp` (both `strVal_lex` and `strVal_lex_some`). → This change is archived after O6; its theorems are pinned, so a change to `DInterp` breaks them at once.
- **Cost:** saturation is polynomial and the instance search exponential in the query's blank nodes, as simple entailment is NP-complete. → The executable's limits, reported as `resource limit`.
- **Semantics changes:** O1 leaves `DInterp`, `rdfsRules` and the base relations unchanged, and `add-datatype-countermodels` keeps `WellFormed := WellFormedOver []`, so the D₀ model lemmas stand. → The completeness theorem is pinned in tests, so an accidental break shows at once.

## Open Questions

- Should witness rules (`"" rdf:type xsd:string`, sound only after O6's `strVal_lex_some`, the same for the other two datatypes, and the axioms of one `rdf:_n`) join `rdfsRules` in a release that also bumps the rule digest? D9 would then shrink to the subproperty clause.
- Should `Canonical.repTriples` adopt the seeds, so that the Elpi finder gains the same guarantee?
