## Context

- A `Rule` (`LeanRDF/Entailment/Rule.lean`) has a name, a fixed `body : List TPat`, a `head : TPat` and `guards : List Guard`. A `ClashRule` (`LeanRDF/Entailment/Clash.lean`) has a name, a body and guards. `Derives rules g t` and `checkQuery`, `checkClash` are generic in the rule list. `Derives.satisfies_graph` turns "every rule of the list is `SoundIn C`" into entailment, for any list.
- `OWLConds.intersection` and `OWLConds.propertyChain` already state their conditions for sequences of every length, through `ListOf I l cs` and `Chain I ps x y` (`owl/LeanRDFOwl/Lists.lean`). Only the rules are fixed-length: `prpSpo2Two`, `prpSpo2Three`, and the EL rules over `Build.int2` and `Build.int3`. Their soundness proofs build `ListOf` with `listOf_two` and `listOf_three`.
- A partial-list rule is unsound. The conditions apply only to a node that *denotes a sequence*, which needs the whole `rdf:first`/`rdf:rest` chain down to `rdf:nil` ([[decisions#EL classification by fixed-length lists and certified subsumptions]]).
- The container axioms are the precedent for a finite derivation over an infinite family: `cmpType`, `cmpDomain`, `cmpRange` and `cmpProperty` are fixed rules whose guard `containerMembership` admits every `rdf:_n`, so only the `rdf:_n` that occur ever fire. A guard cannot do that for lists: what varies is the *number of body patterns*, not the value of one variable. So the expansion here builds rules, where the container axioms only filter instances.
- The checker reads the regime's rule list from `Regime.rules`, a constant per regime (`check/LeanRDFCheck/Regime.lean`). The envelope binds `rules.digest = rulesDigest rules` (`LeanRDF/Cert/Envelope.lean`).
- The Elpi side compiles a rule list to clauses (`stepClauses`, `program`) before it saturates ([[decisions#Rules generated from Lean]]).

## Goals / Non-Goals

**Goals:**
- Every OWL 2 RL/RDF rule of OWL 2 Profiles §4.3 whose premise is a list, except the datatype rules, has a rule for every list length that occurs in the data, up to a cap.
- EL intersections of any length classify.
- One soundness theorem per template, for every length. The generator is not trusted.
- `checkRegime_sound`, `checkQuery_sound*`, `check_sound` and every existing OWL theorem keep their statements.
- The exported API of 0.7.0 (`LeanRDF.Owl.Build`, the static rules and their theorems) keeps working.

**Non-Goals:**
- Lists that only derivation creates (for example through `owl:sameAs` on list nodes). Their lengths are not seen by `listLengths`; this stays an incompleteness.
- Completeness of the OWL 2 RL rules. Nothing here proves that the rules derive every OWL 2 RL consequence.
- The datatype rules (`dt-*`). They need value spaces (`add-d-entailment`).
- Role chains and nominals in the EL rules.

## Decisions

### List rules as templates expanded per occurring length

A `ListTemplate` is data, defined in the core beside `Rule` (`LeanRDF/Entailment/Template.lean`, new), so that the envelope can render it without importing `leanrdf-owl`:

```lean
-- new
inductive Selection where | whole | each | pair
structure ListTemplate where
  name   : String              -- "prp-spo2", "cls-int2", ...
  node   : String := "l"        -- base name of the list-node variables
  elem   : String := "e"        -- base name of the element variables
  sep    : String := "#"        -- separator in indexed names: x ++ sep ++ toString k
  fixed  : List TPat            -- e.g. ?c owl:intersectionOf ?l#1
  member : List TPat            -- per member k, over indexed variables
  link   : List TPat := []      -- per step k → k+1 (the chain of prp-spo2)
  head   : TPat                 -- may use ?e#i, ?e#j for each / pair
  sel    : Selection
structure ListClashTemplate where
  name : String; node : String := "l"; elem : String := "e"
  sep : String := "#"
  fixed : List TPat; member : List TPat; sel : Selection
```

Indexed variables are spelled `t.ivar x k := x ++ t.sep ++ toString k` (new), so `x#k` by default; `idxVar x k` (new) is the default spelling, and names with `#` never occur in a static rule. The separator is a string, not a function, so `render` can print it and the digest names it. For length `n ≥ 1`, `listPats t n` is the list itself, node by node, each node's `rdf:first` before its `rdf:rest`: for `k = 1..n`, `?(ivar node k) rdf:first ?(ivar elem k)`, then `?(ivar node k) rdf:rest ?(ivar node (k+1))` when `k < n` and `?(ivar node n) rdf:rest rdf:nil` when `k = n`. With the defaults this is `?l#k rdf:first ?e#k` for every `k ≤ n`, `?l#k rdf:rest ?l#(k+1)` for `k < n`, and `?l#n rdf:rest rdf:nil`. `ListTemplate.instance t n s` is the `Rule` with body `t.fixed ++ listPats t n ++ (member patterns for k = 1..n) ++ (link patterns)`, no guards, and the head's `i` (and `j`) replaced by the selection `s`. Its name is `name-n` for `whole`, `name-n-i` for `each` and `name-n-i-j` for `pair` (`i < j`).

The fourteen templates:

| template | sel | premises beyond the list | head |
|---|---|---|---|
| `prp-spo2` | whole | `?p owl:propertyChainAxiom ?l1`; `?u(k-1) ?pk ?uk` (members are `?pk`, nodes `?lk`) | `?u0 ?p ?un` |
| `prp-key` | whole | `?c owl:hasKey ?l#1`, `?x a ?c`, `?y a ?c`; `?x ?e#k ?z#k`, `?y ?e#k ?z#k` | `?x owl:sameAs ?y` |
| `cls-int1` | whole | `?c owl:intersectionOf ?l#1`; `?y a ?e#k` | `?y a ?c` |
| `cls-int2` | each | `?c owl:intersectionOf ?l#1`, `?y a ?c` | `?y a ?e#i` |
| `cls-uni` | each | `?c owl:unionOf ?l#1`, `?y a ?e#i` | `?y a ?c` |
| `cls-oo` | each | `?c owl:oneOf ?l#1` | `?e#i a ?c` |
| `scm-int` | each | `?c owl:intersectionOf ?l#1` | `?c rdfs:subClassOf ?e#i` |
| `scm-uni` | each | `?c owl:unionOf ?l#1` | `?e#i rdfs:subClassOf ?c` |
| `el-int-e` | each | `?c rdfs:subClassOf ?x`, `?x owl:intersectionOf ?l#1` | `?c rdfs:subClassOf ?e#i` |
| `el-int-i` | whole | `?x owl:intersectionOf ?l#1`; `?c rdfs:subClassOf ?e#k` | `?c rdfs:subClassOf ?x` |
| `prp-adp` | pair | `?x a owl:AllDisjointProperties`, `?x owl:members ?l#1`, `?u ?e#i ?y`, `?u ?e#j ?y` | (clash) |
| `cax-adc` | pair | `?x a owl:AllDisjointClasses`, `?x owl:members ?l#1`, `?z a ?e#i`, `?z a ?e#j` | (clash) |
| `eq-diff2` | pair | `?x a owl:AllDifferent`, `?x owl:members ?l#1`, `?e#i owl:sameAs ?e#j` | (clash) |
| `eq-diff3` | pair | `?x a owl:AllDifferent`, `?x owl:distinctMembers ?l#1`, `?e#i owl:sameAs ?e#j` | (clash) |

`listLengths g` (new) walks, from the object of every triple whose predicate is `owl:propertyChainAxiom`, `owl:hasKey`, `owl:intersectionOf`, `owl:unionOf`, `owl:oneOf`, `owl:members` or `owl:distinctMembers`, the `rdf:first`/`rdf:rest` chain of `g`. A node yields length `n ≥ 1` when the chain has exactly one `rdf:first` and one `rdf:rest` per node, ends at `rdf:nil` after `n` steps, and has no cycle. `listRules g` is, for each derivation template and each length in `listLengths g` up to `maxListLength`, every selection's instance, minus the pairs that a static rule covers. `pair` templates stop at `maxPairListLength`.

- **Alternative rejected:** one rule per *occurrence*, with the list's nodes and members as constants. It makes matching cheap, but a large ontology has thousands of intersection lists, and the rule list (and Elpi program) would grow with the data rather than with the number of distinct lengths.
- **Alternative rejected:** templates as Lean functions `Nat → Rule`. They cannot be rendered, so the rules digest could not name them (see *Rules digest of a rule system*).
- **Alternative rejected:** a new body form in `Rule` (a "list pattern" matched by the checker). It changes `Rule`, `Derives`, `Rule.SoundIn`, the checker, `check_sound` and the Elpi code generator for one feature, against [[decisions#Horn rules matched by the checker]].
- **Reason:** expanded instances are ordinary `Rule` and `ClashRule` values, so the checker, `check_sound`, `checkClash_sound`, `stepClauses` and the Datalog export apply unchanged. Motivated by [[constraints#OWL 2 RL rules]], [[decisions#Horn rules matched by the checker]] and [[decisions#Rules generated from Lean]]. Supersedes [[decisions#Property chains as one rule per length]].

### Instances are sound for every length

Soundness is proven per template, for all `n` and all selections, not per generated rule:

```lean
-- new
theorem listPats_listOf {t I A σ n} :
  (∀ b ∈ listPats t n, I.Holds A (b.apply σ)) →
  ListOf I (den (σ (t.ivar t.node 1))) ((List.range n).map fun k => den (σ (t.ivar t.elem (k+1))))
theorem chainPats_chain : ... → Chain I ps (den (σ (idxVar "u" 0))) (den (σ (idxVar "u" n)))
theorem ListTemplate.instance_sound :
  ∀ t ∈ owlListTemplates ++ elListTemplates, ∀ n s, s ∈ t.selections n →
    (t.instance n s).SoundIn OWLCore
theorem ListClashTemplate.instance_sound :
  ∀ t ∈ owlListClashTemplates, ∀ n s, s ∈ t.selections n → (t.instance n s).SoundIn OWLCore
theorem listRules_sound      : ∀ g, ∀ r ∈ listRules g, r.SoundIn OWLCore
theorem elListRules_sound    : ∀ g, ∀ r ∈ elListRules g, r.SoundIn OWLCore
theorem listClashRules_sound : ∀ g, ∀ r ∈ listClashRules g, r.SoundIn OWLCore
```

`listRules_sound` follows from membership alone: every element of `listRules g` is `t.instance n s` for a template of the list, whatever `n` is. So `listLengths` can be wrong without harm: a wrong length gives a rule that never fires.

`OWLConds` gains seven fields, each the "only if" half of an OWL 2 RDF-Based condition, over `ListOf`:
- `unionOf` (§5.4): `⟨c, l⟩ ∈ IEXT(owl:unionOf)`, `ListOf I l cs` → `IC c`, every `IC d` for `d ∈ cs`, and on resources `y ∈ ICEXT(c) ↔ ∃ d ∈ cs, y ∈ ICEXT(d)`;
- `oneOf` (§5.5): `⟨c, l⟩ ∈ IEXT(owl:oneOf)`, `ListOf I l ys` → `IC c ∧ ∀ y, y ∈ ICEXT(c) ↔ y ∈ ys`;
- `hasKey` (§5.14): `⟨c, l⟩ ∈ IEXT(owl:hasKey)`, `ListOf I l ps` → for `x, y ∈ ICEXT(c)` and values `zs` with `⟨x, zₖ⟩, ⟨y, zₖ⟩ ∈ IEXT(pₖ)` for every `k`, `⟨x, y⟩ ∈ IEXT(owl:sameAs)`;
- `allDisjointClasses`, `allDisjointProperties` (§5.10): members `cs` (`ps`) pairwise share no instance (pair);
- `allDifferent`, `allDifferentDistinct` (§5.10): members by `owl:members` (`owl:distinctMembers`) are pairwise distinct.

Downstream code that builds an `OWLConds` value must now supply the seven fields. Most such models do not interpret the list vocabulary at all, so a migration helper (new) gives the seven fields for free when the list-taking properties have empty extensions:

```lean
-- new
structure NoListVocab (I : SimpleInterp) : Prop where
  empty : ∀ p ∈ [unionOf, oneOf, hasKey, members, distinctMembers], ∀ x y, ¬ I.IEXT (I.IS p) x y
theorem OWLConds.ofNoLists (h : OWLConds.Base I) (hn : NoListVocab I) : OWLConds I
```

`OWLConds.Base` (new) is a structure with exactly the fields of `OWLConds` in 0.7.0, so a 0.7.0 constructor `{ f₁ := …, … }` becomes `OWLConds.ofNoLists { f₁ := …, … } ⟨…⟩`. A model that does interpret the list vocabulary proves the fields directly or, once `complete-owl-conditions` is archived, through `OWLCondsFull.toOWLConds`. The vacuity model of `OwlTests/Model.lean` proves them directly, since it must interpret `owl:unionOf`.

- **Alternative rejected:** a default value for each new field. A field of a `Prop` structure about `I` has no default proof.
- **Alternative rejected:** proving each generated rule after generation, by `decide` in the checker. Soundness of a rule is a statement about all interpretations, not decidable.
- **Reason:** the house rule [[decisions#Elpi finds, Lean checks]] keeps the generator out of the trusted base. Motivated by [[constraints#OWL 2 RDF-Based Semantics]] and [[decisions#OWL 2 RL as sound rules over a subset of the RDF-Based conditions]]: every new field is a consequence of the full semantics, so soundness carries over to full OWL 2 RDF-Based entailment. `complete-owl-conditions` makes that argument a theorem.

### Regime rule lists depend on the data

```lean
-- new
def owlRulesFor (g : Graph)      : List Rule      := owlRules ++ listRules g
def owlELRulesFor (g : Graph)    : List Rule      := owlELRules ++ listRules g ++ elListRules g
def owlClashRulesFor (g : Graph) : List ClashRule := owlClashRules ++ listClashRules g
def Regime.rulesFor : Regime → Graph → List Rule        -- owl, el: the above; others: r.rules
def Regime.clashRulesFor? : Regime → Graph → Option (List ClashRule)
theorem Derives.owlFor_sound_graph {g q μ} :
  (∀ t ∈ q, Derives (owlRulesFor g) g (t.instantiate μ)) → g.OWLEntails q
theorem Derives.elFor_sound_graph {g q μ} :
  (∀ t ∈ q, Derives (owlELRulesFor g) g (t.instantiate μ)) → g.OWLEntails q
theorem checkClash_sound_owlFor {g c} :
  checkClash (owlRulesFor g) (owlClashRulesFor g) g c = .ok () → ¬ ∃ I : DInterp, I.IsOWL ∧ I.Satisfies g
theorem checkClash_sound_elFor {g c} :
  checkClash (owlELRulesFor g) (owlClashRulesFor g) g c = .ok () → ¬ ∃ I : DInterp, I.IsOWL ∧ I.Satisfies g
```

`checkRegime r g q c` runs `checkQuery (r.rulesFor g) g q c`, and `checkRegimeClash` runs `checkClash` with `r.rulesFor g` and the clash list of `r` for `g`. The expansion is computed from the data graph `g` only, never from the query or the certificate. `Regime.rules` stays the static part. `checkRegime_sound : checkRegime r g q c = .ok () → r.Entails g q` and `checkRegimeClash_sound` keep their statements.

- **Alternative rejected:** instances named by the certificate (the checker parses `prp-spo2-7` and builds that rule). It is also sound, since every instance is. But the Elpi program and the Datalog export need the rule list before a proof exists, and the rule list of a check would then be chosen by the untrusted party.
- **Alternative rejected:** a new regime `owl-lists` beside `owl`. It would keep the old digest, but leave `owl` incomplete for no reason, and double the regimes users must choose from.
- **Reason:** the rule list is a function of what the checker reads, and the envelope already binds the graph digest. Motivated by [[decisions#Regimes as a closed inductive with a soundness theorem]].

### Rules digest of a rule system

`rulesDigestWith rs ts caps` (new) is the SHA-256 of:
1. one line per static rule, `Rule.render`, as today;
2. one line per derivation template, `ListTemplate.render`: name, selection, `node`, `elem` and `sep`, fixed, member and link patterns, head, with indexed variables as `?x#k`, `?x#(k+1)`, `?e#i`, `?e#j`;
3. a last line `caps: max-list-length=64 max-pair-list-length=16`.

Lines 2 and 3 are written only when `ts` is not empty, so `rulesDigestWith rs [] caps = rulesDigest rs` and the digests of `simple`, `rdf` and `rdfs` do not change. The envelope's `rules.digest` for `owl` and `el` is checked against `Regime.digest r := rulesDigestWith r.rules r.templates r.caps`. It does not depend on the graph.

- **Alternative rejected:** `rulesDigest (r.rulesFor g)`, the digest of the expanded list. It is exact, but a regime would then have no published digest: the same rule system would have one digest per data graph, and comparing two certificates' rule systems would need their graphs.
- **Reason:** the expanded list is a deterministic function of the graph and the rule system, and the envelope already binds the graph. Naming the system names everything a check used. Amends [[decisions#Rules digest from a canonical rendering]]; motivated by [[decisions#Regimes as a closed inductive with a soundness theorem]].

Static clash rules are not in the digest today, and templated clash rules are not added, so the function takes no clash templates. A clash-template change is therefore invisible in the digest, as a static clash-rule change is today. See Open Questions.

### Static list rules stay

`prpSpo2Two`, `prpSpo2Three`, the ten EL rules, `Build.int2` and `Build.int3` stay, with their names, bodies and proofs, in `owlRLDerivationRules` and `elRules`. The generator skips a (template, length) pair that a static rule covers: `prp-spo2` at 2 and 3, `el-int-e` and `el-int-i` at 2 and 3. The template variables for `prp-spo2` are chosen so that the instances at 2 and 3 *are* the static rules:

```lean
-- new
theorem prpSpo2T_instance_two   : prpSpo2T.instance 2 .whole = prpSpo2Two   := rfl
theorem prpSpo2T_instance_three : prpSpo2T.instance 3 .whole = prpSpo2Three := rfl
```

This needs `prpSpo2T` to use the names of the static rule (`Rules.lean`): nodes `l1`, `l2`, …, elements `p1`, `p2`, … (not `e`), chain variables `u0`, `u1`, …, and the body order fixed pattern, then each node's `rdf:first` and `rdf:rest`, then the chain steps. So `prpSpo2T` sets `node := "l"`, `elem := "p"`, `sep := ""`, `fixed := [T (v "p") (c propertyChainAxiom) (v "l1")]`, `member := []`, and `link` the step `?u(k-1) ?pk ?uk`. Its only fixed variable is `p`, which no indexed name equals (every indexed name ends in a digit), so a separate lemma shows its names are disjoint. With these fields `prpSpo2T.instance 2 .whole` and `prpSpo2Two` have the same name, the same seven body patterns in the same order, the same head and no guards, so the equality is definitional; `rfl` needs the kernel to evaluate `toString` on small numerals, and if elaboration does not, the proof is `by simp [ListTemplate.instance, listPats]`. Either way it is an equality of `Rule` values, not an equality up to renaming of variables.

The digest does not depend on this theorem. `rulesDigestWith` renders the static rules and the templates separately, so the static rules' lines are what they were in 0.7.0 whether or not the instances coincide. Had the claim been weakened to equality up to renaming, the digest would be the same; only the tests that the static rules are instances would change, and the generator would still skip `prp-spo2` at 2 and 3 by the static-cover table.

The EL static rules have names that the template scheme does not produce (`el-int-e1-3`), so they are not instances; they stay beside the template.

- **Alternative rejected:** remove the static rules and let the expansion produce them. `OwlTests/Module` and downstream packages ([[decisions#Core, OWL and SHACL libraries are Lean modules]], PR #10) prove `prpSpo2Two ∈ owlRules` and unfold its body.
- **Reason:** no exported name or statement changes, so the 0.7.0 API stays. Motivated by [[decisions#Core, OWL and SHACL libraries are Lean modules]].

## Constraints

- [[constraints#OWL 2 RL rules]] (OWL 2 Profiles §4.3, Tables 4–9) binds the bodies and heads of the fourteen templates: each instance must be the specification's rule for that length, in its premise order after the list.
- [[constraints#OWL 2 RDF-Based Semantics]] (§5.4, §5.5, §5.10, §5.11, §5.14) binds the seven new fields: each must be a consequence of the specification's condition.
- [[constraints#OWL 2 EL profile]] binds `el-int-e` and `el-int-i`.
- [[decisions#Rules digest from a canonical rendering]] binds the digest: any change to a static rule, a template, the order or the caps changes it.

## Risks / Trade-offs

- **Rule count.** `each` templates give `n` rules of `O(n)` premises per occurring length; `pair` templates give `n(n−1)/2`. An `owl:AllDifferent` with 200 members would give 19,900 rules per template. → `maxPairListLength` is 16 and `maxListLength` is 64; longer lists get no rule, and `leanrdf-check --json` and the Elpi tools report the skipped lengths. The incompleteness is recorded in the narrowed simplification.
- **Proof effort.** `instance_sound` is a proof by induction over `n` about generated pattern lists, unlike today's proofs by unfolding a fixed rule. → `listPats_listOf` and `chainPats_chain` carry the induction once; each template proof then uses them. Exhaustive `#guard` tests check `instance` for `n ≤ 5` against hand-written bodies.
- **Variable capture.** A template's fixed variable and an indexed variable must not coincide. → `idxVar_injective` and `idxVar_ne_fixed` (no `#` in fixed names, a `#` in every indexed name); `prpSpo2T` uses the static names and has its own disjointness lemma.
- **Envelope break.** Every bound `owl` and `el` certificate is rejected for its rules digest until re-bound. → Stated in the release notes; `--emit-envelope` re-binds after a successful check; the corpus in `check/CheckTests/data/` is re-bound in this change.
- **Conflict with `complete-owl-conditions`.** This change adds seven fields to `OWLConds`; O3 adds `OWLCondsFull` and `OWLCondsFull.toOWLConds` and changes no field of `OWLConds`. → If O3 is archived first, task 1.4 here adds one lemma per new field to `owl/LeanRDFOwl/FullImplies.lean` and extends `toOWLConds`; each field is the "only if" half of a row of `OWLCondsFull` (`Full.Boolean.unionOf`, `Full.Enumeration.oneOf`, `Full.Keys.hasKey`, the `owl:members` and `owl:distinctMembers` rows of `Full.NAry`), with the members' membership in `IC` or `IP` read from the row's right-hand side. If this change is archived first, O3's task 3.1 covers the seven fields.
- **Downstream constructors of `OWLConds`.** Code that builds an `OWLConds` value, such as the 0.7.0 contributors' PROV-O work, fails to compile until it supplies seven fields, as it did when 0.7.0 added `propertyChain`. → A release-note item, and the new lemma `OWLConds.ofNoLists` (see *Instances are sound for every length*).

## Open Questions

- Should clash rules, static and templated, enter the rules digest? Today the envelope does not bind them. This change keeps that, and a separate change can add them for every regime at once.
- Are 64 and 16 the right caps? They are a first choice, not a measurement. Task 5.3 measures the list lengths in the W3C OWL 2 test cases and the example ontologies before the values are fixed. The caps are part of the digest, so changing them after release re-binds certificates again. (Measured in part; see *Implementation notes*.)

## Implementation notes

What the implementation found or did differently from the decisions above, recorded when the tasks were done.

- **The full conditions imply the seven new fields.** O3 was on the base branch, so task 1.4 applied: `owl/LeanRDFOwl/FullImplies.lean` gains `full_unionOf`, `full_oneOf`, `full_hasKey`, `full_allDisjointClasses`, `full_allDisjointProperties`, `full_allDifferent` and `full_allDifferentDistinct`, and `OWLCondsFull.toOWLConds` supplies the seven fields from them. Each is the "only if" half of its row (`h.boolean.unionOf`, `h.enumeration.oneOf`, `h.keys.hasKey`, the `owl:members` and `owl:distinctMembers` rows of `h.nary`). No field had to be corrected: there is no soundness finding.
- **`hasKey` concludes `x = y`.** The field says two members of the class that agree on every key property are equal, as the `owl:hasKey` row of `OWLCondsFull` does; `owl:sameAs` is identity (`OWLConds.sameAs`), so `prp-key`'s head `?x owl:sameAs ?y` follows. The design text said "`sameAs`"; the statement through equality is the same condition and needs no extra lemma in `toOWLConds`.
- **`OWLConds` extends `OWLConds.Base`.** The 0.7.0 fields (with O3's `avf` over `IR`) are the structure `OWLConds.Base`, and `OWLConds` extends it with the seven fields, so `OWLConds.ofNoLists (h : OWLConds.Base I) (hn : NoListVocab I)` is a one-line migration for downstream constructors.
- **Template patterns are typed.** A template's patterns are `LPat` over `LPos` (a variable, an indexed variable `base#ix` with `Ix` = `k`, `prev`, `next`, `i`, `j`, `last` or a number, or a constant), and the items after the list part are `LItem.one` or `LItem.each`. Raw `TPat` with a member/link marker could not put `prp-key`'s `?x a ?c`, the `n` key values of `?x`, `?y a ?c` and the `n` key values of `?y` in the specification's order. The selection kind is `SelKind` (`whole`, `each`, `pair`) and a selection is `Selection` (`whole`, `each i`, `pair i j`).
- **The chain lemma.** `chainPats_chain` takes the two name families of `prpSpo2T` (`u#k` and `p#k`, with `sep := ""`), so the static names `u0`, `p1`, `l1` of `prp-spo2-2` and `prp-spo2-3` are its instances.
- **`prpSpo2T_instance_two` and `_three` are proven by `simp`.** In a module, `Nat.repr` and `String.ofList` do not reduce, so `rfl` and `decide` fail; private lemmas `repr0` to `repr3` give `Nat.repr k = "k"` through `String.toList`.
- **`μ` is explicit** in `Derives.owlFor_sound_graph` and `Derives.elFor_sound_graph`, as in `Derives.owl_sound_graph`.
- **Clash certificates are re-bound by rewriting.** A clash certificate must be version 2 with an envelope, so `--emit-envelope` cannot re-bind one: the checker rejects its old envelope before checking. The `owl` clash fixtures (`check/CheckTests/data/cats-clash*.json`, `examples/inconsistency/cats-clash.json`, `examples/write-gate/tom-clash.json`) got the new digest and theorem name in their envelopes, which is what the producer writes now; each is checked again by the tests. Query certificates are re-bound as the spec says (`rebound070` in `check/CheckTestsMain.lean`). A `--rebind` option for clash certificates is left to a later change.
- **Digests in the Elpi tools.** `Owl.owlRulesDigest` and `Owl.owlELRulesDigest` live in `LeanRDFOwl.Templates`, since `leanrdf-elpi` does not depend on `leanrdf-check`; `Regime.digest_owl` and `Regime.digest_el` prove them equal to `Regime.digest` by `rfl`. As in 0.7.0, the clash rules, static or templated, are not hashed.
- **Measured list lengths (task 5.3).** `listLengths` over every `.nt` and `.ttl` of the repository (371 graphs: the examples, the test data, and the 29 vendored premises of the W3C OWL 2 inconsistency tests in `elpi/BridgeTests/data/owl2-inconsistency/`): the longest list has 6 members (`WebOnt-I4-5-002`), the longest under `owl:members` or `owl:distinctMembers` 2. The full W3C OWL 2 test manifest (`https://www.w3.org/2009/11/owl-test/all.rdf`, fetched on 2026-12-14, not vendored) has 489 tests and 708 RDF/XML ontologies (premise, conclusion, non-conclusion and input); 705 of the 706 distinct files parse with `RdfXml.parse` (`FS2RDF-literals-ar` puts XML elements in a property element with `rdf:datatype`, which RDF/XML does not allow), and 23 tests exist only in functional syntax and are not measured. Over them `listLengths` gives: 1 member in 42 ontologies, 2 in 141, 3 in 63, 4 in 20, 5 in 2, 6 in 5, 7 to 11 in one each, 32 in one, 41 in two. The longest list has 41 members, under `maxListLength`; it is the `owl:distinctMembers` list of an `owl:AllDifferent` over 41 individuals in `WebOnt-miscellaneous-001` and `-002`, over `maxPairListLength`, so those two tests get no `eq-diff3` rules and the tools report the list as skipped. Every other list under `owl:members` or `owl:distinctMembers` has at most 16 members. PROV-O's 13 chain axioms have 2 members each.
- **Caps decided (task 5.3a).** `maxListLength = 64` and `maxPairListLength = 16` stay: every measured list is far below both, and at 16 members a pair template gives 120 rules. The digest tests compare `Regime.digest` with `rulesDigestWith` of the same caps and of a changed cap, rather than pinning the hex string.
- **The tg graph cannot point at unarchived requirements.** `tg check` does not resolve `[[openspec:...]]` links from `tg.md/` to requirements that exist only in this change. The `constrains::` edges of task 6.2 therefore point at the decisions *List rules as templates expanded per occurring length* and *Instances are sound for every length*, each with a `note` naming the requirement; they can be moved to the requirements when the change is archived. Code annotations (`@tg: implements::`, `@tg: verifies::`) do use the requirement links.
- **The EL example.** `elpi/examples/el-ontology.ttl` gains `:ParentManager ≡ :Woman ⊓ :Employee ⊓ :Parent ⊓ :Manager` and `:Boss`; the hand-computed hierarchy grows from 20 to 33 subsumptions.
