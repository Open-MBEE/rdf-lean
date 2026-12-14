# owl-rl Specification

## Purpose
TBD - created by archiving change add-owl-rl. Update Purpose after archive.

## Requirements

### Requirement: OWL conditions
`leanrdf-owl` SHALL define `OWLConds`, `IsOWL` and `Graph.OWLEntails`, one field per OWL 2 RDF-Based §5 condition used by a rule. Since `add-inconsistency-certificates` they include the clash conditions; since `add-list-rule-expansion`, the "only if" halves for `owl:unionOf`, `owl:oneOf`, `owl:hasKey`, `owl:AllDisjointClasses`, `owl:AllDisjointProperties` and `owl:AllDifferent` (members and distinct members). Omitted conditions SHALL be a soundness-neutral simplification.

#### Scenario: sameAs is identity
- **WHEN** an interpretation satisfies `IsOWL`
- **THEN** `⟨x, y⟩ ∈ IEXT(I(owl:sameAs))` holds exactly when `x = y`, as a lemma

#### Scenario: differentFrom excludes identity
- **WHEN** an interpretation satisfies `IsOWL` and `⟨x, y⟩ ∈ IEXT(I(owl:differentFrom))`
- **THEN** `x ≠ y`, as a lemma

#### Scenario: A union contains its members
- **WHEN** an interpretation satisfies `IsOWL`, `⟨c, l⟩ ∈ IEXT(I(owl:unionOf))` and `l` denotes the sequence `d₁ … dₙ`
- **THEN** a lemma gives `ICEXT(dₖ) ⊆ ICEXT(c)` for every `k`

### Requirement: OWL 2 RL rules
`owlRLRules` SHALL encode, as `Rule` values, the OWL 2 RL/RDF rules of OWL 2 Profiles §4.3 that have a fixed number of premises and a triple as conclusion: `eq-ref`, `eq-sym`, `eq-trans`, `eq-rep-s`, `eq-rep-p`, `eq-rep-o`, `prp-ap`, `prp-dom`, `prp-rng`, `prp-fp`, `prp-ifp`, `prp-symp`, `prp-trp`, `prp-spo1`, `prp-eqp1`, `prp-eqp2`, `prp-inv1`, `prp-inv2`, `cls-thing`, `cls-nothing1`, `cls-svf1`, `cls-svf2`, `cls-avf`, `cls-hv1`, `cls-hv2`, `cls-maxc2`, `cls-maxqc3`, `cls-maxqc4`, `cax-sco`, `cax-eqc1`, `cax-eqc2` and the `scm-*` rules other than `scm-int` and `scm-uni`; and `owlRules` SHALL be `rdfsRules ++ owlRLRules`.

#### Scenario: Inverse and symmetric properties derive
- **WHEN** a certificate derives `b :hasParent a` from `a :hasChild b` and `:hasChild owl:inverseOf :hasParent` with `prp-inv1`
- **THEN** the checker accepts it under `owlRules`

#### Scenario: Rules unfold in an importing module
- **WHEN** a module outside the package imports `LeanRDFOwl`
- **THEN** it proves that `prpSpo2Two` is in `owlRules`, that `elIntE1` is in `owlELRules` and that `eqDiff1` is in `owlClashRules`, and computes the body and name of each

#### Scenario: sameAs rewriting
- **WHEN** a certificate derives `b :p c` from `a :p c` and `a owl:sameAs b` with `eq-rep-s`
- **THEN** the checker accepts it under `owlRules`

### Requirement: Property chains
`OWLConds` SHALL include the "only if" direction of the OWL 2 RDF-Based §5.11 condition for `owl:propertyChainAxiom`, for a non-empty sequence of any length. `owlRLDerivationRules` SHALL keep `prp-spo2-2` and `prp-spo2-3`, and `listRules g` SHALL add `prp-spo2-n` for every other chain length `n` of `g` up to `maxListLength`, each proven sound against `OWLCore`.

#### Scenario: A chain of two properties derives
- **WHEN** a certificate derives `e :attributedTo ag` from `e :qualifiedAttribution _:q`, `_:q :agent ag` and `:attributedTo owl:propertyChainAxiom (:qualifiedAttribution :agent)` with `prp-spo2-2`
- **THEN** the checker accepts it under `owlRules`, and rejects the same certificate with subject and object exchanged

#### Scenario: A chain of three properties derives
- **WHEN** a certificate derives `a :uncleInLaw d` from `a :spouse b`, `b :parent c`, `c :brother d` and `:uncleInLaw owl:propertyChainAxiom (:spouse :parent :brother)` with `prp-spo2-3`
- **THEN** the checker accepts it under `owlRules`; it rejects steps whose properties are in another order than the list, and every use of `prp-spo2-2` on that list

#### Scenario: A chain of five properties derives
- **WHEN** a certificate derives `a :p b` with `prp-spo2-5` from `:p owl:propertyChainAxiom (:q1 :q2 :q3 :q4 :q5)` and a path along `:q1` to `:q5`
- **THEN** `checkQuery (owlRulesFor g)` accepts it, and `checkQuery owlRules` rejects it with `unknown rule prp-spo2-5`

### Requirement: OWL soundness
Every rule in `owlRLRules` SHALL be proven sound against `IsOWL`, and `Derives owlRules g t` SHALL imply `g.OWLEntails (Graph.singleton t)`, with no `sorry` and only Lean's standard axioms.

#### Scenario: Soundness theorem
- **WHEN** the package is built
- **THEN** `owlRules_sound` and `Derives.owl_sound` are theorems, and `#print axioms` shows only `propext`, `Quot.sound` and `Classical.choice`

### Requirement: OWL non-vacuity
There SHALL be kernel-checked evidence, without `native_decide`, that the OWL conditions are satisfiable and not trivial: a model satisfying `IsOWL` of a graph using `owl:inverseOf`, `owl:sameAs`, a someValuesFrom restriction and `owl:differentFrom`, and countermodels for `{p inverseOf q} ⊭ {p equivalentProperty q}`, `{a type C} ⊭ {a sameAs b}` and `{c disjointWith d} ⊭ {c sameAs d}`.

#### Scenario: A model and two countermodels
- **WHEN** the vacuity tests are built
- **THEN** the model theorem and `¬ OWLEntails` theorems for `{p inverseOf q} ⊭ {p equivalentProperty q}` and `{a type C} ⊭ {a sameAs b}` are proven without `native_decide`

#### Scenario: The clash conditions have a model
- **WHEN** the vacuity tests are built
- **THEN** the extended model satisfies `IsOWL` and `{ex:a owl:differentFrom ex:b}`, and `¬ OWLEntails` is proven for `{c owl:disjointWith d} ⊭ {c owl:sameAs d}`, without `native_decide`

#### Scenario: The list conditions have a model
- **WHEN** the vacuity tests are built after `add-list-rule-expansion`
- **THEN** the model satisfies the seven list fields of `OWLConds`, and `¬ OWLEntails` is proven for `{c owl:unionOf (d e)} ⊭ {c rdfs:subClassOf d}`, without `native_decide`

### Requirement: OWL 2 RL clash rules
`owlClashRules` SHALL encode, as `ClashRule` values, the fixed-arity OWL 2 Profiles §4.3 rules with conclusion `false`: `eq-diff1`, `prp-irp`, `prp-asyp`, `prp-pdw`, `prp-npa1`, `prp-npa2`, `cls-nothing2`, `cls-com`, `cls-maxc1`, `cls-maxqc1`, `cls-maxqc2` and `cax-dw`, in the specification's body order. `eq-diff2`, `eq-diff3`, `prp-adp` and `cax-adc` SHALL come from `listClashRules g`. `dt-not-type` SHALL be a simplification.

#### Scenario: The twelve clash rules are present
- **WHEN** `owlClashRules` is listed
- **THEN** it has twelve rules with the names above, and each body matches OWL 2 Profiles Tables 4–6

#### Scenario: An irreflexive self-loop clashes
- **WHEN** a clash certificate uses `prp-irp` on `ex:parentOf rdf:type owl:IrreflexiveProperty` and `ex:a ex:parentOf ex:a`
- **THEN** `checkClash owlRules owlClashRules` accepts it

#### Scenario: All-different individuals clash with sameAs
- **WHEN** a clash certificate uses `eq-diff2-3-1-2` on `_:d a owl:AllDifferent ; owl:members (ex:a ex:b ex:c)` and `ex:a owl:sameAs ex:b`
- **THEN** `checkClash (owlRulesFor g) (owlClashRulesFor g)` accepts it, and `checkClash owlRules owlClashRules` rejects it

### Requirement: OWL clash soundness
Every rule in `owlClashRules` SHALL be proven sound against `OWLCore` as a `ClashRule`, with no `sorry` and only Lean's standard axioms, and `owlClashRules_sound` SHALL collect them.

#### Scenario: Clash soundness theorem
- **WHEN** the package is built
- **THEN** `owlClashRules_sound : ∀ r ∈ owlClashRules, r.SoundIn OWLCore` is a theorem, and `#print axioms` shows only `propext`, `Quot.sound` and `Classical.choice`

### Requirement: Full OWL conditions
`leanrdf-owl` SHALL define `OWLCondsFull`, with one field per subsection 5.1–5.6 and 5.8–5.15 of OWL 2 RDF-Based Semantics, each a structure with one field per table row, "iff" rows as `↔`, sequences through `ListOf`, counts through `AtMost` and `AtLeast`, and a field `numbers` giving `nni k` and `boolTrue` defined, pairwise distinct values. It SHALL define `DInterp.IsOWLFull` and `Graph.OWLFullEntails`.

#### Scenario: Domains are extensional
- **WHEN** an interpretation satisfies `IsOWLFull`, `p ∈ IP`, `c ∈ IC`, and every subject of `IEXT(p)` is in `ICEXT(c)`
- **THEN** a lemma gives `⟨p, c⟩ ∈ IEXT(I(rdfs:domain))`

#### Scenario: Exact cardinality
- **WHEN** an interpretation satisfies `IsOWLFull`, `⟨r, n⟩ ∈ IEXT(I(owl:cardinality))` with `I.IL (nni 2) = some n`, `⟨r, p⟩ ∈ IEXT(I(owl:onProperty))` and `x ∈ ICEXT(r)`
- **THEN** a lemma gives `AtMost I p x 2 ∧ AtLeast I p x 2`

#### Scenario: Union members are classes
- **WHEN** an interpretation satisfies `IsOWLFull`, `⟨z, l⟩ ∈ IEXT(I(owl:unionOf))` and `l` denotes `c₁ … cₙ`
- **THEN** a lemma gives `z ∈ IC` and `cₖ ∈ IC` for every `k`, with no hypothesis that the `cₖ` are classes

#### Scenario: Cardinality literals are distinct
- **WHEN** an interpretation satisfies `IsOWLFull`
- **THEN** `I.IL (nni 2)` and `I.IL (nni 3)` are both defined and differ

#### Scenario: Enumerations are exact
- **WHEN** an interpretation satisfies `IsOWLFull`, `⟨c, l⟩ ∈ IEXT(I(owl:oneOf))` and `l` denotes `y₁ … yₙ`
- **THEN** a lemma gives `y ∈ ICEXT(c) ↔ y ∈ [y₁, …, yₙ]` for every `y`

### Requirement: Full conditions imply the rule conditions
`OWLCondsFull.toOWLConds` SHALL prove that an RDFS interpretation satisfying `OWLCondsFull` satisfies `OWLConds`. `Graph.OWLEntails.toFull` SHALL prove that `g.OWLEntails q` implies `g.OWLFullEntails q`. Both SHALL be axiom-clean. A field of `OWLConds` that does not follow SHALL be corrected, never assumed.

#### Scenario: The implication is a theorem
- **WHEN** the package is built
- **THEN** `OWLCondsFull.toOWLConds : I.IsRDFS → OWLCondsFull I.toSimpleInterp → OWLConds I.toSimpleInterp` is a theorem, with no `sorry`

#### Scenario: Rule soundness lifts to the full conditions
- **WHEN** `Derives owlRules g t` holds
- **THEN** `g.OWLFullEntails (Graph.singleton t)` is obtained from `Derives.owl_sound` and `Graph.OWLEntails.toFull`

#### Scenario: Full-condition theorems are axiom-clean
- **WHEN** the axioms of `OWLCondsFull.toOWLConds`, `DInterp.IsOWLFull.toIsOWL` and `Graph.OWLEntails.toFull` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

### Requirement: Full OWL non-vacuity
There SHALL be kernel-checked evidence, without `native_decide`, that `OWLCondsFull` is satisfiable and does not collapse entailment: `fullModel_isOWLFull`, an interpretation satisfying `IsOWLFull` and a graph using `owl:sameAs`, `owl:inverseOf`, `owl:unionOf` and `owl:maxCardinality`, and a proof of one `¬ OWLFullEntails`.

#### Scenario: A model of the full conditions
- **WHEN** the full-condition tests are built
- **THEN** `fullModel_isOWLFull` is a theorem, proven without `native_decide`

#### Scenario: A non-entailment under the full conditions
- **WHEN** the full-condition tests are built
- **THEN** `¬ OWLFullEntails` is proven for `{ex:a rdf:type ex:C}` and `{ex:a owl:sameAs ex:b}`, without `native_decide`

### Requirement: List rule templates
`leanrdf-owl` SHALL define `ListTemplate` and `ListClashTemplate` as data, with `instance n s` building a `Rule` or `ClashRule` for list length `n` and selection `s`. It SHALL provide templates for `prp-spo2`, `prp-key`, `cls-int1`, `cls-int2`, `cls-uni`, `cls-oo`, `scm-int`, `scm-uni`, `prp-adp`, `cax-adc`, `eq-diff2` and `eq-diff3`, each instance matching the whole list down to `rdf:nil`.

#### Scenario: An instance is the specification's rule
- **WHEN** the `cls-int2` template is instantiated for length 4 and member 3
- **THEN** the rule is named `cls-int2-4-3`, its body is `?c owl:intersectionOf ?l#1`, the eight list triples down to `rdf:nil` and `?y rdf:type ?c`, and its head is `?y rdf:type ?e#3`

#### Scenario: Pair templates select ordered pairs
- **WHEN** the selections of `eq-diff2` at length 4 are listed
- **THEN** they are the six pairs `i < j`, and the instance for `(1, 3)` is named `eq-diff2-4-1-3`

#### Scenario: The static chain rules are instances
- **WHEN** `prpSpo2T_instance_two` and `prpSpo2T_instance_three` are checked
- **THEN** the `prp-spo2` instances at 2 and 3 are `prpSpo2Two` and `prpSpo2Three`, by `rfl`

### Requirement: List rule expansion
`listLengths g` SHALL return the lengths of the well-formed lists of `g` reached from the object of `owl:propertyChainAxiom`, `owl:hasKey`, `owl:intersectionOf`, `owl:unionOf`, `owl:oneOf`, `owl:members` or `owl:distinctMembers`. `listRules g` and `listClashRules g` SHALL be the instances at those lengths, up to `maxListLength` (64) and, for pair templates, `maxPairListLength` (16), minus pairs a static rule covers.

#### Scenario: A key over three properties
- **WHEN** `g` has `ex:Person owl:hasKey (ex:name ex:born ex:place)` and two persons that agree on the three properties
- **THEN** `listRules g` contains `prp-key-3`, and a certificate deriving `ex:a owl:sameAs ex:b` with it is accepted by `checkQuery (owlRulesFor g)`

#### Scenario: Malformed lists give no length
- **WHEN** a list node has two `rdf:first` values, a cycle, or no `rdf:nil` at the end
- **THEN** `listLengths` does not report a length for it, and no instance is generated for it

#### Scenario: Static lengths are not duplicated
- **WHEN** `g` has a property chain of two properties
- **THEN** `listRules g` has no rule named `prp-spo2-2`, and `owlRulesFor g` has exactly one

#### Scenario: Over the cap
- **WHEN** `g` has an `owl:AllDifferent` with 20 members
- **THEN** `listClashRules g` has no `eq-diff2-20-*` rule, and the skipped length is reported

#### Scenario: Generated names are unique
- **WHEN** `owlRulesFor g` is built for the template test graph with lists of lengths 1 to 6
- **THEN** its rule names have no duplicate

### Requirement: List rule soundness
`ListTemplate.instance_sound` and `ListClashTemplate.instance_sound` SHALL prove every instance of every template, for every length and selection, sound against `OWLCore`. `listRules_sound`, `elListRules_sound` and `listClashRules_sound` SHALL hold for every graph. `Derives.owlFor_sound_graph` and `checkClash_sound_owlFor` SHALL give OWL entailment and inconsistency for `owlRulesFor g`. All SHALL be axiom-clean.

#### Scenario: Soundness for every length
- **WHEN** the package is built
- **THEN** `ListTemplate.instance_sound : ∀ t ∈ owlListTemplates ++ elListTemplates, ∀ n s, s ∈ t.selections n → (t.instance n s).SoundIn OWLCore` is a theorem, with no `sorry`

#### Scenario: The generator is not trusted
- **WHEN** `listRules_sound` is stated
- **THEN** it is `∀ g, ∀ r ∈ listRules g, r.SoundIn OWLCore`, proven from membership in the template instances, with no hypothesis on `listLengths`

#### Scenario: List theorems are axiom-clean
- **WHEN** the axioms of `ListTemplate.instance_sound`, `ListClashTemplate.instance_sound`, `listRules_sound`, `listClashRules_sound`, `Derives.owlFor_sound_graph` and `checkClash_sound_owlFor` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: A list clash is an inconsistency
- **WHEN** a clash certificate uses `cax-adc-3-1-3` on `_:x a owl:AllDisjointClasses ; owl:members (ex:Cat ex:Dog ex:Fish)` and `ex:tom a ex:Cat, ex:Fish`
- **THEN** `checkClash (owlRulesFor g) (owlClashRulesFor g)` accepts it, and `checkClash_sound_owlFor` gives that no OWL interpretation satisfies `g`
