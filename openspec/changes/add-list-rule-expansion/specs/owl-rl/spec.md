## ADDED Requirements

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

## MODIFIED Requirements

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
