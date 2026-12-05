# owl-rl Specification

## Purpose
TBD - created by archiving change add-owl-rl. Update Purpose after archive.

## Requirements

### Requirement: OWL conditions
`leanrdf-owl` SHALL define `OWLConds` over an RDFS interpretation, transcribing the OWL 2 RDF-Based Semantics §5 conditions for the vocabulary that the included rules and clash rules use, one field per condition, and `IsOWL` and `Graph.OWLEntails` from them. Since `add-inconsistency-certificates`, the fields SHALL include `owl:disjointWith`, `owl:complementOf` (the disjointness half), `owl:propertyDisjointWith`, `owl:differentFrom`, irreflexive and asymmetric properties, negative property assertions with a target individual and with a target value, and (qualified) cardinality zero. Every omitted condition SHALL be listed as a soundness-neutral simplification.

#### Scenario: sameAs is identity
- **WHEN** an interpretation satisfies `IsOWL`
- **THEN** `⟨x, y⟩ ∈ IEXT(I(owl:sameAs))` holds exactly when `x = y`, as a lemma

#### Scenario: differentFrom excludes identity
- **WHEN** an interpretation satisfies `IsOWL` and `⟨x, y⟩ ∈ IEXT(I(owl:differentFrom))`
- **THEN** `x ≠ y`, as a lemma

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
`OWLConds` SHALL include the condition of OWL 2 RDF-Based Semantics §5.11 for `owl:propertyChainAxiom`, in its "only if" direction and for a non-empty sequence of properties of any length: the property with the axiom contains the composition of the extensions of the properties of the sequence. `owlRLDerivationRules` SHALL include `prp-spo2` of OWL 2 Profiles §4.3 for chains of two and of three properties, as the rules `prp-spo2-2` and `prp-spo2-3`, each proven sound against `OWLCore`. Longer chains have no rule.

#### Scenario: A chain of two properties derives
- **WHEN** a certificate derives `e :attributedTo ag` from `e :qualifiedAttribution _:q`, `_:q :agent ag` and `:attributedTo owl:propertyChainAxiom (:qualifiedAttribution :agent)` with `prp-spo2-2`
- **THEN** the checker accepts it under `owlRules`, and rejects the same certificate with subject and object exchanged

#### Scenario: A chain of three properties derives
- **WHEN** a certificate derives `a :uncleInLaw d` from `a :spouse b`, `b :parent c`, `c :brother d` and `:uncleInLaw owl:propertyChainAxiom (:spouse :parent :brother)` with `prp-spo2-3`
- **THEN** the checker accepts it under `owlRules`; it rejects steps whose properties are in another order than the list, and every use of `prp-spo2-2` on that list

### Requirement: OWL soundness
Every rule in `owlRLRules` SHALL be proven sound against `IsOWL`, and `Derives owlRules g t` SHALL imply `g.OWLEntails (Graph.singleton t)`, with no `sorry` and only Lean's standard axioms.

#### Scenario: Soundness theorem
- **WHEN** the package is built
- **THEN** `owlRules_sound` and `Derives.owl_sound` are theorems, and `#print axioms` shows only `propext`, `Quot.sound` and `Classical.choice`

### Requirement: OWL non-vacuity
There SHALL be kernel-checked evidence that the OWL conditions, including those added for the clash rules, are satisfiable and not trivial: an interpretation satisfying `IsOWL` and a graph using `owl:inverseOf`, `owl:sameAs` and a someValuesFrom restriction, and at least two non-entailments proven by countermodels. Since `add-inconsistency-certificates`, there SHALL also be a model of a graph using `owl:differentFrom`, and a countermodel for `{c owl:disjointWith d} ⊭ {c owl:sameAs d}`.

#### Scenario: A model and two countermodels
- **WHEN** the vacuity tests are built
- **THEN** the model theorem and `¬ OWLEntails` theorems for `{p inverseOf q} ⊭ {p equivalentProperty q}` and `{a type C} ⊭ {a sameAs b}` are proven without `native_decide`

#### Scenario: The clash conditions have a model
- **WHEN** the vacuity tests are built after this change
- **THEN** the extended model satisfies `IsOWL` and `{ex:a owl:differentFrom ex:b}`, and `¬ OWLEntails` is proven for `{c owl:disjointWith d} ⊭ {c owl:sameAs d}`, without `native_decide`

### Requirement: OWL 2 RL clash rules
`owlClashRules` SHALL encode, as `ClashRule` values, the OWL 2 RL/RDF rules of OWL 2 Profiles §4.3 that have a fixed number of premises and conclusion `false`: `eq-diff1`, `prp-irp`, `prp-asyp`, `prp-pdw`, `prp-npa1`, `prp-npa2`, `cls-nothing2`, `cls-com`, `cls-maxc1`, `cls-maxqc1`, `cls-maxqc2` and `cax-dw`, each with the body of the specification in its order. `eq-diff2`, `eq-diff3`, `prp-adp`, `cax-adc` and `dt-not-type` SHALL be listed as simplifications.

#### Scenario: The twelve clash rules are present
- **WHEN** `owlClashRules` is listed
- **THEN** it has twelve rules with the names above, and each body matches OWL 2 Profiles Tables 4–6

#### Scenario: An irreflexive self-loop clashes
- **WHEN** a clash certificate uses `prp-irp` on `ex:parentOf rdf:type owl:IrreflexiveProperty` and `ex:a ex:parentOf ex:a`
- **THEN** `checkClash owlRules owlClashRules` accepts it

### Requirement: OWL clash soundness
Every rule in `owlClashRules` SHALL be proven sound against `OWLCore` as a `ClashRule`, with no `sorry` and only Lean's standard axioms, and `owlClashRules_sound` SHALL collect them.

#### Scenario: Clash soundness theorem
- **WHEN** the package is built
- **THEN** `owlClashRules_sound : ∀ r ∈ owlClashRules, r.SoundIn OWLCore` is a theorem, and `#print axioms` shows only `propext`, `Quot.sound` and `Classical.choice`
