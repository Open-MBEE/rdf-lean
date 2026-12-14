## ADDED Requirements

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
