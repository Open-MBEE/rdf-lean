# owl-el Specification

## Purpose
TBD - created by archiving change add-owl-el. Update Purpose after archive.

## Requirements

### Requirement: Intersection condition
`OWLConds` SHALL include the OWL 2 RDF-Based condition for `owl:intersectionOf` over sequences built from `rdf:first` and `rdf:rest`, with lemmas for sequences of two and three classes.

#### Scenario: Two-element intersection
- **WHEN** `⟨x, l⟩ ∈ IEXT(owl:intersectionOf)` and `l` denotes the sequence `a, b`
- **THEN** a lemma gives `ICEXT(x) = ICEXT(a) ∩ ICEXT(b)`

### Requirement: EL completion rules
`elRules` SHALL encode `el-int-e1`, `el-int-e2`, `el-int-e1-3`, `el-int-e2-3`, `el-int-e3`, `el-int-i2`, `el-int-i3`, `el-ex`, `el-ex-sub` and `el-ex-bot` over the RDF encoding of intersections and existential restrictions, and `owlELRules` SHALL be `owlRules ++ elRules`.

#### Scenario: Existential monotonicity
- **WHEN** a certificate derives `:Hand ⊑ :R2` from `:Hand ⊑ :R1`, `:R1 = ∃:hasPart.:Thumb`, `:Thumb ⊑ :Finger` and `:R2 = ∃:hasPart.:Finger` with `el-ex`
- **THEN** the checker accepts it under `owlELRules`

#### Scenario: Intersection patterns with caller-chosen list nodes
- **WHEN** `Build.int2` or `Build.int3` is given names for its list-node variables
- **THEN** its patterns are the `owl:intersectionOf` triple and the `rdf:first` and `rdf:rest` triples over exactly those nodes, ending in `rdf:nil`

#### Scenario: Two intersection patterns share no variable
- **WHEN** two `Build.int2` patterns are built with different class and list-node names
- **THEN** no variable occurs in both

### Requirement: EL soundness
Every rule in `elRules` SHALL be proven sound against `IsOWL`, and `Derives owlELRules g t` SHALL imply `g.OWLEntails (Graph.singleton t)`, with no `sorry` and only Lean's standard axioms.

#### Scenario: Soundness theorem
- **WHEN** the package is built
- **THEN** `elRules_sound` and `Derives.el_sound` are theorems, and `#print axioms` shows only `propext`, `Quot.sound` and `Classical.choice`

### Requirement: Certified classification
`lake exe leanrdf-classify ONTOLOGY` SHALL saturate the ontology with Elpi under `owlELRules`, certify every derived subsumption between named classes, and print the hierarchy using only certified subsumptions. It SHALL exit with 0 when every derived subsumption is certified, 2 when a certificate is rejected and 3 on an input error.

#### Scenario: The example ontology
- **WHEN** `leanrdf-classify` runs on `examples/el-ontology.ttl`
- **THEN** it prints exactly the hand-computed subsumptions, each certified, and exits with 0

#### Scenario: A subsumption through an intersection and an existential
- **WHEN** the example defines `:Parent ≡ :Person ⊓ ∃:hasChild.:Person` and states `:Mother ⊑ :Woman ⊓ ∃:hasChild.:Person` and `:Woman ⊑ :Person`
- **THEN** `:Mother ⊑ :Parent` is derived and certified

### Requirement: Intersections of any length
`elListRules g` SHALL add the instances of the `el-int-e` and `el-int-i` templates for every intersection length `n` of `g` other than 2 and 3, up to `maxListLength`: `el-int-e-n-i` derives `C ⊑ Aᵢ` from `C ⊑ A₁ ⊓ … ⊓ Aₙ`, and `el-int-i-n` derives `C ⊑ A₁ ⊓ … ⊓ Aₙ` from every `C ⊑ Aₖ`. `owlELRulesFor g` SHALL be `owlELRules ++ listRules g ++ elListRules g`.

#### Scenario: A four-way intersection classifies
- **WHEN** the ontology has `:Q ≡ :A ⊓ :B ⊓ :C ⊓ :D` and `:X ⊑ :A`, `:X ⊑ :B`, `:X ⊑ :C`, `:X ⊑ :D`
- **THEN** `:X ⊑ :Q` is derived with `el-int-i-4`, and `leanrdf-classify` certifies it under the `el` regime

#### Scenario: Elimination from a four-way intersection
- **WHEN** the ontology has `:X ⊑ :Q` and `:Q owl:intersectionOf (:A :B :C :D)`
- **THEN** `el-int-e-4-1` to `el-int-e-4-4` derive `:X ⊑ :A` to `:X ⊑ :D`, and each certificate is accepted by `checkQuery (owlELRulesFor g)`

#### Scenario: The ten static EL rules stay
- **WHEN** `elRules` is listed after this change
- **THEN** it is the same ten rules, and `elListRules g` has no instance of length 2 or 3
