## ADDED Requirements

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
