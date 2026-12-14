## ADDED Requirements

### Requirement: Full OWL entailment from OWL verdicts
`checkRegime_owl_full` SHALL prove that an accepted certificate under `owl` or `el` gives `g.OWLFullEntails q`, and `checkRegimeClash_owl_full` that an accepted clash certificate under `owl` or `el` gives that no `DInterp` satisfying `IsOWLFull` satisfies `g`. Both SHALL be axiom-clean. Verdicts, exit codes and theorem names SHALL NOT change.

#### Scenario: An OWL certificate gives full-condition entailment
- **WHEN** `checkRegime .owl` accepts a certificate that uses `prp-trp`
- **THEN** a Lean theorem `g.OWLFullEntails q` is obtained from `checkRegime_owl_full`

#### Scenario: An OWL clash gives full-condition inconsistency
- **WHEN** `checkRegimeClash .owl` accepts the cat-and-dog clash certificate
- **THEN** `¬ ∃ I : DInterp, I.IsOWLFull ∧ I.Satisfies g` is obtained from `checkRegimeClash_owl_full`

#### Scenario: The lifted theorems are axiom-clean
- **WHEN** the axioms of `checkRegime_owl_full` and `checkRegimeClash_owl_full` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`
