## ADDED Requirements

### Requirement: Expanded rule lists
Every Elpi entry point that reasons under OWL or EL (`leanrdf-demo --profile owl`, `leanrdf-classify`, the oxilite bridge with `--profile owl`, the benchmark) SHALL build its program with `program (owlRulesFor g)` or `program (owlELRulesFor g)` for its input graph `g`, and search for clashes with `owlClashRulesFor g`. The expansion SHALL be computed in Lean; Elpi SHALL NOT generate rules.

#### Scenario: A union derives in Elpi
- **WHEN** `ex:Pet owl:unionOf (ex:Cat ex:Dog ex:Fish) . ex:tom a ex:Fish .` is saturated under `owlRulesFor g`
- **THEN** the closure contains `ex:tom rdf:type ex:Pet` by `cls-uni-3-3`, and the checker accepts every entry

#### Scenario: Generated clauses load
- **WHEN** `program (owlELRulesFor g)` is built for the template test graph with lists of lengths 1 to 6
- **THEN** every clause typechecks and loads, and each instance yields as many clauses as it has premises

#### Scenario: A list clash is found
- **WHEN** `leanrdf-demo --profile owl` runs on a graph with `owl:AllDifferent` members `(ex:a ex:b)` and `ex:a owl:sameAs ex:b`
- **THEN** it reports the data inconsistent with a clash certificate using `eq-diff2-2-1-2`, which `leanrdf-check` accepts with exit 4
