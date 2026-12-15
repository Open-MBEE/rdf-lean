## ADDED Requirements

### Requirement: Minimal certificates
`Certificate.minimize q c` SHALL keep, renumbered in order, the nodes of `c` that its roots reach through premises; the roots are the nodes concluding an instance of a triple of `q` under the mapping, and the clash premises. It SHALL keep the mapping and the envelope and set the goals to the query roots. The library SHALL prove, axiom-clean, that acceptance is kept (`minimize_accepted`, `minimize_accepted_clash`), the size does not grow, and every node is used (`minimize_used`).

#### Scenario: The theorems of minimization
- **WHEN** the library is built
- **THEN** it proves `minimize_accepted` (for every rule list), `minimize_accepted_clash`, `minimize_length_le` (no more nodes), `minimize_node` (each node has the conclusion and rule of a node of `c`) and `minimize_used` (each node is a goal, a clash premise or a premise of a later node), and claims no smallest certificate over all derivations

#### Scenario: Irrelevant nodes are dropped
- **WHEN** a certificate for `_:who rdf:type ex:C` with three nodes no goal uses is minimized for its query
- **THEN** the result has five nodes with ids 0 to 4, its premises are renumbered, its goal is the last node, and `checkQuery` accepts it

#### Scenario: Minimization keeps acceptance
- **WHEN** the kernel checker accepts a padded certificate
- **THEN** `checkQuery_sound (minimize_accepted (checkQueryK_ok …))` proves the entailment from its minimization, with no evaluation of `minimize`

#### Scenario: Every kept node is used
- **WHEN** a minimized certificate is inspected
- **THEN** every node is a goal or a premise of a later node, and minimizing again keeps the same nodes

#### Scenario: Minimization theorems are axiom-clean
- **WHEN** `#print axioms` runs on `minimize_accepted`, `minimize_accepted_clash`, `minimize_length_le`, `minimize_node` and `minimize_used`
- **THEN** each depends on `propext`, `Classical.choice` and `Quot.sound` only

### Requirement: Faithful explanations
`explanationOf domain q c` SHALL have one step per node of `c` (id, conclusion, rule, premises, kind `fact`, `rule` or `domainRule`), one goal per query triple with the first step concluding its instance, the clash, and the domain rules used. The library SHALL prove `explain_faithful` and `explain_faithful_clash`: for an accepted `c`, every step of the explanation of `c.minimize q` is a node of `c`, its conclusion is `Derives rules g`, and every goal names a step concluding it.

#### Scenario: Steps are the certificate's nodes
- **WHEN** the explanation of a minimized certificate is computed
- **THEN** its step conclusions are the node conclusions in order, facts are `fact`, rule instances `rule`, and the goal names the last step

#### Scenario: Domain rules are assumptions
- **WHEN** a certificate that uses a domain rule `ab` is explained with `domain` `["ab"]`
- **THEN** that step has kind `domainRule` and the assumptions are `["ab"]`

#### Scenario: Faithfulness theorems are axiom-clean
- **WHEN** `#print axioms` runs on `explain_faithful` and `explain_faithful_clash`
- **THEN** each depends on `propext`, `Classical.choice` and `Quot.sound` only
