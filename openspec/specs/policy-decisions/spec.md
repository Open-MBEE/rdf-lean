# policy-decisions Specification

## Purpose

Decisions on an agent's tool calls against an ODRL-style policy base: PERMIT, DENY and INCONSISTENT are each a theorem about the decision graph, with evidence the verified checkers accept.

## Requirements

### Requirement: Policy vocabulary
The vocabulary SHALL be in the namespace `https://volland.github.io/rdf-lean/ns/policy#` (`pol:`). It SHALL define the rule classes `pol:Permission` and `pol:Prohibition`, the properties `pol:assignee`, `pol:action`, `pol:target` and `pol:purpose`, each of whose values is a class, and the class `pol:AnyPurpose`. The vocabulary SHALL be published as a Turtle file in the package and in the example.

#### Scenario: A permission in the vocabulary
- **WHEN** `ex:p1 a pol:Permission ; pol:assignee ex:Staff ; pol:action ex:Read ; pol:target ex:DesignDoc ; pol:purpose pol:AnyPurpose .` is read
- **THEN** it is one permission rule with those four classes

### Requirement: Value class vocabulary
The vocabulary SHALL define the class `pol:ValueClass`, the properties `pol:onProperty`, `pol:operator` and `pol:value`, and the six operators `pol:lt`, `pol:le`, `pol:eq`, `pol:ne`, `pol:ge` and `pol:gt`, the operators of `CmpOp`.

#### Scenario: A value class in the vocabulary
- **WHEN** `ex:Cleared a pol:ValueClass ; pol:onProperty ex:clearance ; pol:operator pol:ge ; pol:value 3 .` is read
- **THEN** it is one value class: the subjects of `ex:clearance` whose value is at least 3

### Requirement: Well-formed policies
A policy base SHALL be validated with the proven SHACL validator against the package's policy shapes before any decision. The shapes require that every `pol:Permission` and `pol:Prohibition` has exactly one IRI value for each of `pol:assignee`, `pol:action`, `pol:target` and `pol:purpose`, and that no `pol:` property is the subject or the object of `rdfs:subPropertyOf`. A non-conforming base SHALL be an input error that carries the SHACL report.

#### Scenario: A rule with two targets is rejected
- **WHEN** a permission has `pol:target ex:DesignDoc, ex:Payroll`
- **THEN** `leanrdf-policy` exits 3 and reports a `sh:MaxCountConstraintComponent` result for that rule

### Requirement: Well-formed value classes
The policy shapes SHALL require that every subject of `pol:onProperty`, `pol:operator` or `pol:value` has exactly one IRI `pol:onProperty`, exactly one `pol:operator` among the six operators, and exactly one literal `pol:value`. A `pol:value` without a value in a recognized datatype (`xsd:string`, `xsd:integer`, `xsd:decimal`, `xsd:boolean`, `xsd:dateTime`) SHALL be an input error.

#### Scenario: An unknown operator is rejected
- **WHEN** a value class has `pol:operator ex:about`
- **THEN** `leanrdf-policy` exits 3 and reports a `sh:InConstraintComponent` result for that class

### Requirement: Requests and decision graphs
A request SHALL be an agent, an action, a target and a purpose, each an IRI. Its decision graph SHALL be the union of the policy base, the data, the triple `purpose rdf:type pol:AnyPurpose`, and the value facts of that union (see *Value constraints*). The data SHALL NOT mention any `pol:` IRI, so that rules and value classes come from the policy base only; data that does SHALL be an input error.

#### Scenario: The decision graph types the purpose
- **WHEN** the request `(ex:ada, ex:read, ex:spec42, ex:review)` is built over a policy base and data
- **THEN** its decision graph contains `ex:review rdf:type pol:AnyPurpose`

#### Scenario: Data cannot grant
- **WHEN** the data contains `ex:mine a pol:Permission`
- **THEN** `leanrdf-policy decide` exits 3 and names the triple

### Requirement: Value constraints
For a value class `C` with `pol:onProperty p`, `pol:operator op` and `pol:value v` in a graph `g`, the value facts of `g` SHALL contain `x rdf:type C` for exactly the triples `x p o` of `g` such that `Guard.valueCompare op` holds of `o` and `v`: both have values in the recognized datatypes, which stand in `op` under `DValue.Lt`. They SHALL be computed with `Guard.check`, and `mem_valueFacts` SHALL state their meaning. Only asserted triples of `p` are compared.

#### Scenario: A clearance level makes an agent cleared
- **WHEN** the data has `ex:bob ex:clearance 4` and `ex:ada ex:clearance 2`, and the policy base has the value class `ex:Cleared` above
- **THEN** the decision graph contains `ex:bob rdf:type ex:Cleared` and not `ex:ada rdf:type ex:Cleared`

#### Scenario: Numbers compare by value
- **WHEN** a value class requires `pol:ge 18` and the data has `ex:cy ex:age "18.0"^^xsd:decimal`
- **THEN** the decision graph contains `ex:cy rdf:type` that class

#### Scenario: A dateTime constraint
- **WHEN** a value class requires `pol:gt "2026-12-01T00:00:00Z"^^xsd:dateTime` on `ex:validUntil` and the data has `ex:key1 ex:validUntil "2027-01-01T00:00:00Z"^^xsd:dateTime` and `ex:key2 ex:validUntil "2026-06-01T00:00:00Z"^^xsd:dateTime`
- **THEN** the decision graph types `ex:key1` with that class and not `ex:key2`

#### Scenario: A literal without a value is never compared
- **WHEN** the data has `ex:dan ex:clearance "high"^^xsd:integer`
- **THEN** the decision graph does not contain `ex:dan rdf:type ex:Cleared`

### Requirement: Match patterns
For a rule kind `K` and a request `(a, x, t, u)`, the match pattern SHALL be the query graph `_:r rdf:type K . _:r pol:assignee _:ca . a rdf:type _:ca . _:r pol:action _:cx . x rdf:type _:cx . _:r pol:target _:ct . t rdf:type _:ct . _:r pol:purpose _:cu . u rdf:type _:cu .` A rule of kind `K` SHALL be said to apply to the request exactly when the decision graph RDFS-entails the pattern.

#### Scenario: A permission applies through a class hierarchy
- **WHEN** the data has `ex:ada rdf:type ex:Lecturer`, `ex:Lecturer rdfs:subClassOf ex:Staff`, `ex:read rdf:type ex:Read` and `ex:spec42 rdf:type ex:DesignDoc`, and the policy base has the permission above
- **THEN** a certificate for the permission pattern of `(ex:ada, ex:read, ex:spec42, ex:review)`, found by an untrusted finder, is accepted by `checkQuery rdfsRules`

### Requirement: Decision function
`decide` SHALL return:
- `inconsistent` when a supplied clash certificate is accepted on the decision graph;
- otherwise `deny` when a supplied certificate for the prohibition pattern is accepted;
- otherwise `permit` when a supplied certificate for the permission pattern is accepted and a supplied countermodel for the prohibition pattern is accepted;
- otherwise `notDecided`, with the reason for each missing or rejected piece of evidence.

#### Scenario: Permit with a countermodel
- **WHEN** the request above is decided with the permission certificate and a countermodel for the prohibition pattern
- **THEN** `decide` returns `permit`

#### Scenario: Prohibition overrides permission
- **WHEN** the policy base also has `ex:n1 a pol:Prohibition ; pol:assignee ex:Contractor ; pol:action ex:Read ; pol:target ex:DesignDoc ; pol:purpose pol:AnyPurpose`, `ex:ada` is also an `ex:Contractor`, and a prohibition certificate and the permission certificate are both supplied
- **THEN** `decide` returns `deny`

#### Scenario: Missing absence evidence is not a permit
- **WHEN** only the permission certificate is supplied
- **THEN** `decide` returns `notDecided` with the reason `no countermodel for the prohibition pattern`

### Requirement: Evidence envelopes
A supplied certificate or countermodel that carries an envelope SHALL be accepted only when the envelope matches the decision graph, the pattern, `rdfsRules` and the regime `rdfs`; one without an envelope is checked alone.

#### Scenario: Evidence for another graph is rejected
- **WHEN** a certificate whose envelope was written for other data is supplied as the permission certificate
- **THEN** `decide` returns `notDecided` with the reason that the permission certificate was rejected for a graph digest mismatch

### Requirement: Decision soundness
`decide_permit_sound` SHALL prove that `permit` implies that the decision graph RDFS-entails the permission pattern and not the prohibition pattern. `decide_deny_sound` SHALL prove that `deny` implies that it RDFS-entails the prohibition pattern. `permit_consistent` SHALL prove that `permit` implies that it has an RDFS model, and `decide_inconsistent_sound` that `inconsistent` implies it has none. They SHALL use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

#### Scenario: Decision theorems are axiom-clean
- **WHEN** the axioms of `decide_permit_sound`, `decide_deny_sound`, `permit_consistent` and `decide_inconsistent_sound` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: A permit is a theorem about the example
- **WHEN** the example's permit evidence is checked in a Lean test with `native_decide`
- **THEN** a theorem `Allowed g R` is obtained for the example's decision graph and request

### Requirement: Evidence from the decision procedure
`findEvidence` SHALL compute the evidence of a request with `decideEntailment .rdfs` of `leanrdf-decide`, on the prohibition pattern first and, when it is refuted, on the permission pattern. `decideAuto` SHALL be `decide` on that evidence, so that its outcomes have the theorems of *Decision soundness*.

#### Scenario: The example's requests are decided
- **WHEN** `decideAuto` runs on each request of the guard example
- **THEN** both patterns of each request are in the fragment, and the outcomes are `permit`, `deny`, `notDecided` and `permit`, as the recorded runs show

### Requirement: Decisions within the fragment
When both patterns are in the fragment of `decideEntailment` over the decision graph, `decideAuto_total` SHALL prove that the outcome of `decideAuto` is `permit`, `deny`, `inconsistent`, or `notDecided` with neither pattern entailed, and `allowed_iff_permit` SHALL prove that `Allowed` holds exactly when it is `permit`. Both SHALL use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

#### Scenario: The decision is total in the fragment
- **WHEN** the axioms of `decideAuto_total` and `allowed_iff_permit` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

### Requirement: Policy command line
`leanrdf-policy decide` (`--policies`, `--data`, the request, and the evidence `--permit`, `--absence`, `--deny`, `--clash`; `--axioms`) SHALL validate the policy base, check the data, run `decide`, print the decision with its theorem, and exit 0 permit, 1 not decided, 2 evidence rejected, 3 input error, 4 inconsistent or 5 deny. `--json` SHALL write `{decision, verdict, exit, theorem, reasons}`; `verdict` is `proven`, `refuted`, `unknown`, `inconsistent`, `rejected` or `input-error`.

#### Scenario: JSON decision for a deny
- **WHEN** the prohibition example is decided with `--json`
- **THEN** the output has `"decision": "deny"`, `"verdict": "refuted"`, `"exit": 5` and `"theorem": "decide_deny_sound"`

#### Scenario: A decision under domain rules
- **WHEN** a request is decided with `--axioms rules.n3` and evidence found under them
- **THEN** the decision names `decide_permit_sound_under`, `decide_deny_sound_under` or `decide_inconsistent_sound_under`, and the JSON lists the axioms

### Requirement: Finder commands
`leanrdf-policy patterns` SHALL write the two match patterns of a request as N-Triples, and `leanrdf-policy graph` its decision graph, for finders. An IRI argument SHALL be `<iri>`, an absolute IRI, or a prefixed name with the prefix `pol:`, `rdf:`, `rdfs:`, `xsd:`, `ex:` (`http://example.org/`) or one given with `--prefix p=IRI`.

#### Scenario: Patterns for finders
- **WHEN** `leanrdf-policy patterns --agent ex:ada --action ex:read --target ex:spec42 --purpose ex:review` is run
- **THEN** it writes the permission and prohibition patterns, each with nine triples

#### Scenario: Decision graph for finders
- **WHEN** `leanrdf-policy graph` is run for a request over the example's policy base and data
- **THEN** it writes the decision graph, with the purpose triple and the value facts, and a certificate found over that output is accepted by `leanrdf-policy decide`

### Requirement: ODRL mapping
The package documentation SHALL include a table that maps each `pol:` term to its ODRL 2.2 counterpart, value classes included, and SHALL list the ODRL features that are not covered: duties, refinements, logical constraints, conflict strategies, and constraints other than purpose and the comparison of an asserted attribute with a constant.

#### Scenario: The mapping table is published
- **WHEN** `site/content/docs/policy.md` is built
- **THEN** it contains the mapping table and the list of features that are not covered

### Requirement: Tool-call guard example
`examples/policy-guard/` SHALL hold a policy base, data, and a guard script that, for a tool call, writes the request's patterns and decision graph, runs an untrusted finder for the evidence (`leanrdf-decide --evidence`, or the Elpi finders), calls `leanrdf-policy decide`, and runs the tool only on exit 0. Recorded runs SHALL cover permit, deny, not decided, and a permit through a value class; `scripts/examples.sh` SHALL check them.

#### Scenario: The guard blocks a prohibited call
- **WHEN** the guard is run for `ex:ada` reading `ex:payroll`, which a prohibition covers
- **THEN** the tool is not run, the guard prints the deny decision and its certificate, and the recorded output matches

#### Scenario: The guard runs a permitted call
- **WHEN** the guard is run for `ex:ada` reading `ex:spec42`
- **THEN** the tool is run once, and the recorded output shows the permit decision with `decide_permit_sound`

#### Scenario: The guard treats not decided as a refusal
- **WHEN** the guard is run for `ex:ada` writing `ex:spec42`, which no permission covers
- **THEN** the tool is not run, and the recorded output shows the not-decided decision with its reasons

#### Scenario: A value class grants a call
- **WHEN** the guard is run for `ex:bob`, whose clearance is 4, reading the audit report `ex:q3` for `ex:audit`
- **THEN** the tool is run once, and the recorded output shows the permit decision
