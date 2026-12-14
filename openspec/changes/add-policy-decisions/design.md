## Context

- Query graphs with blank nodes are existential ([[constraints#Entailed blank nodes are existential]]). A certificate carries the instance mapping ([[decisions#Graph queries with instance mappings]]), and `checkQuery_sound` gives `g.RDFSEntails q`.
- `add-countermodels` (F5) adds a checker for finite interpretations whose soundness gives `¬ g.RDFSEntails q`, and whose model satisfies `g`. It covers the simple, RDF and RDFS regimes, not OWL.
- `add-inconsistency-certificates` (F4) adds `clash` certificates, with exit 4.
- The proven SPARQL evaluator computes the SPARQL semantics over a graph exactly, but the RDFS rules are proven sound, not complete. So "no answer over the derived closure" is not "not entailed".
- `add-rdfs-decision-procedure` (V1) adds `leanrdf-decide`: `decideEntailment r g q` returns only evidence the checkers above accept, and `entails_iff_proven` makes it complete on a decidable fragment (`Fragment r g q`, decided by `fragment?`).
- `add-value-comparison-guards` (O1d, on `add-d-entailment` and `add-datatype-rules`) adds `Guard.valueCompare op a b` with `CmpOp` (`lt`, `le`, `eq`, `ne`, `ge`, `gt`), whose meaning is the semantic order `DValue.Lt` of the values of the recognized datatypes, decided by `DValue.compare?` (`Guard.check_iff`).
- ODRL 2.2 is the W3C policy language. Its full model (party and asset collections, refinements, duties, logical constraints, conflict strategies) is far larger than an agent guard needs.

## Goals / Non-Goals

**Goals:**
- Three certified outcomes, each a Lean theorem about a W3C semantics: PERMIT, DENY and INCONSISTENT. NOT DECIDED is the honest fourth.
- Class hierarchies in policies and data work without extra rules.
- Numeric and temporal conditions on the attributes of the request's individuals, through O1d's comparison guards.
- Totality where V1 is complete: inside its fragment, a request is never left undecided by missing evidence.
- A runnable guard that an agent framework can copy.

**Non-Goals:**
- Full ODRL: duties, refinements, logical constraints, `odrl:conflict` strategies. A mapping table is given, but no reader.
- Comparisons of entailed values, arithmetic in constraints, and constraints on the request itself (such as its time). A value class compares an asserted attribute with a constant.
- OWL policies. Countermodels are RDFS-only, so PERMIT is RDFS-only.
- Searching inside the `leanrdf-policy` command. The library's `decideAuto` runs V1's procedure, which only produces checked evidence; the command checks evidence that finders supply.

## Decisions

### Applicability is entailment of a match pattern

For a rule kind `K` (`pol:Permission` or `pol:Prohibition`) and a request `R = (a, x, t, u)`, the pattern is:

```
_:r rdf:type K .
_:r pol:assignee _:ca .  a rdf:type _:ca .
_:r pol:action   _:cx .  x rdf:type _:cx .
_:r pol:target   _:ct .  t rdf:type _:ct .
_:r pol:purpose  _:cu .  u rdf:type _:cu .
```

`Applies g R K := (G_R).RDFSEntails (pattern K R)`, where `G_R = g ∪ {u rdf:type pol:AnyPurpose}`.

- **Alternative rejected:** a new semantics for policies, with its own interpretation. Its decisions would be about a definition only this project uses.
- **Reason:** applicability becomes plain RDFS entailment, so the existing checker and soundness apply unchanged. Hierarchies such as "a Lecturer is Staff" and "read is an access action" come from `rdfs9` and `rdfs11`. Motivated by [[decisions#Graph queries with instance mappings]] and [[constraints#Entailed blank nodes are existential]].

### Absence by countermodel, not by query

PERMIT requires `¬ G_R.RDFSEntails (pattern Prohibition R)`. This is shown by an F5 countermodel: a finite RDFS interpretation that satisfies `G_R` and falsifies the prohibition pattern.

- **Alternative rejected:** run the prohibition pattern as a SPARQL query, with the proven evaluator, over a closure in which every triple is certified. An empty answer proves only that the *closure* has no match. Without a completeness theorem for the rule set, which LeanRDF does not have ([[simplifications#Container axioms only for occurring rdf:_n]] alone breaks it), that is "not derived", not "not entailed". [[decisions#Demo never claims non-entailment]] forbids presenting it as a decision.
- **Reason:** a countermodel gives exactly `¬ entails`, by a checker in the trusted base. Because the model also satisfies `G_R`, `permit_consistent` comes for free: a PERMIT is never the vacuous consequence of an inconsistent policy base.

### Prohibition overrides permission

`decide` checks for DENY first. If a prohibition certificate is accepted, the outcome is DENY, whatever else is supplied. PERMIT needs both a permission certificate and an accepted absence countermodel. Any other combination is NOT DECIDED.

- **Alternative rejected:** permission overrides, or the most specific rule wins. These need a notion of specificity that RDFS does not give.
- **Reason:** for agent guards, the safe default is to refuse. Since a prohibition certificate and an absence countermodel cannot both be accepted (soundness of both checkers), the order changes the outcome only when the evidence is inconsistent. In that case DENY is the safe choice.

### Classes, not individuals, in rules

Every rule property names a class. A grant to one agent uses a class with one member.

- **Alternative rejected:** allow both individuals and classes. Each property would double the number of patterns, and PERMIT would then need a countermodel that refutes all 16 prohibition patterns at once.
- **Reason:** one pattern per kind keeps one certificate and one countermodel per decision. The ODRL mapping turns an `odrl:assignee` party into a singleton class.

### Purpose is the only constraint until datatypes

As first written, the only constraint was `pol:purpose`, a class that the request's purpose must belong to. `pol:AnyPurpose` matches every request, because `G_R` types the purpose with it. Numeric and temporal constraints were to wait for F8. O1d has landed, so *Value classes as computed facts* below adds them; the purpose stays the only constraint on the request itself. The rest is recorded as the simplification *Policy constraints limited to purpose classes and value classes*.

### Value classes as computed facts

A value class `C` (`C pol:onProperty p ; pol:operator op ; pol:value v`) is the class of the subjects `x` of an asserted triple `x p o` whose value stands in `op` to the value of `v`. The decision graph adds its *value facts*:

```
G_R = B ∪ valueFacts B,   B = policies ∪ data ∪ {u rdf:type pol:AnyPurpose}
valueFacts B = { x rdf:type C | C a value class of B, x p o ∈ B, (Guard.valueCompare op (var v) (lit v)).check [v ↦ o] }
```

`mem_valueFacts` states the meaning through `Guard.check_iff`: both literals have values in the recognized datatypes, and the values stand in `op` (`CmpOp.Holds`, over `DValue.Lt`). Rules then name `C` like any class, so the match patterns, the checkers and every theorem below are unchanged, and a permit for "staff with clearance at least 3" is a plain RDFS decision over `G_R`.

- **Alternative rejected:** domain rules with comparison guards, checked with `checkQueryOver_sound_with` under `rdfsRulesOver ds ++ extra`. DENY would work, but PERMIT needs a countermodel over the recognized datatypes that also satisfies the domain rules, and `add-datatype-countermodels` (O1c) has not landed. The decisions would mix two semantics.
- **Alternative rejected:** comparisons inside the match pattern. A pattern is a graph, and RDFS entailment has no comparison.
- **Reason:** the comparison is decided by a proven function whose meaning is the O1d order, and its result enters the graph the decision is about. The facts read asserted triples only, as [[simplifications#Datatype rules see asserted positions only]] does for GrdfD1; this is part of the simplification. Motivated by [[decisions#Comparison guards over exact values]].

### Data cannot mention the policy vocabulary

`leanrdf-policy` rejects data that mentions a `pol:` IRI (exit 3). Rules and value classes come from the policy base, which is validated; the data is often written by the agent the guard is for.

- **Reason:** without it, an agent could add `ex:mine a pol:Permission ; …` to the data and grant itself a tool call. Within the data, no triple can then entail a `pol:` triple: deriving one needs a triple that names a `pol:` IRI, and the shapes keep `pol:` properties out of `rdfs:subPropertyOf`.

### Decisions within the fragment

`findEvidence G R` runs `decideEntailment .rdfs G P⁻`: INCONSISTENT gives the clash certificate, PROVEN the prohibition certificate, REFUTED the absence countermodel, and then `decideEntailment .rdfs G P⁺` gives the permission certificate when it is PROVEN. `decideAuto G R := decideOn G R (findEvidence G R)` is the same `decide` as for supplied evidence, so its soundness is `decide_permit_sound` and the others. On the fragment of both patterns, V1's `decideEntailment_complete` and `entails_iff_proven` give:

```lean
theorem decideAuto_total (h⁺ : Fragment .rdfs G (pattern .permission R))
    (h⁻ : Fragment .rdfs G (pattern .prohibition R)) :
    decideAuto G R = .permit ∨ decideAuto G R = .deny ∨ decideAuto G R = .inconsistent ∨
    ∃ rs, decideAuto G R = .notDecided rs ∧ ¬ Applies G .permission R ∧ ¬ Applies G .prohibition R
theorem allowed_iff_permit (h⁺ …) (h⁻ …) : Allowed G R ↔ decideAuto G R = .permit
```

So in the fragment NOT DECIDED means that no rule applies, which a guard reads as a refusal by default, and a request is allowed exactly when it is permitted.

- **Alternative rejected:** a search command in `leanrdf-policy`. The guard runs `leanrdf-decide --evidence` as its finder instead, and the command stays a checker.
- **Reason:** totality is a theorem about the library, and the command checks the same evidence whoever found it. Motivated by [[decisions#Elpi finds, Lean checks]].

### A pruned query search in the countermodel checker

The prohibition pattern has five blank nodes. V1's candidate model of the example has 62 resource sorts, so `checkCountermodel` enumerated 62⁵ ≈ 9·10⁸ assignments, over two minutes for one permit. `countermodelFailure` now drops a partial assignment as soon as a query triple whose blank nodes are all assigned is false under it (`firstAssignmentP`), in the same order, so the first satisfying assignment is the same one. `firstAssignmentP_eq` proves the pruned search equal to the full one, so `countermodelFailure_eq_spec` and every countermodel theorem are unchanged. The budget still bounds the full number of assignments; `decide` gives a supplied countermodel the budget `P.searchSize` of the pattern unless one is set.

- **Reason:** a decision in milliseconds instead of minutes, with the trusted specification unchanged. Refines [[decisions#Exhaustive sort search for the query]].

### Well-formed policies by SHACL

`policy-shapes.ttl` requires that every `pol:Permission` and `pol:Prohibition` has exactly one `pol:assignee`, `pol:action`, `pol:target` and `pol:purpose`, each an IRI, and that a value class has exactly one IRI `pol:onProperty`, one of the six operators and one literal `pol:value`. `leanrdf-policy` validates the policy base with the proven validator before deciding, and rejects a non-conforming base with exit 3 and the report.

- **Reason:** with one value per property, the existential pattern means the same as "the rule's own classes contain the request". Several values would turn the pattern into a disjunction over the values.
- The shapes check the asserted policy base. A `rdfs:subPropertyOf` axiom on a `pol:` property could still add values by entailment, so the shapes also forbid `pol:` properties as the subject or the object of `rdfs:subPropertyOf`. As first written, only the subject was forbidden; but `ex:q rdfs:subPropertyOf pol:target` is what adds values to `pol:target`, so the object is forbidden too.

### A policy package

`policy/` (`leanrdf-policy`) requires `leanrdf`, `leanrdf-shacl`, `leanrdf-check` and `leanrdf-decide` (for `decideAuto` and its theorems), following [[decisions#Layers as packages in one repository]]. None of them requires lean-elpi. It does not require `leanrdf-gate`: a decision is not a write.

## Constraints

- RDF 1.1 Semantics §5 and §9 (RDFS interpretations) bind the meaning of "applies": [[constraints#RDFS interpretation conditions]] constrains the decision theorems.
- [[constraints#SHACL Core]] binds the well-formedness check of the policy base.
- ODRL 2.2 Information Model §2 binds the mapping table only (informative): `pol:Permission` ↔ `odrl:Permission`, `pol:Prohibition` ↔ `odrl:Prohibition`, `pol:assignee` ↔ `odrl:assignee` (a `odrl:PartyCollection` as a class), `pol:action` ↔ `odrl:action`, `pol:target` ↔ `odrl:target` (an `odrl:AssetCollection` as a class), and `pol:purpose` ↔ an `odrl:constraint` with `odrl:leftOperand odrl:purpose` and `odrl:operator odrl:isA`.

## Risks / Trade-offs

- **Countermodel size:** the finder must produce an RDFS model of the whole decision graph. For a large memory, this is the cost of every PERMIT; the pruned query search keeps the check linear in the sorts per blank node for the policy patterns. → Decide over the relevant module (the policy base plus the type and hierarchy triples of the four individuals); document this, since soundness is per decision graph.
- **NOT DECIDED is frequent when the finders are weak.** → The guard treats it as deny and logs why. That is the correct behaviour for an agent.
- **ODRL users expect more.** → The mapping table and the simplification state the subset plainly. An ODRL reader is a separate later change.

## Implementation findings

- **tg links to unarchived requirements.** `tg check` does not resolve `[[openspec:policy-decisions#…]]` from `tg.md/` while the change is unarchived, so the `constrains` edges from [[constraints#RDFS interpretation conditions]] point at the decisions that realize decision soundness, with a `note`. Code annotations (`@tg: implements::`, `@tg: verifies::`) do resolve, and `tg trace policy-decisions --gaps` reports no gaps.
- **The pruned search pins `propext` and `Quot.sound`.** `firstAssignmentP_eq` depends on `[propext, Quot.sound]`; the pinned theorem is `countermodelFailure_eq_spec`, which carries it into every countermodel theorem with the usual three axioms.
- **Evidence without envelopes.** `findEvidence` strips envelopes from V1's evidence (`{c with envelope := none}`); the checkers do not read the envelope (`checkQuery_unenveloped`, by `rfl`), so acceptance is unchanged. The command binds evidence that carries a version-2 envelope to the decision graph.
- **Oversized references are screened before deciding.** The command reports a certificate with an oversized reference as rejected (exit 2) before `decideOn`, with `Check.Cli.oversizedRef?`, so the library functions stay free of command-line limits.
- **The example's evidence.** `leanrdf-decide` finds every piece of evidence of the example's four requests in under 0.3 s each; the guard passes a large `--max-assignments`, since the pruned search visits few of the counted assignments.
