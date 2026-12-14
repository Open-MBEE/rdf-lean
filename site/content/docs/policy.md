---
title: Policy decisions
order: 12
summary: Certified decisions for agents' tool calls with leanrdf-policy: the policy vocabulary and its value classes, the decision graph, the decision function and its theorems, decisions within the fragment, the command line, and the ODRL mapping.
---
# Policy decisions

`leanrdf-policy` (package `policy/`) answers one question for a guard: may this agent make this tool call? It requires `leanrdf`, `leanrdf-shacl`, `leanrdf-check` and `leanrdf-decide`, and not lean-elpi. Every PERMIT, DENY and INCONSISTENT it prints is a theorem about the decision graph; anything else is NOT DECIDED, and a guard refuses the call.

## The vocabulary

The namespace is `https://volland.github.io/rdf-lean/ns/policy#` (`pol:`), described in `policy/vocab.ttl`. A rule is a `pol:Permission` or a `pol:Prohibition` with exactly one IRI for each of `pol:assignee`, `pol:action`, `pol:target` and `pol:purpose`. Each names a **class**: the rule applies to an agent, action, target and purpose that are members of those classes, under RDFS entailment.

```turtle
ex:p1 a pol:Permission ;
  pol:assignee ex:Staff ; pol:action ex:Read ; pol:target ex:DesignDoc ;
  pol:purpose pol:AnyPurpose .
```

`pol:AnyPurpose` is the class of every purpose: the decision graph types the request's purpose with it.

A **value class** defines a class by a comparison of an asserted value. `x` is in `ex:Cleared` when the data asserts `x ex:clearance v` and `v ≥ 3`:

```turtle
ex:Cleared a pol:ValueClass ;
  pol:onProperty ex:clearance ; pol:operator pol:ge ; pol:value 3 .
```

The operators are `pol:lt`, `pol:le`, `pol:eq`, `pol:ne`, `pol:ge` and `pol:gt`. They compare values, not lexical forms, through the comparison guards of the core (`Guard.valueCompare`): `"18.0"^^xsd:decimal` is ≥ 18, `xsd:dateTime` values compare in time, and a literal without a value in a recognized datatype (`"high"^^xsd:integer`) is never compared. A value class reads asserted triples only, not derived ones.

## Well-formed policies

`checkPolicies` validates the policy base against `policy/policy-shapes.ttl` with the verified SHACL validator (`checkPolicies_conforms`): one IRI per rule property, a known operator and one literal value per value class, and no `rdfs:subPropertyOf` with a `pol:` property on either side (which would let data or policies invent a rule property). A value class whose constant has no value is an input error too. The data must not mention any `pol:` IRI, so data cannot grant itself a permission.

## The decision graph

For a request `R` (agent, action, target, purpose):

```
G_R = policies ∪ data ∪ {R.purpose rdf:type pol:AnyPurpose} ∪ valueFacts
```

where `valueFacts` holds `x rdf:type C` for every value class `C` whose comparison holds on an asserted value of `x` (`mem_valueFacts`). A rule applies when `G_R` RDFS-entails its **pattern**, nine triples with blank nodes for the rule and its four classes:

```
_:r rdf:type pol:Permission .  _:r pol:assignee _:ca .  agent rdf:type _:ca .
_:r pol:action _:cx .          action rdf:type _:cx .
_:r pol:target _:ct .          target rdf:type _:ct .
_:r pol:purpose _:cu .         purpose rdf:type _:cu .
```

`Allowed G R` is: the permission pattern is entailed, and the prohibition pattern is not.

## The decision and its theorems

`decide policies data R ev` takes the evidence `ev` and decides, in this order:

| Decision | Evidence | Theorem |
|---|---|---|
| INCONSISTENT | a clash certificate accepted by `checkClash` | `decide_inconsistent_sound`: `G_R` has no RDFS model |
| DENY | a certificate for the prohibition pattern accepted by `checkQuery` | `decide_deny_sound`: a prohibition applies |
| PERMIT | a certificate for the permission pattern and a countermodel for the prohibition pattern, accepted by `checkCountermodel` | `decide_permit_sound`: `Allowed G_R R`; `permit_consistent`: `G_R` has an RDFS model |
| NOT DECIDED | anything else | none: the reasons list what is missing or rejected |

A prohibition overrides every permission. Evidence with a version-2 envelope must be bound to `G_R` (its graph digest and query); evidence for another graph is rejected.

## Decisions within the fragment

`findEvidence G R` runs `leanrdf-decide`'s decision procedure on both patterns, and `decideAuto G R` decides on what it finds. When both patterns are in V1's decidable fragment (`Decide.Fragment`), `decideAuto_total` says the decision is PERMIT, DENY, INCONSISTENT, or NOT DECIDED because no rule applies at all; and `allowed_iff_permit` says that the request is allowed exactly when `decideAuto` permits it. The command line does not search: the finder runs outside it.

## The command line

```
leanrdf-policy decide --policies P.ttl --data D.nt --agent A --action X --target T --purpose U [--permit C.json] [--absence M.json] [--deny C.json] [--clash C.json] [--prefix p=IRI]... [--json]
leanrdf-policy patterns --agent A --action X --target T --purpose U [--out DIR]
leanrdf-policy graph --policies P.ttl --data D.nt --agent A --action X --target T --purpose U [--out FILE]
```

Exit codes: `0` permit, `1` not decided, `2` evidence rejected, `3` input error, `4` inconsistent, `5` deny. An IRI is `<iri>`, an absolute IRI, or a prefixed name with `pol:`, `rdf:`, `rdfs:`, `xsd:`, `ex:` (`http://example.org/`) or a `--prefix`. `patterns` writes `permission.nt` and `prohibition.nt`, and `graph` the decision graph, for a finder such as `leanrdf-decide --evidence`. With `--json`:

```json
{"decision":"deny","verdict":"refuted","exit":5,"theorem":"decide_deny_sound","reasons":[],"evidence":{"deny":"accepted (…)"},"triples":33,"valueFacts":1}
```

See [`examples/policy-guard/`](https://github.com/Volland/rdf-lean/tree/main/examples/policy-guard): a guard script that runs a tool only on PERMIT.

## ODRL mapping

The vocabulary is a small subset of ODRL 2.2.

| ODRL 2.2 | `pol:` | Notes |
|---|---|---|
| `odrl:Permission` | `pol:Permission` | one assignee, action, target and purpose |
| `odrl:Prohibition` | `pol:Prohibition` | overrides every permission |
| `odrl:assignee` | `pol:assignee` | a class of agents, not a party |
| `odrl:action` | `pol:action` | a class of actions |
| `odrl:target` | `pol:target` | a class of assets |
| `odrl:purpose` constraint, `odrl:eq` | `pol:purpose` | a class of purposes; `pol:AnyPurpose` for none |
| `odrl:Constraint` on a party's attribute, `odrl:lt` … `odrl:gt` | `pol:ValueClass` with `pol:onProperty`, `pol:operator`, `pol:value` | an asserted value, compared by value |

Not covered: duties and obligations, refinements, logical constraints (`odrl:and`, `odrl:or`, `odrl:xone`), conflict strategies other than prohibition-overrides, and constraints other than purpose and the comparison of an asserted attribute.
