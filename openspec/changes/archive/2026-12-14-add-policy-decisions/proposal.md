## Why

An agent that calls tools needs one question answered before every call: *may I do this?* Today the answer comes from code that nobody proves, or from an LLM reading a policy document. LeanRDF already has the parts for a better answer:
- certificates prove that a permission applies (F1, F2);
- `clash` certificates expose an inconsistent policy base (F4);
- countermodels prove that something is *not* entailed (F5).

- the decision procedure of `add-rdfs-decision-procedure` (V1) finds that evidence itself, and is complete on a decidable fragment;
- the comparison guards of `add-value-comparison-guards` (O1d) compare XSD values exactly.

The countermodels are what make policy decisions possible. "Permit" needs proof that a permission applies *and* proof that no prohibition does. Until F5, the second half could only be "not derived", which is not a decision.

This change adds certified policy decisions: `PERMIT` with a theorem, `DENY` with a theorem, or `NOT DECIDED`. It ships an example agent whose tool calls go through the guard. This is feature F9 of `docs/ROADMAP.md`, the flagship agentic demo: an agent that cannot call a tool unless a theorem says it may.

## What Changes

- New Lake package `policy/` (`leanrdf-policy`), requiring `leanrdf`, `leanrdf-shacl`, `leanrdf-check` and `leanrdf-decide`. It has no Elpi.
- A minimal policy vocabulary, `pol:` = `https://volland.github.io/rdf-lean/ns/policy#`:
  - the rule kinds `pol:Permission` and `pol:Prohibition`;
  - the properties `pol:assignee`, `pol:action`, `pol:target` and `pol:purpose`, each naming a *class*;
  - `pol:AnyPurpose`, the class of every purpose;
  - value classes (`pol:ValueClass`, `pol:onProperty`, `pol:operator`, `pol:value` and the operators `pol:lt` … `pol:gt`): the subjects of an attribute whose value compares with a constant, such as "clearance ≥ 3" or "valid until after 2026-12-01".
  
  A shapes graph for well-formed policies (exactly one value for each property) is checked with the proven SHACL validator. A table maps the vocabulary to an ODRL 2.2 subset, for a later ODRL reader.
- A request `(agent, action, target, purpose)` and its *decision graph*, `G_R = B ∪ valueFacts B` with `B = g ∪ {purpose rdf:type pol:AnyPurpose}`. The value facts type the subjects of each value class, decided with O1d's `Guard.valueCompare` (`mem_valueFacts`). The data may not mention `pol:` IRIs, so an agent cannot grant itself a permission through the data.
- For each rule kind, a *match pattern*: a query graph with blank nodes for the rule and its four classes. A rule *applies* exactly when `G_R` RDFS-entails the pattern. Class hierarchies, such as `ex:Lecturer rdfs:subClassOf ex:Staff`, therefore apply for free.
- `decide`, a pure function over the policy base, the data, the request and the supplied evidence:
  - `PERMIT` when a permission certificate is accepted *and* a countermodel for the prohibition pattern is accepted;
  - `DENY` when a prohibition certificate is accepted;
  - `NOT DECIDED` otherwise;
  - `INCONSISTENT` when a supplied clash certificate is accepted.
  
  Prohibition overrides permission.
- Theorems:
  - `decide_permit_sound`: `PERMIT` implies `Allowed g R`, which is `G_R ⊨ P⁺(R) ∧ ¬ G_R ⊨ P⁻(R)`;
  - `decide_deny_sound`: `DENY` implies `G_R ⊨ P⁻(R)`;
  - `permit_consistent`: `PERMIT` implies that `G_R` has an RDFS model, so a permit is never vacuous;
  - `decide_inconsistent_sound`: `INCONSISTENT` implies that `G_R` has no RDFS model.
- `decideAuto`, `decide` on the evidence that V1's `decideEntailment` finds, with `decideAuto_total` and `allowed_iff_permit`: when both patterns are in V1's fragment, the outcome is never NOT DECIDED for lack of evidence (only when no rule applies), and a request is allowed exactly when it is permitted.
- The countermodel checker's query search prunes partial assignments (`firstAssignmentP_eq`, its specification unchanged), so the five-blank-node prohibition pattern is checked in milliseconds.
- `leanrdf-policy patterns` and `leanrdf-policy graph` write the patterns and the decision graph of a request for finders, and `leanrdf-policy decide --policies P.ttl --data D.nt --agent A --action X --target T --purpose U [--permit C.json] [--absence M.json] [--deny C.json] [--clash C.json] [--json]`. Its exit codes are 0 permit, 1 not decided, 2 evidence rejected, 3 input error, 4 inconsistent and 5 deny. The JSON `verdict` is `proven` for permit, `refuted` for deny and `unknown` for not decided.
- `examples/policy-guard/`: an agent tool-call guard. A script runs the finder (`leanrdf-decide --evidence`, V1; Elpi and F5's finder can be used instead), calls `leanrdf-policy decide`, and runs the tool only on exit 0. It includes recorded runs for permit, deny, not decided, and a permit through a value class.
- Release v0.9.0.

## Capabilities

### New Capabilities

- `policy-decisions`: the vocabulary and its shapes, requests and decision graphs, value constraints, match patterns, the decision function and its theorems, decisions within V1's fragment, the command line, the ODRL mapping table, and the guard example.

### Modified Capabilities

- `release`: version 0.9.0, and the `v0.9.0` release.

## Impact

**Roadmap:** F9, the last of the seven agentic changes. It needs `add-certificate-check` (F1), `add-certificate-envelope` (F2), `add-inconsistency-certificates` (F4) and `add-countermodels` (F5). It ships as v0.9.0. It is built after F7 (v0.8.0), and on `add-rdfs-decision-procedure` (V1) and `add-value-comparison-guards` (O1d, with O1a and O1b), which turn "age ≥ 18" from a later feature into a value class, and make decisions total on V1's fragment.

**Code:**
- new package: `policy/` (`lakefile.lean`, `LeanRDFPolicy/{Vocab,Shapes,Request,Value,Pattern,Decide,Auto,Cli}.lean`, `PolicyMain.lean`, `PolicyTests/`);
- `LeanRDF/Model/Check.lean`: the pruned query search `firstAssignmentP` and `firstAssignmentP_eq`;
- `examples/policy-guard/` (`policies.ttl`, `data.nt`, `guard.sh`, `expected/`), `scripts/examples.sh`;
- CI: the `policy/` job;
- docs: `site/content/docs/policy.md`, a book section on certified decisions.

**tg.md sections touched:**
- binding decisions: [[decisions#Elpi finds, Lean checks]], [[decisions#Demo never claims non-entailment]], [[decisions#Graph queries with instance mappings]], [[decisions#Layers as packages in one repository]], [[decisions#A proven reference evaluator for SPARQL]];
- binding constraints: [[constraints#Entailed blank nodes are existential]], [[constraints#RDFS interpretation conditions]], [[constraints#SHACL Core]];
- new decisions: *Applicability is entailment of a match pattern*, *Absence by countermodel, not by query*, *Prohibition overrides permission*, *Classes, not individuals, in rules*, *Purpose is the only constraint until datatypes* (superseded by *Value classes as computed facts*), *Well-formed policies by SHACL*, *Data cannot mention the policy vocabulary*, *Decisions within the fragment*, *A pruned query search in the countermodel checker*, *A policy package*;
- a new simplification: *Policy constraints limited to purpose classes and value classes*.

**Requirements:**
- added: `policy-decisions#Policy vocabulary`, `#Well-formed policies`, `#Requests and decision graphs`, `#Value constraints`, `#Match patterns`, `#Decisions within the fragment`, `#Decision function`, `#Decision soundness`, `#Policy command line`, `#ODRL mapping`, `#Tool-call guard example`; `release#Policy decisions release`;
- modified: [[openspec:release#Release version]];
- depends on: [[openspec:certificates#Checker soundness]], [[openspec:shacl-core#Proven validator]], the requirements of `certificate-check`, the version-2 envelope, `inconsistency` and `countermodels`, `entailment-decision#Decision completeness` (V1) and `rdfs-entailment#Value comparison guards` (O1d).
