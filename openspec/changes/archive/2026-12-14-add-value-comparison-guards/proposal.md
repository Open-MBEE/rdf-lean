## Why

Policy decisions (F9) need conditions on values in rules: "age ≥ 18", "expires before". `XsdValue.compare?` exists for SPARQL filters, but no rule can use it, and it promotes to floats for `double`, which is not proven. After `add-d-entailment` and `add-datatype-rules`, values have a semantic meaning in `XsdInterp ds`, and guards are part of the rule format, the rules digest and the Elpi code generation.

This change adds comparison guards over the values of the five recognized datatypes, with a semantic order and a decision procedure proven to agree with it. It is part 4 of roadmap feature F8.

## What Changes

- **Order.** `DValue.Lt`, the semantic order within a kind: `<` on `Rat` for numbers, `false < true` for booleans, the code-point order for strings, and the XSD 1.1 partial order for `dateTime` (UTC timeline when the pair is determinate). `DValue.compare?` decides it, with `DValue.compare?_spec` and the new `DateTime.compare?_spec`.
- **Guard.** `Guard.valueCompare (op : CmpOp) (a b : GArg)`, with `CmpOp := lt | le | eq | ne | ge | gt` and `GArg := var n | lit l`. `Guard.Holds` is defined through `DValue.Lt` and equality of values, `Guard.check` through `DValue.compare?`, and `Guard.check_sound` covers it. `Guard.render` gets a case, so rules with comparisons have their own digest.
- **Use.** No rule of `rdfsRulesOver` or `rdfRulesOver` uses it; it is for domain rules and policies. A rule with a comparison guard is sound in every `XsdInterp ds` whose `ds` contains the datatypes of the compared values.
- **Elpi.** lean-elpi's `cmp_term` cannot compare values. The bridge precomputes comparison facts for the literals of the input, only when a rule with a comparison guard is in the rule list. The facts are untrusted: the checker re-decides every guard.
- **Datalog.** Once `shrink-trusted-base` (V2) exports guards, `valueCompare` becomes a predicate per operator with precomputed facts.

## Capabilities

### New Capabilities

None.

### Modified Capabilities

- `xsd-values`: the semantic value order and its decision procedure.
- `rdfs-entailment`: comparison guards.

## Impact

**Roadmap:** Ontology/verification track, item O1, part 4 of 4 (roadmap F8). Depends on `add-d-entailment` (`DValue`) and `add-datatype-rules` (the guard extensions of `Guard.render`, `guardGoal` and the Datalog export it follows); archive after both. `add-policy-decisions` (F9) can use the comparison guards once this lands. `shrink-trusted-base` (V2) lists only the five existing guard kinds as kernel-safe candidates and Datalog predicates; `valueCompare` is not kernel-safe until a test shows it reduces.

**Code:**
- `LeanRDF/Xsd/Compare.lean` (`DValue.Lt`, `DValue.compare?`, `DValue.compare?_spec`), `LeanRDF/Xsd/DateTime.lean` (`DateTime.compare?_spec`);
- `LeanRDF/Entailment/Rule.lean` (`CmpOp`, `GArg`, `Guard.valueCompare`), `LeanRDF/Cert/Envelope.lean` (`Guard.render`), `LeanRDF/Cert/Datalog.lean`;
- `elpi/LeanRDFElpi/Codegen.lean` and the bridge;
- `Tests/Xsd/Values.lean`, `Tests/Entailment/`, `Tests/Core/Axioms.lean`;
- `site/content/docs/entailment.md`.

**tg.md sections touched:**
- binding decisions: [[decisions#Exact XSD values with proven canonical forms]], [[decisions#Rules generated from Lean]], [[decisions#Rules digest from a canonical rendering]], [[decisions#Elpi finds, Lean checks]], [[decisions#Axiom-clean library]];
- binding constraints: [[constraints#XSD datatypes]], [[constraints#cmp_term orders only numbers and strings]];
- new decision: *Comparison guards over exact values*.

**Requirements:**
- added: `xsd-values#Semantic value order`; `rdfs-entailment#Value comparison guards`;
- depends on: [[openspec:xsd-values#Value comparison]], [[openspec:xsd-values#dateTime comparison]], and `rdfs-entailment#Value guards` from `add-datatype-rules`.
