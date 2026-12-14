---
title: "Paying down simplifications: the ontology and verification track"
date: 2026-12-11
summary: LeanRDF writes down every place where it does less than the W3C specifications. Sixteen changes now work through that list, from datatypes and full OWL conditions to a smaller trusted base.
---
# Paying down simplifications

Every verified library makes choices about what to leave out. LeanRDF writes each one down as a *simplification* in `tg.md/simplifications.md`. Each entry has a source (which part of which specification), an impact (does it make a theorem weaker, or just the library smaller?) and a reason. The list is honest, and it is long.

The *ontology and verification track* is a plan to work through that list. It has sixteen changes in two groups.

## O: modelling and semantics

These make LeanRDF mean more of what the specifications mean.

- **Lexical checks (O6).** An ill-typed string denotes nothing, IRIs follow RFC 3987, and language tags follow BCP 47. *Done.*
- **Triple-term sorts (O5).** Countermodels can tell RDF 1.2 triple terms apart. *Done.*
- **Datatypes (O1, four parts).** Beyond `xsd:string` and the two language-string types: interpretations over a list of XSD datatypes, rules that use their values, countermodels over them, and numeric and temporal guards in rules.
- **OWL lists (O2).** The OWL 2 RL rules whose premises are `rdf:List`s, such as `owl:unionOf`, `owl:hasKey` and chains of any length.
- **Full OWL conditions (O3).** The OWL 2 RDF-Based Semantics transcribed table by table, and a proof that it implies the smaller set of conditions the rules use.
- **Recursive SHACL shapes (O4).** Shapes that refer to themselves, which are rejected today.

## V: the trusted base and assurance

These make it cheaper to believe a LeanRDF answer.

- **A decision procedure (V1).** Yes or no for simple, RDF and RDFS entailment, with evidence either way, proven never to say "unknown" on a stated fragment. *Done.*
- **A smaller trusted base (V2).** Today every concrete theorem goes through `native_decide`, which trusts the compiler. V2 adds a kernel-checkable path for small certificates and runs an independent Datalog cross-check in CI.
- **Canonicity (V3).** A proof that isomorphic graphs get the same RDFC-1.0 digest, so two parties holding the same data always agree on its hash.
- **A trust manifest (V4).** A machine-readable list of every main theorem and the axioms it depends on, generated in CI instead of pinned by hand.
- **Differential testing (V5).** The parsers and the certificate reader are not proven, so they are fuzzed against independent implementations.
- **RDF/XML and SPARQL datasets (V6).** An RDF/XML reader, and `FROM` / `FROM NAMED` inside the proven SPARQL evaluator. *RDF/XML done.*

## The order is not arbitrary

Several changes touch the same definitions. O6 and O5 went first because both change the countermodel layer that V1's completeness proof is about, so V1 was proven once, against the final model. The datatype parts go in strict order. The RDF/XML reader lands before SPARQL datasets because both edit the same command-line requirements.

## How you can tell a change is finished

A change is archived, and gets a post here, only when the following hold:

- every task is checked off;
- the scenario tests and the W3C suites pass;
- the axioms of its main theorems are pinned to `propext`, `Classical.choice` and `Quot.sound`;
- `tg trace` shows every requirement implemented, verified and documented.

When a change turns up a weaker spot in the existing library, the fix is part of the change.
