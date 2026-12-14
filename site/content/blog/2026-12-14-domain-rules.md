---
title: "Domain rules as named axioms: proofs that say what they assume"
date: 2026-12-14
summary: LeanRDF 0.11.0 lets you state business rules such as "a contractor with an active NDA may read design documents" as named axioms. Certificates, countermodels and policy decisions are then proven from the data together with those rules, and every envelope and verdict lists the rules it rests on.
---
# Domain rules as named axioms

Agents run on business rules: a contractor with an active NDA may read design documents, invoices over a threshold need a second approver. No W3C semantics says any of this. RDFS knows that a blueprint is a design document if your schema says so. It does not know what an NDA is for.

Until now, LeanRDF's certificates could only prove what follows from the data under a standard regime: simple, RDF, RDFS, OWL 2 RL or EL. LeanRDF 0.11.0 adds the missing piece, and it does so without hiding where the trust goes.

## Rules you write, named

Domain rules are written in a small subset of [Notation3](https://w3c.github.io/N3/spec/), one conclusion per rule, each with a name:

```n3
@prefix ex:   <http://example.org/> .

# A contractor who signed an NDA that is active holds an NDA.
# name: nda-holder
{ ?x a ex:Contractor . ?x ex:signed ?n . ?n ex:status ex:Active . } => { ?x a ex:NDAHolder . } .

# An NDA holder may read every design document.
# name: nda-holder-reads-design-docs
{ ?x a ex:NDAHolder . ?d a ex:DesignDoc . } => { ?x ex:mayRead ?d . } .
```

The terms are Turtle's, `?x` is a variable, and six `math:` comparisons (`lessThan` … `greaterThan`) become the [value comparison guards]({{BASE}}/blog/2026-12-14-value-comparisons/), so "clearance at least 3" or "expires after today" can be a rule. The reader refuses what it cannot give a meaning to, with a position:

```text
axioms unsafe.n3:4:1: unsafe rule everyone-reads-everything: the head variable ?d does not occur in a body pattern
```

## What a certificate proves now

The new relation is entailment *under* rules. For RDFS:

```lean
def RDFSEntailsUnder (R : List Rule) (g h : Graph) : Prop :=
  ∀ I : DInterp, I.IsRDFS → I.SatisfiesRules R → I.Satisfies g → I.Satisfies h
```

Every RDFS interpretation that satisfies the rules and the data satisfies the query. The rules are not proven. They are assumptions, and that is the point of naming them. What is proven is that the checker, run with the regime's rules plus yours, is sound for this relation:

```lean
theorem checkQuery_sound_under
    (h : checkQuery (RDFS.rdfsRules ++ R) g q c = .ok ()) : g.RDFSEntailsUnder R q
```

With no rules it is exactly the old theorem (`rdfsEntailsUnder_nil`), and every rules digest is unchanged, so existing certificates are accepted as before. The same holds for simple, RDF, OWL 2 RL and EL entailment, for clash certificates, and for countermodels, which must now satisfy every rule too.

In the example data, Alice is a contractor with an active NDA, and `ex:spec42` is a blueprint, which the schema makes a design document. Checked with the rules:

```text
$ leanrdf-check --data data.nt --query alice-reads.nt --cert alice-reads.json --axioms rules.n3
Envelope: verified (data, query, rules and regime match)
Axioms: 2 domain rules (nda-holder, nda-holder-reads-design-docs), digest sha256:932f1693…;
  trusted input: the verdict rests on these domain rules, which are assumed, not proven
Verdict: PROVEN. … by checkQuery_sound_under, the data with the domain rules RDFSEntails the query (g ∪ R ⊨ q).
```

Dave signed an NDA that expired. For him the answer is a countermodel: an interpretation of 61 sorts in which the data holds, both rules hold, and Dave may not read the blueprint. That is REFUTED, by `checkCountermodelUnder_sound_rdfs`. It is a proof that the rules as written do not grant Dave access, not merely a failure to find a derivation.

## The rules travel with the proof

A proof that quietly depends on rules nobody can see is worse than no proof, so the rules are bound into the certificate. The envelope gains an `axioms` field with the rule names and a digest of their canonical text, and the checker holds a certificate to exactly those rules:

```text
$ leanrdf-check … --cert alice-reads.json                       # without --axioms
Verdict: CERTIFICATE REJECTED: envelope: the certificate rests on domain rules; supply them with --axioms

$ leanrdf-check … --cert alice-reads.json --axioms rules-any-nda.n3   # same names, weaker rule
Verdict: CERTIFICATE REJECTED: envelope: axioms digest mismatch
```

The second case matters. `rules-any-nda.n3` uses the same rule names, but its `nda-holder` accepts any signed NDA. A certificate found under the strict rules is not accepted under the loose ones, even though the names match.

## Policies over domain rules

The [policy decisions]({{BASE}}/blog/2026-12-14-policy-decisions/) of 0.9.0 match fixed patterns: assignee, action, target and purpose as classes. With `--axioms`, those classes can be *derived* by your rules. The policy "NDA holders may read design documents" now decides Alice's request:

```text
Permission certificate: accepted (14 nodes, bound to the decision graph by its envelope; rule ex:p1 …)
Absence countermodel: accepted (71 sorts, bound to the decision graph by its envelope)
Decision: PERMIT. By decide_permit_sound_under, the decision graph with the domain rules RDFS-entails
the permission pattern and not the prohibition pattern; by permit_consistent_under, it has an RDFS
model that satisfies the rules.
Guard: permitted; running the tool
```

Dave's request is NOT DECIDED, and the guard refuses the call.

`--axioms RULES.n3` works the same way in `leanrdf-check`, `leanrdf-decide`, `leanrdf-policy` and `leanrdf-datalog`. The Datalog export includes the rules, so the CertifyingDatalog cross-check covers them too. The [MCP tools]({{BASE}}/blog/2026-12-14-mcp-server/) `check`, `check_countermodel`, `entail` and `policy_decide`, and the Python and TypeScript wrappers, take an `axioms` argument.

## What is not there yet

Rules have one conclusion triple and no negation, no existential conclusions, and no builtins beyond the six comparisons. There is no Datalog syntax yet, so oxilite's programs cannot be read directly. `--axioms` cannot be combined with `--datatypes` or with memory certificates. The countermodel rule check ignores comparisons: that keeps it sound, so such cases come out as `unknown`, never a wrong `refuted`, but it is not complete. There is no completeness theorem under domain rules.

Everything here ships in [LeanRDF 0.11.0](https://github.com/Volland/rdf-lean/releases/tag/v0.11.0), with tarballs and the container image as in 0.10.0. The [domain rules page]({{BASE}}/docs/domain-rules/) has the full syntax, and `examples/domain-rules/` has every run above.
