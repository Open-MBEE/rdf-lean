---
title: Deciding RDFS entailment, with proofs for both answers
date: 2026-12-13
summary: leanrdf-decide answers yes or no for simple, RDF and RDFS entailment. Both answers come with evidence a small checker accepts, and on a stated fragment Lean proves it never says "unknown".
---
# Deciding RDFS entailment, with proofs for both answers

LeanRDF could already check evidence in both directions: a derivation certificate proves that data entails a query, and a countermodel proves that it doesn't. What it lacked was a procedure that finds that evidence and is guaranteed not to give up. `leanrdf-decide` fills that gap for simple, RDF and RDFS entailment. It returns **proven**, **refuted** or **inconsistent**, and each answer carries evidence that one of LeanRDF's trusted checkers has already accepted.

## Three answers, three kinds of evidence

```lean
inductive Outcome
  | inconsistent (c : Certificate)   -- the data has no model; it entails every query
  | proven (c : Certificate)         -- a derivation of the query
  | refuted (P : Presentation)       -- a finite model of the data where the query fails
  | unknown (reason : String) (limit : Bool := false)
```

The procedure saturates the data under the regime's rules, then tries three things in order:

1. Look for a **clash** in the closure, such as an `xsd:string` literal outside the lexical space. If one is found, the data is inconsistent and the certificate says why.
2. Look for an **instance of the query** in the closure. If one is found, a derivation certificate is pruned out of the trace.
3. Build a **countermodel**: a finite interpretation of the data in which the query is false.

Soundness comes for free, because every answer is checked before it is returned. `decideEntailment_proven` and `decideEntailment_refuted` just reuse the checkers' soundness theorems. A REFUTED answer is therefore a Lean theorem `¬ g.RDFSEntails q`, not a claim made by a search procedure.

## The hard half: never "unknown"

Soundness says the answers are right. Completeness says there always is one. In general RDFS entailment with blank nodes and the full RDF 1.2 vocabulary is a big problem, so LeanRDF proves completeness on a *fragment*: eleven conditions D1 to D11 that a function `fragment?` checks before deciding. For example, the fragment has no triple terms, and every blank node in the query is anchored by a predicate of the data.

```lean
theorem decideEntailment_complete (hf : Fragment r g q) (s : String) (b : Bool) :
    decideEntailment r g q ≠ .unknown s b

theorem entails_iff_proven (hf : Fragment r g q) :
    Entails r g q ↔
      (∃ c, decideEntailment r g q = .proven c) ∨ (∃ c, decideEntailment r g q = .inconsistent c)
```

Both theorems use only the three standard axioms of Lean (`propext`, `Classical.choice`, `Quot.sound`), and the test suite pins that with `#print axioms`.

## How the completeness proof works

The interesting step is the countermodel. When the closure has no clash and no instance of the query, the procedure builds a candidate presentation, `cand`, whose elements are the terms of the closure plus seven *representatives*. These are fresh elements that stand for "some other IRI", "some other string" and so on. The proof then shows the checker always accepts this candidate:

- **It is an RDF and an RDFS interpretation.** Each semantic condition is one rule of the closure. If the condition demands a triple, the rule derived it, because the closure is closed under the rules.
- **It satisfies the data.** The closure contains the data.
- **The query fails in it.** Suppose some assignment of blank nodes made the query true. Each query position lands on a term of the closure. The fragment rules out a blank node landing on a representative, and it rules out a query literal falling outside the closure. So the instantiated query lies in the data's closure, and the instance search that came back empty would have found it.

The proof surfaced one condition that I could not derive from the others in reasonable time: the representatives must add no new facts about the data's own terms. Rather than assume it, the procedure now *checks* it as condition D11. That is cheap, because the procedure already has both closures, and proving D11 from D1–D10 is a separate, later change.

## Does the fragment matter in practice?

The test suite draws 1000 random graph and query pairs per regime from the fragment and decides each one. None comes back UNKNOWN, as the theorem says. On the W3C RDF 1.2 semantics tests, 20 are decided and 0 come back UNKNOWN. Nine are not run, because they need a datatype outside the three LeanRDF recognizes.

## Try it

```sh
cd decide && lake build
lake exe leanrdf-decide --data ../examples/countermodels/pets.nt \
  --query ../examples/countermodels/query-tom-dog.nt --json --evidence /tmp/m.json
# {"verdict":"refuted","exit":5,"theorem":"checkCountermodel_sound_rdfs","fragment":true,...}

cd ../check && lake build
lake exe leanrdf-check --data ../examples/countermodels/pets.nt \
  --query ../examples/countermodels/query-tom-dog.nt --countermodel /tmp/m.json   # exit 5
```

The second command is the point. The evidence does not need the decision procedure to be trusted. Anyone with the checker can confirm the answer on their own.

The full manual is on the [decision procedure]({{BASE}}/docs/decide/) page.
