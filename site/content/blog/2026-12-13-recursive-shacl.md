---
title: Recursive SHACL shapes, with three answers
date: 2026-12-13
summary: LeanRDF used to reject SHACL shapes that refer to themselves. It now validates them under a well-founded fixpoint semantics, with a second validator proven against it. Where the semantics cannot decide, the report says "undetermined" instead of guessing.
---
# Recursive SHACL shapes, with three answers

Some constraints are naturally recursive. An employee must report to an employee, and a part of an assembly is itself an assembly. SHACL lets a shape refer to itself through `sh:node`, but the SHACL 1.0 specification leaves the meaning of recursive shapes undefined. LeanRDF chose the safe option and rejected them. That rejection is now gone.

## What a recursive shape means

The question is what to do with a cycle. Take a chain of `ex:reportsTo` links in which every node must report to someone who conforms to the same shape. Two readings are natural:

- the *greatest* fixpoint, where a node conforms unless something forces it not to;
- the *least* fixpoint, where a node conforms only if conformance can be built up from the ground.

Negation (`sh:not`) breaks both, because a shape can then depend negatively on itself.

LeanRDF uses the *well-founded* semantics, computed by approximation. It keeps two sets, the pairs (node, shape) that certainly conform and those that certainly do not, and tightens both until nothing changes. A pair in neither set is **undetermined**. This is the standard answer from logic programming, and it gives every shapes graph a meaning, negation included.

## A second validator, proven

The existing validator follows shapes as a tree and has its theorems, and it stays unchanged. A new validator works on a flattened *schema*, where shapes refer to each other by index. It is proven against the fixpoint semantics. On shapes graphs without recursion, agreement theorems show the two validators give the same verdicts.

Both validators run on the whole W3C SHACL Core suite. They must agree with the expected report, agree with each other, and leave no focus node undetermined. All 98 tests pass, and nothing is skipped as "recursive".

## Undetermined is a verdict

```turtle
[] a sh:ValidationResult ;
   sh:focusNode ex:x ;
   lrsh:reason "undetermined" .
```

When the fixpoint cannot decide a focus node, the report says so and the tool exits with 1. LeanRDF never reports "conforms" without a proof. The write gate treats an undetermined node as a reason to refuse the write: a delta that makes `ex:x` conform to a shape exactly when it does not is rejected.

## One disagreement

On a self-loop, `ex:c ex:knows ex:c` with a shape that asks every `ex:knows` value to conform to the same shape, LeanRDF says `ex:c` conforms. That is the greatest-fixpoint answer, and the well-founded one here, because nothing forces a violation. The engine used for oxilite's SHACL reports a violation. The test suite names this difference, and LeanRDF records it as a known disagreement, not a bug on either side.
