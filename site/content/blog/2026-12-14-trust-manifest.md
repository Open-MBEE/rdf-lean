---
title: A machine-readable list of what you trust
date: 2026-12-14
summary: LeanRDF now generates a trust-base manifest from Lean itself. It lists every main theorem with the axioms it depends on, every use of native_decide with its reason, and digests of the executables. CI fails if anything drifts.
---
# A machine-readable list of what you trust

"Verified" is a claim about a list of theorems, a list of axioms and a list of exceptions. In LeanRDF those lists lived in test files, as `#print axioms` pins written by hand, and in prose. They were correct, but nothing proved they were *complete*.

## Generated, not written

`leanrdf-trust` is a new package. It imports every module of the eight proven packages and asks Lean, through `Lean.collectAxioms`, what each declaration depends on. Its output, `trust-manifest.json`, lists:

- **78 main theorems**, each with its axioms. None goes beyond Lean's standard three, `propext`, `Classical.choice` and `Quot.sound`, and two need only `propext`.
- **Every declaration that depends on `native_decide`**, 19 of them, all in tests, with file, line and the written reason. Indirect uses are included: a theorem that uses a lemma proven by `native_decide` is listed too.
- **Source digests** of the five command-line tools: `leanrdf-check`, `-sparql`, `-shacl`, `-sg` and `-gate`.
- the toolchain, packages, commit and the recorded simplifications.

## What makes it fail

The tool exits with an error, and so does the CI job, when any of these happens:

- a library declaration, not just a main theorem, uses an axiom outside the three, such as a `sorry` or a forgotten `native_decide`;
- a hand-written `#print axioms` pin disagrees with what Lean computes;
- a theorem on the list no longer exists under that name;
- the result differs from the committed `manifest.lock.json`.

The lock deliberately leaves out file names and line numbers, so moving code does not churn it. Adding an axiom does.

## Detecting `native_decide` by its axiom

`native_decide` leaves a trace: every use adds an auxiliary axiom to the environment, named after the declaration. The manifest finds uses by those axioms, not by searching the source text, so a use hidden behind a macro or another lemma is still found. The name differs slightly depending on how the file is elaborated, so the detector matches the parts of the name rather than a fixed suffix.

## Reading it

You do not need to trust the manifest generator, because everything in it can be re-derived. Its claims are what `#print axioms` would tell you, one theorem at a time. What it adds is completeness: the list is every main theorem, the check covers every library declaration, and CI re-runs it on every change.
