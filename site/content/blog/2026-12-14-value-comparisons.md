---
title: Comparing values in rules, including dateTimes without a timezone
date: 2026-12-14
summary: LeanRDF rules can now compare exact XSD values (age ≥ 18, expires before now) with a guard whose meaning is proven in every interpretation. The dateTime order follows XSD 1.1, including the case where a missing timezone makes two times incomparable.
---
# Comparing values in rules

Policies are full of comparisons. An adult is someone whose age is at least 18, a token is valid if it expires after now, and a payment needs approval above 10,000. LeanRDF's rules could match patterns and test a few properties of terms, but they could not compare values. This change adds that, as the last piece of the datatype series.

## A guard over values

```lean
Guard.valueCompare (op : CmpOp) (a b : GArg)   -- op ∈ lt, le, eq, ne, ge, gt
```

A rule like "anyone with an age ≥ 18 is an Adult" becomes a body pattern plus the guard `.valueCompare .ge (.var "age") (.lit "18"^^xsd:integer)`. The guard compares *values*, so `"042"^^xsd:integer` passes, and its meaning is a theorem: `Guard.valueCompare_denote` says that in every interpretation recognizing the datatypes, both literals denote, and they denote the same thing exactly when their values are equal.

For policy rules there is a ready-made entry point:

```lean
theorem checkQueryOver_sound_with
    (hx : ∀ r ∈ extra, r.SoundIn (fun I => RDFSXsdCore ds I ∧ C I))
    (h : checkQueryOver ds (RDFS.rdfsRulesOver ds ++ extra) g q c = .ok ()) :
    ∀ I : XsdInterp ds, I.IsRDFS → C I.toSimpleInterp → I.Satisfies g → I.Satisfies q
```

Prove each extra rule sound in the class `C` of interpretations where the policy's domain conditions hold, and every accepted certificate is a theorem about that class.

## dateTimes are only partially ordered

XSD 1.1 is careful about time. A dateTime without a timezone, `2026-12-14T10:00:00`, could be anywhere from −14:00 to +14:00. So `a < b` holds only if it holds for *every* timezone the missing one could take. Otherwise the two are incomparable.

`DateTime.Lt` writes that definition out, and `DateTime.compare?_spec` proves that the existing comparison function decides it, `none` for incomparable included. A rule whose guard compares incomparable values does not fire. LeanRDF gives no answer there rather than guess.

One more consequence: since the [canonical form now keeps the timezone]({{BASE}}/blog/2026-12-13-xsd-datatypes/), `10:00+02:00` and `08:00Z` are the same instant but different values. The comparison returns `none` for that pair, so `eq` does not fire on it, and `ne` does. That is incomplete, but never unsound, and it is recorded.

## Elpi without a quadratic table

The search side, in Elpi, needs to evaluate these guards during saturation. Materializing every pair of literals would be quadratic. Instead the bridge keeps one value per literal and answers each comparison on demand with the same verified `DValue.compare?`. Rule lists without comparison guards pay nothing.

## What this enables

The next change, policy decisions, uses these guards for numeric and temporal conditions. The decision procedure makes PERMIT and DENY total on its fragment, and value comparisons make the policies worth writing.
