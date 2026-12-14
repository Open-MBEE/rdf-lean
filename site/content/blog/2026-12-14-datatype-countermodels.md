---
title: "Refuting over datatypes: \"1\" is not \"2\""
date: 2026-12-14
summary: LeanRDF's countermodels now understand the recognized XSD datatypes, so it can prove that "1"^^xsd:integer and "2"^^xsd:integer are different, and that "042" and "42" are not, with the same checked evidence as before.
---
# Refuting over datatypes

LeanRDF proves non-entailment with *countermodels*: finite presentations of an interpretation in which the data holds and the query fails, checked by a verified model checker. Those countermodels knew three datatypes, `xsd:string` and the two language-string types. Every other literal was opaque, a value with no structure.

That made some easy questions unanswerable. Does `ex:a ex:p "1"^^xsd:integer` entail `ex:a ex:p "2"^^xsd:integer`? Clearly not, but a countermodel that treats both literals as opaque could not show it soundly. Recognizing `xsd:integer` means *some* integer literals denote the same value, and an opaque model cannot tell which.

## Countermodels over `ds`

Presentations now have value kinds for `integer`, `decimal`, `boolean` and `dateTime`. A literal of a recognized datatype gets the sort of its *value*, so `"042"` and `"42"` share a sort and `"1"` and `"2"` do not. The new checker `checkCountermodelOver ds` has the same four soundness theorems as the old one (simple, RDF, RDFS and consistency), now for interpretations over `ds`.

```sh
cd check
lake exe leanrdf-check --rules rdf --datatypes xsd:integer --data CheckTests/data/integer-1.nt \
  --query CheckTests/data/integer-2.nt --countermodel CheckTests/data/integer-different-values.json
# Verdict: REFUTED, by checkCountermodelOver_sound_rdf, relative to D₀ and xsd:integer (exit 5)
```

The verdict always names the datatypes it is relative to. A refutation over `[integer]` is a refutation for interpretations that recognize integers, not a claim about every datatype map.

## The other direction is a theorem too

`"042"^^xsd:integer` *does* entail `"42"^^xsd:integer` over `[integer]`. The test suite proves that, and also proves that `checkCountermodelOver` can accept no presentation for that pair under any regime. When the finder proposes a candidate for it anyway, the checker rejects it. The finder is untrusted, and here that matters.

## Building beside, not over

V1's completeness proof, which says the decision procedure never answers "unknown" on its fragment, unfolds the old model definitions. Changing them would have meant re-proving V1. Instead the datatype-aware layer sits beside the old one, and for an empty datatype list it reduces to the old functions by `rfl`. Every recorded countermodel reads with `datatypes = []` and gets the same verdict as before.

Whether V1's decision procedure itself can be lifted to `ds`, with a completeness theorem over datatypes, is the open question this leaves.
