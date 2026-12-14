## Context

- `XsdValue.compare?` (`LeanRDF/Xsd/Compare.lean`) compares values with SPARQL numeric promotion, including `double` and `float`. `compare_integer_iff`, `compare_decimal_iff` and `compare_integer_decimal` relate it to `Int` and `Rat`. `DateTime.compare?` (`LeanRDF/Xsd/DateTime.lean`) implements the XSD 1.1 partial order and gives `none` for an indeterminate pair; it has no proven specification.
- `add-d-entailment` gives `DValue` (`str | num (q : Rat) | bool | dateTime`) and `Literal.dvalue?`; `add-datatype-rules` gives the guards `valueIn` and `containsIllTyped` with their `Guard.render` cases, `guardGoal` lookups and Datalog predicates.
- lean-elpi's `cmp_term` orders only numbers and strings ([[constraints#cmp_term orders only numbers and strings]]), so the bridge cannot compare values in Elpi.

## Goals / Non-Goals

**Goals:**
- A comparison guard whose meaning is the order of the values an `XsdInterp` gives.
- A decision procedure for it, proven to agree.

**Non-Goals:**
- Comparisons of `double`, `float` or other unrecognized datatypes.
- Arithmetic in rules (sums, differences of dates). Rule heads still reuse body terms.
- Using comparisons in `rdfsRulesOver` or `rdfRulesOver`.

## Decisions

### Comparison guards over exact values

`Guard.valueCompare (op : CmpOp) (a b : GArg)`, with `CmpOp := lt | le | eq | ne | ge | gt` and `GArg := var n | lit l`. `Holds` is defined through the semantic order `DValue.Lt`: `<` on `Rat` for numbers, `false < true` for booleans, the code-point order for strings, and the XSD 1.1 partial order for `dateTime` (the timeline order when the pair is determinate). `eq` and `ne` are equality of values, not of literals, and hold only when both sides have values. `check` uses `DValue.compare?`, and `Guard.check_sound` covers it through `compare_decimal_iff` and a new `DateTime.compare?_spec`:

```
theorem DValue.compare?_spec :
    (DValue.compare? a b = some .lt ↔ DValue.Lt a b) ∧
    (DValue.compare? a b = some .eq ↔ a = b) ∧
    (DValue.compare? a b = some .gt ↔ DValue.Lt b a)
```

- **Alternative rejected:** reuse `XsdValue.compare?`, which promotes to floats for `double`. Doubles are not recognized, and float comparison is not proven.
- **Alternative rejected:** compare literals by their lexical forms. `"18.0"^^xsd:decimal` and `"18"^^xsd:integer` would differ.
- **Reason:** comparisons in rules mean what they say about the values the interpretation gives. Motivated by [[constraints#XSD datatypes]] and [[decisions#Exact XSD values with proven canonical forms]].

### Comparison facts precomputed outside Elpi

`Guard.render` renders `valueCompare(<op>, <arg>, <arg>)`, with variables as `?name` and literals in N-Triples syntax. `guardGoal` turns it into a lookup in a table `rdf.cmp-<op>` that the bridge fills for the pairs of literals of the input. Rule heads reuse body terms, so the literals of a closure are those of the input. The table is built only when a rule with a comparison guard is in the rule list. After `shrink-trusted-base` (V2), `toDatalog` exports `valueCompare op` as a binary predicate `valueCompare_<op>/2` with the same facts.

- **Alternative rejected:** implement value comparison in Elpi. `cmp_term` does not order rationals or dates.
- **Reason:** the facts are untrusted, and the checker re-decides every guard. Motivated by [[constraints#cmp_term orders only numbers and strings]] and [[decisions#Elpi finds, Lean checks]].

## Constraints

- XSD 1.1 Part 2 §3.3.3 and §3.3.7 ([[constraints#XSD datatypes]]) bind `xsd-values#Semantic value order` (must).
- lean-elpi's `cmp_term` ([[constraints#cmp_term orders only numbers and strings]]) binds the decision *Comparison facts precomputed outside Elpi* (must).

## Risks / Trade-offs

- **Comparison facts are quadratic in the literals of the input.** → They are generated only when a rule with a comparison guard is in the rule list, and only for pairs of the same kind.
- **`DateTime.compare?_spec` needs the XSD 1.1 partial order transcribed.** → It is integer arithmetic over `daysFromCivil` and the ±14:00 window; if the indeterminate case proves too costly, `dateTime` comparisons are left out of `Guard.Holds` for this change and recorded.
- **Not kernel-safe.** `valueCompare` uses `Rat` and string parsing. → It stays on `native_decide` paths until `shrink-trusted-base` shows it reduces.

## Implementation findings

- **The dateTime order, transcribed.** `DateTime.Lt a b` holds when `a` is before `b` on the timeline for every offset in −14:00 … +14:00 that a missing timezone may take (the same offset for both values when both lack one); `DateTime.TimeEq` is equality for every such offset. `DateTime.compare?_spec` proves that the existing `DateTime.compare?` decides them, so its endpoint test (±14 hours) is the quantified order. The proof is linear arithmetic over the timeline, and the indeterminate case stayed in scope.
- **Same instant, different timezones.** `DValue.dateTime` keeps the timezone (the value of `add-d-entailment`), so `"…T10:00:00+02:00"` and `"…T08:00:00Z"` are XSD-equal but distinct values. `compare?_spec` requires `eq` exactly for equal values, so `DValue.compare?` gives `none` for such a pair, and `le`, `eq` and `ge` reject it: an incompleteness, never unsound. `ne` accepts it, as the values differ.
- **Values of different kinds are `ne`.** `ne` is inequality of values, so it holds for `num 1` and `bool true`; only a side without a value makes it false.
- **Guards over two variables.** `Guard.var` became `Guard.vars : Guard → List String` (the arguments' variables for `valueCompare`), and `Guard.check_congr` takes agreement on all of them. `leanrdf-decide`'s `Rule.Saturable` checks every variable of a guard; the decide proofs follow.
- **Meaning in interpretations.** `Guard.valueCompare_denote` states the guard's meaning under `XsdCore ds` for recognized literals: both denote, the values stand in `op`, and they denote the same element exactly when the values are equal. `checkQueryOver_sound_with` checks a certificate under `rdfsRulesOver ds ++ extra` and is sound in the RDFS interpretations recognizing `ds` of any class in which the extra rules are sound; it is the entry point for the domain rules of F9.
- **Comparison table in Elpi.** The bridge does not materialize the quadratic table of pairs. When a rule of the list compares values, `Closure.vals` keeps the value of every interned literal (linear), and the builtins `rdf.cmp-<op>` decide a pair with `DValue.compare?` when Elpi asks; it is the same relation, `ne` across kinds included. Literal arguments of the guard are interned as rule constants. `Closure.extend` adds the values of new literals.
- **Datalog.** `shrink-trusted-base` (V2) has not landed: `toDatalog` drops every guard, `valueCompare` included (task 2.4).
- **Digests.** `rulesDigest rdfsRules` and `rulesDigest rdfRules` are unchanged (pinned in `Tests/Cert/Envelope.lean` and `Tests/Entailment/Datatypes.lean`), and so is `owlRules` (pinned in `owl/OwlTests/Rules.lean`). No recorded envelope changed.
- **tg.md edges.** As in `add-datatype-rules`, `tg check` does not resolve `[[openspec:…]]` links from `tg.md/` to requirements of an unarchived change, so the `constrains::` edge of [[constraints#XSD datatypes]] for `xsd-values#Semantic value order` points at the decision *Comparison guards over exact values*, with a `note` naming the requirement.
