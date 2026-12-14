## Context

- `add-d-entailment` gives `XsdInterp ds`, the core predicate `XsdCore ds`, the relations `DEntailsOver`, `RDFEntailsOver`, `RDFSEntailsOver`, and `Graph.vnorm ds` with `XsdInterp.satisfies_vnorm`.
- Rules are Horn rules with guards (`Guard`, `Guard.Holds`, `Guard.check`, `Guard.check_sound` in `LeanRDF/Entailment/Rule.lean`). `Guard` has five constructors: `containerMembership`, `stringLiteral`, `langLiteral`, `dirLangLiteral`, `illTypedString`. GrdfD1 types a literal in object position only ([[simplifications#Datatype rules see asserted positions only]]). Rules are generated into Elpi from Lean ([[decisions#Rules generated from Lean]]); `guardGoal` in `elpi/LeanRDFElpi/Codegen.lean` turns each guard into a table lookup.
- `rdfsRules := rdfsBasicRules ++ rdfsExtraRules ++ axiomRules` (80 rules, pinned in `Tests/Entailment/Rules.lean`), and `owlRules := RDFS.rdfsRules ++ owlRLRules`.
- `rulesDigest rs` (`LeanRDF/Cert/Envelope.lean`) is the SHA-256 of one `Rule.render` line per rule, guards included through `Guard.render`. `Envelope.verify` rejects an envelope whose `regime` differs from the regime in use, or whose `rules.digest` differs from `rulesDigest` of the rules in use, with `envelope: rules digest mismatch`. Version-2 `rdfs` envelopes are recorded in `examples/write-gate/ada-*.json`, `examples/certificate-check/kurt-person*.json` and `check/CheckTests/data/pets-*.json`; `owl` envelopes in `examples/inconsistency/cats-clash.json`, `examples/write-gate/tom-clash.json` and `check/CheckTests/data/cats-clash*.json`.
- `checkQuery rules g q c` checks fact nodes by membership in `g`. `Derives` is syntactic.
- Clash rules (`ClashRule`, `SoundIn`) are matched in Lean. `dClashString` covers an ill-typed `xsd:string` in object position.
- `toDatalog` (`LeanRDF/Cert/Datalog.lean`) drops every guard today. `shrink-trusted-base` (V2) exports each of the five guard kinds as a unary predicate with precomputed facts.
- The W3C RDF 1.2 semantics suite skips 9 tests: `opaque-literal` and `malformed-literal` need `xsd:integer`; seven need `rdf:JSON`. `index.txt` carries each test's recognized datatypes in its sixth column. `malformed-literal` has its ill-typed literal `"c"^^xsd:integer` inside a triple term.

## Goals / Non-Goals

**Goals:**
- Sound rule lists, clash rules and certificate checking over `ds`, with theorems for D-, RDF- and RDFS-entailment.
- No recorded envelope, verdict or proof over `rdfsRules` changes.
- The two `xsd:integer` tests of the W3C suite run.

**Non-Goals:**
- Countermodels over `ds` (`add-datatype-countermodels`) and comparison guards (`add-value-comparison-guards`).
- A `d` regime in `leanrdf-check`. D-entailment is `--rules simple --datatypes …`.
- `--datatypes` under `owl` or `el`. It is an input error there.
- Switching the default `rdfs` regime to `rdfsRulesOver []`.

## Decisions

### rdfsRules stays frozen

`rdfsRules` and `rdfRules` are not changed by this change. Every new rule, including the base-datatype position variants, goes into `rdfRulesOver ds` and `rdfsRulesOver ds` only.

- **Alternative rejected:** add the position variants to `rdfsRules`. `rulesDigest rdfsRules` is bound in the envelope of every recorded `rdfs` certificate, and through `owlRules = rdfsRules ++ owlRLRules` in every `owl` one. `Envelope.verify` would reject each with `envelope: rules digest mismatch`. The completeness proofs of `add-rdfs-decision-procedure` (V1), which are about the closure under `rdfsRules`, would have to be redone.
- **Reason:** the change stays additive: `Rule.render` of the existing rules does not change, because new `Guard` constructors do not change how the five existing ones render, so `rulesDigest rdfsRules`, `rulesDigest rdfRules` and `rulesDigest owlRules` keep their values. Motivated by [[decisions#Rules digest from a canonical rendering]]. Switching the default `rdfs` regime to `rdfsRulesOver []` is a separate step for a release: it re-binds the corpus with `--emit-envelope` and lets V1 drop its "literals asserted as objects" fragment condition in the same step.

### Over rule lists bind their own regime and digest

A certificate checked with `--datatypes` binds the regime `<regime>+<ds>` in its envelope, with `ds` written as the datatype IRIs in `DType` order joined by commas (`rdfs+xsd:integer,xsd:decimal`), and `rulesDigest` of the `Over` list. The order of the names on the command line does not matter.

- **Alternative rejected:** keep the regime name and rely on the digest alone. `rdfRulesOver []` is `rdfRules` and `simpleRules` has no rules at all, so the digest cannot tell an `rdf` or `simple` certificate over `ds` from a base one, although they prove different theorems.
- **Reason:** the envelope says what the certificate proves: the `Over` relation and the `ds` it is over. Motivated by [[decisions#Rules digest from a canonical rendering]] and [[decisions#Own certificate format with a Datalog export]].

### Checking modulo values by normalizing the graphs

The checker is reused on normalized graphs:

```
def checkQueryOver (ds) (rules) (g q : Graph) (c : Certificate) :=
  checkQuery rules (g.vnorm ds) (q.vnorm ds) c
theorem checkQueryOver_sound (h : checkQueryOver ds (rdfsRulesOver ds) g q c = .ok ()) :
    g.RDFSEntailsOver ds q
theorem checkQueryOver_sound_rdf (h : checkQueryOver ds (rdfRulesOver ds) g q c = .ok ()) :
    g.RDFEntailsOver ds q
theorem checkQueryOver_sound_d (hq : ∀ t ∈ q, t.WellFormed)
    (h : checkQueryOver ds RDFS.simpleRules g q c = .ok ()) : g.DEntailsOver ds q
```

Each follows from `checkQuery`'s generic soundness over a class, the rule-list soundness over `XsdCore ds`, and `XsdInterp.satisfies_vnorm` on both sides.

- **Alternative rejected:** accept a fact node whose conclusion equals a triple of `g` up to values. `Derives` would need a value-aware base case, and every soundness proof over `Derives` would change.
- **Alternative rejected:** a "same value" rule. Its head would need a literal that is not in the body, which the Horn format does not allow.
- **Reason:** `checkQuery`, `Derives`, the certificate format and its proofs are unchanged. The Elpi bridge saturates the normalized graph. Motivated by [[decisions#Horn rules matched by the checker]] and [[decisions#Graph queries with instance mappings]].

### Datatype rules in every position

`Guard.valueIn v d` holds when `σ v` is a well-typed literal of `d`: its datatype is `d`, and its lexical form has a value, which is in the value space of `d`. GrdfD1 for `d ∈ ds` is generated in object position (`?x ?a ?l`), subject position (`?l ?a ?y`) and, under RDFS, inside a proposition (`<<( ?a ?b ?l )>> rdf:type rdfs:Proposition` and the subject form), with head `?l rdf:type d`. `GrdfD1-decimal-of-integer` (`?l rdf:type xsd:integer` with `valueIn ?l integer` ⇒ `?l rdf:type xsd:decimal`) types an integer literal `xsd:decimal` when both are in `ds`, in every position where it is typed `xsd:integer`. `rdfRulesOver ds = rdfRules ++ datatypeRulesOver ds` and `rdfsRulesOver ds = rdfsRules ++ baseDatatypePositionRules ++ datatypeRulesOver ds ++ propositionDatatypeRulesOver ds ++ (datatype axioms for ds)`. Soundness is proven against `XsdCore ds`.

`baseDatatypePositionRules` are the same position variants for the three base datatypes. They are part of `rdfsRulesOver ds` for every `ds`, including `[]`, and are sound under `RDFSCore`. Under RDFS every denoting triple term is typed `rdfs:Proposition` by the Grdfs14 rules, so literals at any depth are typed. The RDF regime has no proposition typing, so there a literal inside a triple term is still not typed.

- **Alternative rejected:** a guard "the literal occurs at any depth" with a head that names it. The head variable would not occur in the body.
- **Alternative rejected (implementation finding):** `valueIn v d` true for every literal whose value is in the value space of `d`, whatever its datatype, so that it accepts `"7"^^xsd:integer` for `xsd:decimal`. A guard does not know `ds`, and GrdfD1 for `d` is sound only on literals that `ds` recognizes: with `ds = [decimal]`, `"7"^^xsd:integer` is not recognized, its denotation is unconstrained and need not be in `ICEXT(I(xsd:decimal))`; with `ds = [integer]`, `"1.0"^^xsd:decimal` has a value in the value space of `xsd:integer` but is not recognized either. The guard pins the datatype instead, and `GrdfD1-decimal-of-integer` gives integers their `xsd:decimal` type when both datatypes are recognized. A decimal literal with an integer value, such as `"1.0"^^xsd:decimal`, is not typed `xsd:integer`: an incompleteness, never unsound.
- **Names.** The rules for `d ∈ ds` are `GrdfD1-value-<d>` with the suffixes `-s`, `-in-s` and `-in-o` for the positions, so that they never take the name of a base rule (`GrdfD1-string` is the `xsd:string` rule of `rdfsRules`); the base position variants are `GrdfD1-string-s`, `GrdfD1-langString-in-o`, …. The rule lists over `ds` depend only on the set `ds`: they are generated over `DType.canon ds`, the datatypes of `ds` in `DType` order, so rule names stay unique and the digest does not depend on how `ds` is written. The axiom `xsd:string rdf:type rdfs:Datatype` is in `axiomRules` already and is not repeated.
- **Reason:** the proposition rules already reach every depth, and the new rules piggyback on them. Motivated by [[constraints#RDF 1.2 entailment patterns]] (rdfD1 applies to every literal that appears) and [[decisions#Rules generated from Lean]].

### New guards in the rendering, in Elpi and in Datalog

`Guard.render` gets one case per new constructor: `valueIn(?v, <iri>)` and `containsIllTyped(<iri>,…, ?v)`, with the datatype IRIs in N-Triples syntax. The rendering stays injective on guards, so `rulesDigest` still distinguishes every rule list. `guardGoal` turns `valueIn` into a lookup in a table the bridge fills from the input's literals (`rdf.is-val`), and `containsIllTyped` into `fail`, as for `illTypedString`, because clash rules are matched in Lean. `toDatalog` drops guards today; once `shrink-trusted-base` (V2) exports guards as unary predicates, `valueIn v d` becomes a predicate `valueIn_<d>/1` and `containsIllTyped ds v` a predicate `containsIllTyped_<ds>/1`, each with a fact for every term of the graph and of the certificate's conclusions that `Guard.check` accepts.

- **Alternative rejected:** leave the new guards out of the Datalog export after V2. CertifyingDatalog would check a more permissive program for every certificate over `ds`.
- **Reason:** the facts are computed by untrusted code, and the checker re-decides every guard. Motivated by [[decisions#Elpi finds, Lean checks]] and [[decisions#Own certificate format with a Datalog export]].

### Ill-typed literals clash at any depth

`Guard.containsIllTyped ds v` holds when a literal of a datatype in `ds` with no value occurs in `σ v` at any depth. Clash rules `d-clash-s`, `d-clash-p` and `d-clash-o` (`?s ?p ?o` with the guard on one position) are sound in `XsdCore ds`: a term that contains a non-denoting literal does not denote (induction on `denote`), so the triple is false. They form `dClashRulesOver ds`, used under D and RDF; under RDFS the clash rules are `rdfsClashRules ++ dClashRulesOver ds`.

```
theorem checkClash_sound_over_rdf
    (h : checkClash (rdfRulesOver ds) (dClashRulesOver ds) g c = .ok ()) :
    ¬ ∃ I : XsdInterp ds, I.IsRDF ∧ I.Satisfies g
```

and `checkClash_sound_over_d` (no condition) and `checkClash_sound_over_rdfs` (`IsRDFS`) likewise. `malformed-literal` has its ill-typed literal inside a triple term, so the depth matters.

- **Alternative rejected:** `d-clash-o` on the object only, as `dClashString` does. `malformed-literal` would not be certified.
- **Reason:** motivated by [[constraints#Ill-typed literals have no denotation]] and [[decisions#Clash rules are a separate rule kind]].

### The suite runner reads the recognized datatypes

For each test, the runner reads `ds` from `index.txt`. A positive test of regime `simple` with a non-empty `ds` is D-entailment, checked by `checkQueryOver ds simpleRules` (`checkQueryOver_sound_d`); of `RDF` or `RDFS`, by `checkQueryOver ds` with the regime's `Over` rules. A test whose result is `false` passes when a clash certificate over `ds` is accepted under its regime. Tests with an empty `ds` run as today.

- **Reason:** motivated by [[constraints#RDF 1.2 semantics test suite]] and [[decisions#The W3C semantics suite in the bridge package]].

## Constraints

- RDF 1.2 Semantics §7.1 ([[constraints#Ill-typed literals have no denotation]]) binds `inconsistency#Ill-typed literal clashes` (must).
- RDF 1.2 Semantics §8.1.1 and §9.2.1 ([[constraints#RDF 1.2 entailment patterns]]) bind `rdfs-entailment#Datatype rules over recognized datatypes` and `#Datatype typing in every position` (must).
- The W3C RDF 1.2 semantics suite ([[constraints#RDF 1.2 semantics test suite]]) binds `rdf-semantics#RDF 1.2 semantics conformance` (must).

## Risks / Trade-offs

- **Positive certificates over normalized graphs.** A certificate is about `g.vnorm ds`, not `g`. Its fact nodes may show `"42"` where the data says `"042"`. → The verdict prints the theorem over `g`; `--datatypes` is required to check such a certificate, and without it the checker rejects it, as before.
- **Two rule lists per regime.** `rdfsRules` and `rdfsRulesOver []` differ, so the default regime keeps the position simplification. → Recorded in the narrowed simplification; switching is one release step (see *rdfsRules stays frozen*).
- **Elpi facts for `valueIn`.** One fact per literal of the input and datatype of `ds`. → Linear in the literals; rule heads reuse body terms, so no new literals appear during saturation.

## Implementation findings

- **`valueIn` pins the datatype.** See *Datatype rules in every position*: a guard that accepted every literal with a value in the value space of `d` would make GrdfD1 unsound for a `ds` that does not recognize the literal's own datatype. The scenario `Value guards#valueIn accepts integers as decimals` is replaced by `#valueIn accepts well-typed literals of its datatype`; integers get their `xsd:decimal` type from `GrdfD1-decimal-of-integer`, whose premise is the `xsd:integer` typing, so it applies in every typed position.
- **Soundness classes.** `rdfRulesOver_sound` is stated over `RDFXsdCore ds := RDFCore ∧ XsdCore ds`, `rdfsRulesOver_sound` over `RDFSXsdCore ds := RDFSCore ∧ XsdCore ds ∧ XsdDatatypes ds` (the datatype axioms need `I(d) ∈ ICEXT(I(rdfs:Datatype))`, which `XsdCore` does not contain). `dClashRulesOver_sound` needs only `IllTypedNone ds`, the `IL_xsd_none` condition, which every `XsdInterp ds` has without `IsRDF`; this is what `checkClash_sound_over_d` uses. `dClashRulesOver_sound_core` states it under `XsdCore ds`.
- **Rule names and order.** The rule lists over `ds` are generated over `DType.canon ds`, so names are unique for every `ds` (tested on all 32 subsets) and the digest does not depend on the order of `ds`. Rules over `ds` are named `GrdfD1-value-<d>[-s|-in-s|-in-o]`; the base position variants `GrdfD1-<base>-s`, `-in-s`, `-in-o`.
- **Digests.** `rulesDigest rdfsRules` and `rulesDigest owlRules` equal the digests bound in the recorded envelopes and are pinned in `Tests/Cert/Envelope.lean`, `Tests/Entailment/Datatypes.lean` and `owl/OwlTests/Rules.lean`; no `rdf` envelope is recorded, and `rulesDigest rdfRules` is pinned at its value before this change. No recorded envelope changed.
- **Command line.** `Regime` keeps its five constructors; the optional `ds` is `Args.datatypes`, and `Regime.rulesOver`, `overName`, `checkRegimeOver` and `checkRegimeClashOver` (with their soundness theorems) take it. With `--datatypes`, a clash certificate is also checked under `simple` and `rdf`. The JSON field `datatypes` is the string `D = {…}`, as for a countermodel verdict. A countermodel with `--datatypes` is an input error until `add-datatype-countermodels`. The corpus file takes an optional sixth column with the `--datatypes` value.
- **Datalog.** `shrink-trusted-base` (V2) has not landed: `toDatalog` drops every guard, the new ones included, and there is no guard export or corpus cross-check to extend (task 3.4).
- **tg.md edges.** `tg check` does not resolve `[[openspec:…]]` links from `tg.md/` to requirements of an unarchived change, so the `constrains::` edges of *Constraints* point at the decisions that realize the requirements, with a `note` naming the requirement.

## Open Questions

- Should `leanrdf-check` default `--datatypes` to all five types when the data contains a literal of one of them? This change keeps the default empty, so existing verdicts are unchanged.
