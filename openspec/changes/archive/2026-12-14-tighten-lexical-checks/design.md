## Context

- `DInterp` (`LeanRDF/Semantics/Interpretation.lean`) has `strVal : String → Option Dom`, `strVal_inj` and `IL_str : IL (.typed s xsd.string) = strVal s`. Nothing says where `strVal` is `none` and nothing says where it is `some`: `strVal ≡ none` is a `DInterp`, in which no string literal denotes and, by `string_class` (`LeanRDF/Semantics/RDFS.lean`), the class `xsd:string` is empty.
- `LeanRDF/Entailment/Clash.lean` defines `SimpleInterp.WellTypedStrings`, `DInterp.IsWellTyped`, `RDFSClashCore := RDFSCore I ∧ I.WellTypedStrings`, `dClashString` and `dClashString_sound : dClashString.SoundIn RDFSClashCore`. `checkClash_sound_rdfs` (`LeanRDF/Cert/Clash.lean`) concludes `¬ ∃ I : DInterp, I.IsRDFS ∧ I.IsWellTyped ∧ I.Satisfies g`, and `Regime.Inconsistent .rdfs` in `check/LeanRDFCheck/Regime.lean` repeats it.
- [[decisions#The datatype clash is about xsd:string only]] chose this fallback because the test models define `strVal` as total: `Presentation.dinterp` (`strVal s := some (.lit (.typed s xsd.string))`, `IL l := some (.lit (normLit l))`) and the small-model family (`Tests/Semantics/SmallModel.lean`), on which the OWL test model (`owl/OwlTests/Model.lean`) is built.
- `Xsd.isStringLexical` is in `LeanRDF/Entailment/Rule.lean`, which the semantics does not import.
- The N-Triples parser checks IRIs with `iriForbidden` and `isAbsoluteIRI` (a scheme and `:`). Turtle resolves relative IRIs, then requires `isAbsoluteIRI`. Language tags are `[a-zA-Z]{1,8} ('-' [a-zA-Z0-9]{1,8})*` (`langDir`, `isLangTag`). N-Quads and TriG reuse these parsers.

## Goals / Non-Goals

**Goals:**
- Every `DInterp` leaves ill-typed `xsd:string` literals without a value and gives every well-typed one a value, as RDF 1.2 Semantics §7.1 requires, and the RDFS clash theorem states unsatisfiability over all RDFS interpretations.
- The parsers accept only IRIs that RFC 3987 accepts and language tags that BCP 47 calls well-formed.
- No rule-soundness theorem is weakened, and the RDFS clash theorem is strengthened. For `D = {rdf:langString, rdf:dirLangString, xsd:string}`, `DInterp` comes to be the class of D-interpretations §7.1 defines, so the entailment relations mean what the spec defines for that `D` (see *What changes in meaning*).

**Non-Goals:**
- Datatypes other than `xsd:string`. `add-d-entailment` (O1) handles ill-typed literals of the datatypes it recognizes, in its own interpretation structure.
- Validating the `IRI` type or the `Literal` constructors. Terms built by API stay unchecked.
- BCP 47 *validity* (§2.2.9 "valid"): the subtag registry, duplicate variants and duplicate singletons. Only well-formedness is required by RDF 1.2 Concepts §3.4.
- IRI normalization or comparison beyond character equality. RDF compares IRIs character by character.
- The SPARQL parser in `sparql/`. Its IRIs in queries are a separate input; a later change can reuse the checks.

## Decisions

### Ill-typed strings in every D-interpretation

`DInterp` gains two fields, one per direction of §7.1, which sets `IL("sss"^^xsd:string) = L2V(I(xsd:string))(sss)` with `L2V` defined exactly on the lexical space:

```
strVal_lex      : ∀ s, Xsd.isStringLexical s = false → strVal s = none
strVal_lex_some : ∀ s, Xsd.isStringLexical s = true  → (strVal s).isSome
```

Together they give the new theorem `DInterp.strVal_isSome_iff : (I.strVal s).isSome ↔ Xsd.isStringLexical s = true`. `DInterp.IsWellTyped` stays as a definition, and the new theorem `DInterp.isWellTyped : ∀ I : DInterp, I.IsWellTyped` is proven from `strVal_lex` and `IL_str`. `checkClash_sound_rdfs` drops the conjunct:

```
theorem checkClash_sound_rdfs {g : Graph} {c : Certificate}
    (h : checkClash RDFS.rdfsRules rdfsClashRules g c = .ok ()) :
    ¬ ∃ I : DInterp, I.IsRDFS ∧ I.Satisfies g
```

`RDFSClashCore` and `dClashString_sound` are unchanged; the proof supplies `I.isWellTyped`.

- **Alternative rejected:** keep the assumption. It makes the theorem about a class of interpretations the spec does not define.
- **Alternative rejected:** `strVal_lex` alone. Then `strVal ≡ none` stays a `DInterp`: no `xsd:string` literal denotes, `xsd:string` has an empty class, and `RDFEntails` still quantifies over interpretations §7.1 does not allow. For example the empty graph would not RDF-entail `_:b rdf:type xsd:string`, which it does under the spec.
- **Alternative rejected:** a total `strVal` with `IL_str` changed to `IL (.typed s xsd.string) = if isStringLexical s then strVal s else none`. Values would exist for ill-typed strings and be in the class `xsd:string` through `string_class`, which the spec rules out.
- **Reason:** two fields state §7.1 directly, and every theorem stated over `DInterp` keeps its text. Motivated by [[constraints#Ill-typed literals have no denotation]] and [[constraints#RDF 1.2 RDF interpretations]]; amends [[decisions#The datatype clash is about xsd:string only]].

**What changes in meaning.** `SimpleEntails` does not mention `DInterp` and is unchanged. `DEntails`, `RDFEntails` and `RDFSEntails` now quantify over the D-interpretations the spec defines, where before they quantified over a superset that let ill-typed strings have values and well-typed strings have none. `D` is a parameter of the spec, and for this `D` the class is now the spec's class: the old superset was a transcription error, and narrowing it is a correction. Each entailment theorem now states the spec's statement. Rule soundness is untouched: `Rule.SoundIn RDFSCore`, `Rule.SoundIn RDFCore` and `Derives.holdsIn` are stated over `SimpleInterp` predicates that do not mention `strVal`. The clash theorem becomes strictly stronger. Countermodel theorems (`¬ g.RDFSEntails q`) keep their text and now speak about the spec's class, because their presentations satisfy both new fields.

### Ill-typed strings get sort 0 in presentations

`litNormal` becomes false for `typed s xsd.string` with `isStringLexical s = false`, so such a carrier element has sort 0, as a literal with a non-lowercase tag does. `Presentation.interp` sets `IL l := none` for an ill-typed string and `some (.lit (normLit l))` otherwise; `dinterp` sets `strVal s := if isStringLexical s then some (.lit (.typed s xsd.string)) else none`, which gives `strVal_lex` and `strVal_lex_some` by unfolding the `if`. `sden` gives `none` for an ill-typed string. `kind_string_iff` becomes `P.kind (P.sortOf x) = .string ↔ ∃ s, Xsd.isStringLexical s = true ∧ x = .lit (.typed s xsd.string)`.

- **Alternative rejected:** a new sort kind for ill-typed strings. Nothing may be in it, so sort 0 does the job.
- **Reason:** the same mechanism already handles literals that no `IL` produces, so the lifting lemmas change in one place. Motivated by [[decisions#Countermodels as finite presentations]].

A graph that contains an ill-typed string now has no countermodel: `DataHolds` fails, and the checker rejects. That is correct, since the graph has no model.

### The small model and the OWL model follow

`Tests/Semantics/SmallModel.lean` sets `IL l := none` on ill-typed strings and makes `strVal` defined exactly on lexical strings, so both new fields hold; `Ty x xsd.string` requires a lexical string. The OWL test model inherits both and re-proves `isOWL` and `sample_model`. The vacuity graphs contain no ill-typed strings, so every model theorem keeps its statement.

- **Reason:** [[decisions#Semantics tested against vacuity]] and [[decisions#The extended model stays a model]] require that the stronger `DInterp` is still satisfiable, by kernel proofs without `native_decide`.

### Lexical checks at the syntax boundary

IRIs and language tags are checked where text becomes terms: the four parsers and the canonical serializers. `IRI` and `Literal` stay unvalidated structures.

- **Alternative rejected:** a subtype `{s : String // Rfc3987.isAbsoluteIri s}` for `IRI`. Every IRI constant, every vocabulary term, every `Term` producer in seven packages, and the Elpi bridge's term decoding would carry a proof. [[decisions#Literals are typed or language-tagged]] already chose unvalidated IRIs in the core.
- **Reason:** the parsers are where untrusted text enters, and the serializers are where LeanRDF writes text others read. The remaining gap, terms built by API, is recorded as the simplification *Lexical checks only at the syntax boundary*. Motivated by [[constraints#IRIs are RFC 3987 IRIs]] and [[constraints#Directional language-tagged strings]].

### BCP 47 proven, RFC 3987 tested

`Bcp47.WellFormed` transcribes the ABNF of BCP 47 §2.1 as an inductive predicate over the list of subtags (case-insensitive), and `Bcp47.isWellFormed_iff` proves the decider equal to it. `Rfc3987.isAbsoluteIri` is a recursive-descent recognizer of the `IRI` production of RFC 3987 §2.2 (`scheme ":" ihier-part [ "?" iquery ] [ "#" ifragment ]`), tested on vectors, not proven.

- **Alternative rejected:** prove the IRI recognizer against an inductive transcription. The RFC 3987 grammar has about forty productions, including IPv6 and IPvFuture literals; the proof would be large for a check that affects scope only.
- **Alternative rejected:** a regular expression with `LeanRDF.Text.Regex`. Its semantics is not proven either, and the error messages would not name the failing part.
- **Reason:** a language tag grammar is small and regular, so the proof is cheap and makes the parsers' tag rule a theorem. Neither check affects soundness: an IRI or tag only names a term. Motivated by [[decisions#Recursive-descent N-Triples parser]].

## Constraints

- RDF 1.2 Semantics §7.1 and XSD 1.1 Part 2 §3.3.1 ([[constraints#Ill-typed literals have no denotation]]) constrain `rdf-semantics#D-interpretations` and `inconsistency#Datatype clash` (must).
- RDF 1.2 Concepts §3.2 and RFC 3987 §2.2 ([[constraints#IRIs are RFC 3987 IRIs]]) constrain `rdf-core#IRI conformance` (must) and the decision *Lexical checks at the syntax boundary* (should, since API terms stay unchecked).
- RDF 1.2 Concepts §3.4 and BCP 47 §2.1, §2.2.9 ([[constraints#Directional language-tagged strings]]) constrain `rdf-core#Language tag conformance` (must).
- The W3C N-Triples, N-Quads, Turtle and TriG suites ([[constraints#RDF 1.2 N-Triples grammar]], [[constraints#Turtle 1.2 grammar]]) constrain the two parser requirements: every positive test must still parse.

## Risks / Trade-offs

- **A positive W3C syntax test may use an IRI RFC 3987 rejects.** → The suites run in `lake test`; any such test fails the build. If one is found, the recognizer is compared with RFC 3987 first. A real conflict between a W3C test and RFC 3987 is recorded in the new simplification, and that test is listed, never edited.
- **Rejecting input that was accepted before.** Data with malformed IRIs or tags, such as `en-a-b`, now fails to parse. → This is the intended effect. The error names the IRI or tag and the failing part, and the change is listed in the release notes when it ships.
- **The OWL model proof is the largest piece of work.** It was the reason for the fallback. → The model only needs `IL` undefined on ill-typed strings and those strings out of the class `xsd:string`; no OWL condition mentions literals, so the rework is local to `Ty` and `IL`.
- **Parse speed.** The RFC 3987 recognizer runs on every IRI read. → Measured on the largest W3C files and the benchmark data before and after.

- **Entailment statements now use the spec's class.** A reader comparing two versions sees the same theorem text with a different class behind it: ill-typed strings lose their values, and well-typed strings always have one. This corrects the transcription of §7.1; it does not weaken a soundness theorem, since the spec's entailment relation is the one the theorems are meant to state. → The release notes and the decision say so. `Rule.SoundIn` over `RDFSCore` and `RDFCore` does not mention `strVal` and is unchanged.

## Open Questions

- Should the SPARQL parser apply the same checks in this change? It is left out to keep the change small.
