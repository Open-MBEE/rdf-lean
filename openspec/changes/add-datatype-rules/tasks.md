## 1. Guards

- [x] 1.1 `LeanRDF/Entailment/Rule.lean`: `Guard.valueIn`, `Guard.containsIllTyped`; extend `Guard.Holds`, `Guard.check`, `Guard.check_sound`; annotate with `@tg: implements:: [[openspec:rdfs-entailment#Value guards]]`
- [x] 1.2 `LeanRDF/Cert/Envelope.lean`: `Guard.render` cases `valueIn(?v, <iri>)` and `containsIllTyped(<iri>,…, ?v)`; a `#guard` in `Tests/Cert/Envelope.lean` that the renderings of the seven guard kinds are pairwise different on sample arguments

## 2. Rules

- [x] 2.1 `LeanRDF/Entailment/Rules.lean`: `datatypeRulesOver`, `propositionDatatypeRulesOver`, `GrdfD1-decimal-of-integer`, datatype axioms, `rdfRulesOver`, `rdfsRulesOver`; `LeanRDF/Entailment/Soundness.lean`: `rdfRulesOver_sound`, `rdfsRulesOver_sound` over `XsdCore ds`; annotate with `@tg: implements:: [[openspec:rdfs-entailment#Datatype rules over recognized datatypes]]`
- [x] 2.2 `baseDatatypePositionRules`: GrdfD1 for the three base datatypes in subject position and inside propositions, sound under `RDFSCore`, included in `rdfsRulesOver ds` for every `ds`; annotate with `@tg: implements:: [[openspec:rdfs-entailment#Datatype typing in every position]]`
- [x] 2.3 Leave `rdfsRules`, `rdfRules` and the rule-count pin in `Tests/Entailment/Rules.lean` (`rdfsRules.length == 80`) unchanged; in `Tests/Cert/Envelope.lean` pin `rulesDigest rdfsRules`, `rulesDigest rdfRules` and `rulesDigest owlRules` to the digests bound in the recorded `rdfs` and `owl` envelopes (`examples/`, `check/CheckTests/data/`)

## 3. Checking, clashes and export

- [x] 3.1 `LeanRDF/Cert/Check.lean`: `checkQueryOver`, `checkQueryOver_sound`, `checkQueryOver_sound_rdf`, `checkQueryOver_sound_d`; annotate with `@tg: implements:: [[openspec:certificates#Checking modulo values]]`
- [x] 3.2 `LeanRDF/Entailment/Clash.lean`: `d-clash-s`, `d-clash-p`, `d-clash-o`, `dClashRulesOver`, soundness under `XsdCore ds` by induction on `denote`; `LeanRDF/Cert/Clash.lean`: `checkClash_sound_over_d`, `_rdf`, `_rdfs` (the last with `rdfsClashRules ++ dClashRulesOver ds`); annotate with `@tg: implements:: [[openspec:inconsistency#Ill-typed literal clashes]]`
- [x] 3.3 `elpi/LeanRDFElpi/Codegen.lean`: generate the new rules; `guardGoal` turns `valueIn` into a table lookup and `containsIllTyped` into `fail`; the bridge precomputes `valueIn` facts from the input's literals and saturates `g.vnorm ds`
- [x] 3.4 `LeanRDF/Cert/Datalog.lean`: `toDatalog` drops guards today, and so drops the new ones. If `shrink-trusted-base` (V2) has landed, its export lists only the five existing guard kinds; add `valueIn_<d>/1` and `containsIllTyped_<ds>/1` predicates with facts for every term `Guard.check` accepts, and extend V2's corpus cross-check to the certificates over `ds`. Done as: V2 has not landed, `toDatalog` drops every guard, the new ones included, so there is nothing to add here (recorded in `design.md`, *Implementation findings*)

## 4. Command line and suite

- [x] 4.1 `check/`: `--datatypes`, `Regime` with an optional `ds`, the envelope regime `<regime>+<ds>` and the digest of the `Over` list, the verdict fields `theorem` and `datatypes`, exit 3 on unknown names and on `owl` or `el`; annotate the option parser with `@tg: implements:: [[openspec:certificate-check#Recognized datatypes option]]`
- [x] 4.2 `elpi/BridgeTests/Rdf12Semantics.lean`: read `ds` from the sixth column of `index.txt`; run positive tests through `checkQueryOver`, `false` results through clash certificates over `ds`; update `expected-not-run.txt` to the seven `json-*` tests; keep the existing annotations for `rdf-semantics#RDF 1.2 semantics conformance`

## 5. Tests

- [x] 5.1 `Tests/Entailment/`: one test per scenario of `Value guards`, `Datatype rules over recognized datatypes` and `Datatype typing in every position`, each with `@tg: verifies:: [[openspec:rdfs-entailment#<Requirement>#<Scenario>]]` directly above it
- [x] 5.2 `Tests/Cert/`: one test per scenario of `Checking modulo values` and `Ill-typed literal clashes`, each with its `@tg: verifies::` annotation directly above it
- [x] 5.3 `elpi/BridgeTests/Rdf12Semantics.lean`: the new scenarios of `RDF 1.2 semantics conformance`, each with its `@tg: verifies::` annotation directly above it
- [x] 5.4 `check/CheckTests/`: one test per scenario of `Recognized datatypes option`, each with its `@tg: verifies::` annotation directly above it
- [x] 5.5 `Tests/Core/Axioms.lean`: pin the axioms of `Guard.check_sound`, `rdfRulesOver_sound`, `rdfsRulesOver_sound`, the three `checkQueryOver_sound*` and the three `checkClash_sound_over_*`
- [x] 5.6 Check that every certificate and clash certificate recorded before this change gets the same verdict without `--datatypes`

## 6. Docs and tg.md

- [x] 6.1 `site/content/docs/entailment.md`, `cli.md`: the `Over` rule lists, `--datatypes`, the envelope regime `<regime>+<ds>`, and that the default regimes are unchanged
- [x] 6.2 Record in `tg.md/decisions.md` the decisions of `design.md`: *rdfsRules stays frozen* (`- motivated_by:: [[decisions#Rules digest from a canonical rendering]]`), *Over rule lists bind their own regime and digest* (`- motivated_by:: [[decisions#Rules digest from a canonical rendering]]`), *Checking modulo values by normalizing the graphs* (`- motivated_by:: [[decisions#Horn rules matched by the checker]]`), *Datatype rules in every position* (`- motivated_by:: [[constraints#RDF 1.2 entailment patterns]]`), *New guards in the rendering, in Elpi and in Datalog* (`- motivated_by:: [[decisions#Elpi finds, Lean checks]]`), *Ill-typed literals clash at any depth* (`- motivated_by:: [[constraints#Ill-typed literals have no denotation]]`) and *The suite runner reads the recognized datatypes* (`- motivated_by:: [[constraints#RDF 1.2 semantics test suite]]`), each with an `introduced_by` edge to the section `add-datatype-rules` that task 6.4 adds to `tg.md/changes.md`; add `- constrains::` edges with `{strength: must}` from [[constraints#Ill-typed literals have no denotation]], [[constraints#RDF 1.2 entailment patterns]] and [[constraints#RDF 1.2 semantics test suite]] to the requirements listed under Constraints in `design.md`
- [x] 6.3 Narrow [[simplifications#Datatype rules see asserted positions only]] to the default `rdf` and `rdfs` regimes (the `Over` rule lists type literals in every position under RDFS); keep its `deviates_from::` and `explained_by::` edges, pointing `explained_by::` at *rdfsRules stays frozen*
- [x] 6.4 Add `add-datatype-rules` to `tg.md/changes.md`; add `rdfs-entailment`, `certificates`, `inconsistency` and `certificate-check` to the `openspec:` frontmatter of `tg.md/decisions.md` if missing
- [x] 6.5 Run `tg check`, `tg ontology check`, and `tg trace rdfs-entailment --gaps`, `tg trace certificates --gaps`, `tg trace inconsistency --gaps`, `tg trace certificate-check --gaps` and `tg trace rdf-semantics --gaps`, and close every gap
