## Why

`add-d-entailment` defines interpretations and entailment over a list `ds` of recognized XSD datatypes, but nothing can prove such an entailment yet. Rules, clash rules and the certificate checker work over D₀ = `{xsd:string, rdf:langString, rdf:dirLangString}`. GrdfD1 types a literal in object position only ([[simplifications#Datatype rules see asserted positions only]]). The two W3C RDF 1.2 semantics tests that need `xsd:integer` (`opaque-literal`, `malformed-literal`) are still skipped.

This change adds the rules, guards, clash rules and certificate checking over `ds`, and runs the two tests. It is part 2 of roadmap feature F8.

## What Changes

- **Guards.** `Guard.valueIn v d` (the value of `v` is in the value space of `d`) and `Guard.containsIllTyped ds v` (an ill-typed literal of a datatype in `ds` occurs in `v` at any depth), with `Guard.Holds`, `Guard.check`, `Guard.check_sound`, `Guard.render` cases in `LeanRDF/Cert/Envelope.lean`, Elpi code generation, and a Datalog export.
- **Rules.** GrdfD1 rules for each `d ∈ ds` in subject and object position, inside propositions under RDFS, and `GrdfD1-decimal-of-integer`. New rule lists `rdfRulesOver ds` and `rdfsRulesOver ds`, each proven sound for its `Over` relation. `rdfsRulesOver ds`, for every `ds` including `[]`, also has GrdfD1 in subject position and inside propositions for the three base datatypes.
- **`rdfsRules` and `rdfRules` do not change.** The new rules are only in the `Over` lists. `rulesDigest` hashes every rule of a list, and `Envelope.verify` rejects an envelope whose `rules.digest` differs from it. Since `rdfsRules` and `rdfRules` keep every rule, the digests of the recorded `rdfs` envelopes and of the `owl` envelopes (`owlRules = rdfsRules ++ owlRLRules`) stay valid.
- **Own regime and digest.** A certificate checked over `ds` binds the regime `<regime>+<ds>` (for example `rdfs+xsd:integer`) and `rulesDigest` of the `Over` list in its envelope. A base envelope checked over `ds`, or an `Over` envelope checked without `ds`, is rejected with `envelope: regime mismatch`.
- **Checking.** `checkQueryOver ds rules g q c := checkQuery rules (g.vnorm ds) (q.vnorm ds) c` with `checkQueryOver_sound`, `checkQueryOver_sound_rdf` and `checkQueryOver_sound_d`. The checker itself, `Derives` and the certificate format are unchanged.
- **Clashes.** Clash rules `d-clash-s`, `d-clash-p` and `d-clash-o` with the guard `containsIllTyped ds`, and `checkClash_sound_over_d`, `_rdf` and `_rdfs`: an accepted certificate gives `¬ ∃ I : XsdInterp ds, …`.
- **Command line.** `leanrdf-check --datatypes LIST` checks a certificate or a clash certificate over `ds` under `simple`, `rdf` or `rdfs`, and names the `Over` theorem and `ds` in the verdict. Without the option, behaviour is unchanged. Countermodels over `ds` come with `add-datatype-countermodels`.
- **W3C suite.** The runner reads each test's `ds`. `opaque-literal` is certified under D-entailment over `{xsd:integer}`, and `malformed-literal` gets an accepted clash certificate under RDF over `{xsd:integer}`. The seven `rdf:JSON` tests stay in the expected-not-run list.
- **Elpi.** The new rules are generated from Lean as before; the bridge precomputes `valueIn` facts for the literals of the input and saturates `g.vnorm ds`.

## Capabilities

### New Capabilities

None.

### Modified Capabilities

- `rdfs-entailment`: value guards, datatype rules over recognized datatypes, and GrdfD1 in every position for the base datatypes inside `rdfsRulesOver`. The `RDFS rule set` requirement is not modified.
- `certificates`: checking modulo values.
- `inconsistency`: clashes of ill-typed literals at any depth.
- `certificate-check`: the `--datatypes` option for certificates and clash certificates.
- `rdf-semantics`: the suite runner uses each test's recognized datatypes.

## Impact

**Roadmap:** Ontology/verification track, item O1, part 2 of 4 (roadmap F8). Depends on `add-d-entailment` (part 1) for `XsdInterp`, `XsdCore`, the `Over` relations and `vnorm`; archive after it. On the agreed track order (O6 → O5 → V1 → O1) it follows `add-rdfs-decision-procedure` (V1); because `rdfsRules` is not changed, V1's proofs over `rdfsRules` are not affected. Its `rdfs` clash rules over `ds` use `rdfsClashRules`, whose soundness without `IsWellTyped` comes from `tighten-lexical-checks` (O6). `shrink-trusted-base` (V2) exports the five existing guard kinds to Datalog; this change adds the export of its two new kinds (task 3.8). `add-datatype-countermodels` and `add-value-comparison-guards` depend on this change.

**Code:**
- `LeanRDF/Entailment/Rule.lean` (guards), `LeanRDF/Entailment/Rules.lean` and `Soundness.lean` (new rules, `rdfRulesOver`, `rdfsRulesOver`), `LeanRDF/Entailment/Clash.lean`, `LeanRDF/Cert/Check.lean` and `LeanRDF/Cert/Clash.lean` (`Over` theorems), `LeanRDF/Cert/Envelope.lean` (`Guard.render`), `LeanRDF/Cert/Datalog.lean`;
- `check/LeanRDFCheck/{Regime,Verdict,Cli}.lean`; `elpi/LeanRDFElpi/Codegen.lean` and the bridge; `elpi/BridgeTests/Rdf12Semantics.lean`, `data/rdf12-semantics/expected-not-run.txt`;
- `Tests/Entailment/`, `Tests/Cert/`, `Tests/Core/Axioms.lean`, `check/CheckTests/`;
- `site/content/docs/entailment.md`, `cli.md`.

**tg.md sections touched:**
- binding decisions: [[decisions#Horn rules matched by the checker]], [[decisions#Rules generated from Lean]], [[decisions#Rules digest from a canonical rendering]], [[decisions#Clash rules are a separate rule kind]], [[decisions#Graph queries with instance mappings]], [[decisions#Own certificate format with a Datalog export]], [[decisions#The W3C semantics suite in the bridge package]], [[decisions#Elpi finds, Lean checks]], [[decisions#Axiom-clean library]];
- binding constraints: [[constraints#RDF 1.2 entailment patterns]], [[constraints#Ill-typed literals have no denotation]], [[constraints#RDF 1.2 semantics test suite]];
- new decisions: *rdfsRules stays frozen*, *Over rule lists bind their own regime and digest*, *Checking modulo values by normalizing the graphs*, *Datatype rules in every position*, *Ill-typed literals clash at any depth*, *The suite runner reads the recognized datatypes*;
- narrowed simplification: [[simplifications#Datatype rules see asserted positions only]] (for the `Over` rule lists only; the default `rdf` and `rdfs` regimes keep it, see design *rdfsRules stays frozen*).

**Requirements:**
- added: `rdfs-entailment#Value guards`, `#Datatype rules over recognized datatypes`, `#Datatype typing in every position`; `certificates#Checking modulo values`; `inconsistency#Ill-typed literal clashes`; `certificate-check#Recognized datatypes option`;
- modified: [[openspec:rdf-semantics#RDF 1.2 semantics conformance]];
- depends on: [[openspec:certificates#Checker soundness]], [[openspec:inconsistency#Clash checker soundness]], [[openspec:certificate-check#Envelope verification]], and `rdf-semantics#XSD interpretations`, `#Entailment over recognized datatypes` and `#Value normalization` from `add-d-entailment`.
