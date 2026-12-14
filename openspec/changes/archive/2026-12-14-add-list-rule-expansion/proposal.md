## Why

`owlRules` and `owlClashRules` leave out every OWL 2 RL/RDF rule whose premise is an `rdf:List`, except `prp-spo2` for chains of two and three properties ([[simplifications#OWL 2 RL without list rules]]). The EL rules read intersections of two or three classes only ([[simplifications#EL rules for intersections of two or three classes]]). A `Rule` has a fixed list of body patterns, and a list premise has any length.

The cost is real. `owl:hasKey`, `owl:unionOf`, `owl:oneOf`, `owl:AllDifferent`, `owl:AllDisjointClasses` and `owl:AllDisjointProperties` derive nothing and expose no clash. Intersections of four classes, common in EL ontologies, classify nothing. Each of these is an incompleteness, never unsound, but a user sees `not derived` for entailments that OWL 2 RL promises.

The core already has a precedent for a finite derivation side over an infinite family: the container axioms are derived only for the `rdf:_n` that occur in the graph ([[simplifications#Container axioms only for occurring rdf:_n]], guard `containerMembership`). This change does the same for lists. The list rules become *templates*, one per OWL 2 RL list rule. For each length of an `rdf:List` that occurs in the data, the template is expanded into an ordinary fixed-arity `Rule` or `ClashRule`. Every instance, of every length, is proven sound, so the generator that picks the lengths is not trusted.

## What Changes

- New `ListTemplate` in the core (`LeanRDF/Entailment/Template.lean`; data, not a Lean function): a name, fixed patterns, a list head pattern, per-member patterns over indexed variables, a head, and a selection kind (`whole`, `each`, `pair`). `ListTemplate.instance n sel` builds the `Rule` for length `n` and selection `sel`; `ListClashTemplate.instance` builds the `ClashRule`.
- Templates for the OWL 2 RL list rules: `prp-spo2`, `prp-key`, `cls-int1`, `cls-int2`, `cls-uni`, `cls-oo`, `scm-int`, `scm-uni` (derivation); `prp-adp`, `cax-adc`, `eq-diff2`, `eq-diff3` (clash); and for EL, `el-int-e` and `el-int-i` for intersections of any length.
- `listLengths g`: the lengths of the well-formed lists in `g` reached from the object of a list-taking property, capped by `maxListLength` (64) and, for `pair` templates, `maxPairListLength` (16).
- `listRules g`, `elListRules g`, `listClashRules g`: the instances of the templates at those lengths, without the (template, length) pairs that a static rule already covers (`prp-spo2` at 2 and 3, `el-int-e` and `el-int-i` at 2 and 3).
- `OWLConds` gains the "only if" halves the new rules need: `unionOf`, `oneOf`, `hasKey`, `allDisjointClasses`, `allDisjointProperties`, `allDifferent` and `allDifferentDistinct`. `Vocab` gains the IRIs.
- Theorems (new): `ListTemplate.instance_sound`, `listRules_sound`, `elListRules_sound`, `listClashRules_sound`, `Derives.owlFor_sound_graph`, `Derives.elFor_sound_graph`, `checkClash_sound_owlFor`, `checkClash_sound_elFor`, and `prpSpo2T_instance_two`/`_three` (the static chain rules are instances).
- `leanrdf-check`: the `owl` and `el` regimes check against `Regime.rulesFor g` and `Regime.clashRulesFor g`, the static list plus the expansion for the data read. `checkRegime_sound` keeps its statement. The theorem names of `owl` and `el` verdicts become `Derives.owlFor_sound_graph`, `Derives.elFor_sound_graph`, `checkClash_sound_owlFor` and `checkClash_sound_elFor`.
- The envelope's `rules.digest` for `owl` and `el` becomes the digest of the *rule system*: the static rules, then one line per template, then the caps (`rulesDigestWith`). It does not depend on the graph. For `simple`, `rdf` and `rdfs` it is unchanged.
- The Elpi side (saturation, certification, clash search, `leanrdf-classify`, the demo and the oxilite bridge) builds its program from `rulesFor g`.

**Compatibility.** Every definition and theorem exported today keeps its name and statement: `owlRules`, `owlRLRules`, `owlRLDerivationRules`, `owlELRules`, `elRules`, `owlClashRules`, `prpSpo2Two`, `prpSpo2Three`, the ten EL rules, `Build.v`, `Build.c`, `Build.ty`, `Build.T`, `Build.R`, `Build.K`, `Build.int2`, `Build.int3`, `Build.ex`, `Build.sub`, `owlRules_sound`, `Derives.owl_sound`, `Derives.owl_sound_graph`, `checkClash_sound_owl`, `checkClash_sound_el`. Two things change for users:
- `OWLConds` has seven more fields, so code that *builds* an `OWLConds` value must supply them; this includes the 0.7.0 contributors' downstream PROV-O code. Code that only uses one is unaffected. `Graph.OWLEntails` relates more graphs, never fewer. The release that ships this change says so in its notes, as 0.7.0 did for `propertyChain`. To ease migration, `OWLConds.Base` (new) has exactly the 0.7.0 fields, and `OWLConds.ofNoLists` (new) builds an `OWLConds` from a `Base` and a proof that `owl:unionOf`, `owl:oneOf`, `owl:hasKey`, `owl:members` and `owl:distinctMembers` have empty extensions.
- Version-2 `owl` and `el` certificates carry a rules digest that no longer matches. They are rejected with `envelope: rules digest mismatch` and are re-bound with `--emit-envelope`, as [[decisions#Rules digest from a canonical rendering]] foresees for any rule change. Their proof DAGs are still accepted: no static rule changed name or body.

## Capabilities

### New Capabilities

None.

### Modified Capabilities

- `owl-rl`: list rule templates, their expansion and soundness; the new `OWLConds` fields; `prp-spo2` for chains of any length; the list clash rules; non-vacuity of the new fields.
- `owl-el`: intersections of any length.
- `certificate-check`: graph-dependent rule lists for `owl` and `el`, their theorem names, and the rules digest of a rule system.
- `elpi-bridge`: programs built from the expanded rule list of the data.

## Impact

**Roadmap:** Ontology/verification track, item O2. It depends on no other change of the track. `complete-owl-conditions` (O3) proves `OWLCondsFull.toOWLConds`. If O3 is archived first, this change extends that proof to its seven fields (task 1.4), each the "only if" half of a row O3 already transcribes. If this change is archived first, O3 covers the seven fields from the start (its task 3.1). No field or row changes in either order.

**Code:**
- `owl/LeanRDFOwl/Vocab.lean` (new IRIs), `Lists.lean` (list pattern lemmas), `Semantics.lean` (seven fields, `OWLConds.Base`, `NoListVocab`, `OWLConds.ofNoLists`); `owl/LeanRDFOwl/FullImplies.lean` if `complete-owl-conditions` is archived first;
- new `LeanRDF/Entailment/Template.lean` (`Selection`, `ListTemplate`, `ListClashTemplate`, `idxVar`, `ivar`, `listPats`, `instance`, `render`), beside `Rule`;
- new `owl/LeanRDFOwl/Templates.lean` (the fourteen templates, `listLengths`, `listRules`, `elListRules`, `listClashRules`, `owlRulesFor`, `owlELRulesFor`, `owlClashRulesFor`);
- new `owl/LeanRDFOwl/TemplateSoundness.lean`;
- `LeanRDF/Cert/Envelope.lean` (`rulesDigestWith`; `rulesDigest` unchanged);
- `check/LeanRDFCheck/Regime.lean`, `check/LeanRDFCheck/Cli.lean`;
- `elpi/LeanRDFElpi/{Demo,Classify,Certify}.lean`, `elpi/LeanRDFElpi/Oxilite/Run.lean`, `elpi/BenchMain.lean`;
- tests: `owl/OwlTests/{Templates,Model,Module,Axioms}.lean`, `check/CheckTests/`, `elpi/BridgeTests/`.

**tg.md sections touched:**
- binding decisions: [[decisions#OWL 2 RL as sound rules over a subset of the RDF-Based conditions]], [[decisions#EL classification by fixed-length lists and certified subsumptions]], [[decisions#Rules generated from Lean]], [[decisions#Rules digest from a canonical rendering]], [[decisions#Regimes as a closed inductive with a soundness theorem]], [[decisions#Horn rules matched by the checker]], [[decisions#Elpi finds, Lean checks]], [[decisions#Core, OWL and SHACL libraries are Lean modules]];
- superseded: [[decisions#Property chains as one rule per length]];
- binding constraints: [[constraints#OWL 2 RL rules]], [[constraints#OWL 2 RDF-Based Semantics]], [[constraints#OWL 2 EL profile]];
- simplifications: [[simplifications#OWL 2 RL without list rules]] is narrowed to the datatype rules and lists over the caps; [[simplifications#EL rules for intersections of two or three classes]] is narrowed to role chains, nominals, datatypes and lists over the cap; [[simplifications#A subset of the OWL 2 RDF-Based conditions]] no longer omits lists, unions, enumerations and keys;
- new decisions: *List rules as templates expanded per occurring length*, *Instances are sound for every length*, *Regime rule lists depend on the data*, *Rules digest of a rule system*, *Static list rules stay*.

**Requirements:**
- added: [[openspec:owl-rl#List rule templates]], [[openspec:owl-rl#List rule expansion]], [[openspec:owl-rl#List rule soundness]], [[openspec:owl-el#Intersections of any length]], [[openspec:certificate-check#Rules digest of a rule system]], [[openspec:elpi-bridge#Expanded rule lists]];
- modified: [[openspec:owl-rl#OWL conditions]], [[openspec:owl-rl#Property chains]], [[openspec:owl-rl#OWL 2 RL clash rules]], [[openspec:owl-rl#OWL non-vacuity]], [[openspec:certificate-check#Regimes]], [[openspec:certificate-check#Regime checker soundness]], [[openspec:certificate-check#Envelope verification]], [[openspec:certificate-check#Clash certificate checking]];
- depends on: [[openspec:certificates#Checker soundness]], [[openspec:inconsistency#Clash checker soundness]], [[openspec:owl-rl#OWL soundness]], [[openspec:owl-el#EL soundness]].
