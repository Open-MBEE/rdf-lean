## ADDED Requirements

### Requirement: Rules digest of a rule system
`rulesDigestWith rs ts caps` SHALL hash the rendering of the static rules `rs`, then one line per list template of `ts`, then the caps; with no template it SHALL equal `rulesDigest rs`. `Regime.digest r` SHALL be `rulesDigestWith` of the regime's static rules, templates and caps, and SHALL NOT depend on the data graph.

#### Scenario: RDFS digests do not change
- **WHEN** `Regime.digest` is computed for `simple`, `rdf` and `rdfs`
- **THEN** each equals `rulesDigest` of the regime's rule list, as before this change

#### Scenario: The OWL digest is the same for every graph
- **WHEN** two certificates under `owl` are written for graphs with different list lengths
- **THEN** their envelopes carry the same `rules.digest`

#### Scenario: A template change changes the digest
- **WHEN** one pattern of one template, or a cap, is changed in a test copy of the `owl` rule system
- **THEN** its digest differs from `Regime.digest .owl`

## MODIFIED Requirements

### Requirement: Regimes
The `leanrdf-check` package SHALL define the regimes `simple`, `rdf`, `rdfs`, `owl` and `el`, each with a name, a static rule list, a rule list for data `g` (`Regime.rulesFor`: `owlRulesFor g` for `owl`, `owlELRulesFor g` for `el`, the static list otherwise), an entailment and a theorem name. Names SHALL be read case-sensitively; an unknown name SHALL be an input error.

#### Scenario: Regime names round-trip
- **WHEN** each of the five regimes is printed by name and read back
- **THEN** it reads back to itself, and `RDFS` and `owl2` are rejected

#### Scenario: Each regime names its theorem
- **WHEN** the theorem name of each regime is asked for
- **THEN** `simple`, `rdf` and `rdfs` name `checkQuery_sound_simple`, `checkQuery_sound_rdf` and `checkQuery_sound`, and `owl` and `el` name `Derives.owlFor_sound_graph` and `Derives.elFor_sound_graph`

#### Scenario: Only OWL rule lists depend on the data
- **WHEN** `Regime.rulesFor r g` is computed for a graph with an intersection of four classes
- **THEN** it equals `r.rules` for `simple`, `rdf` and `rdfs`, and contains `cls-int1-4` for `owl` and `el-int-i-4` for `el`

### Requirement: Regime checker soundness
`checkRegime r g q c` SHALL run the verified checker for `r.rulesFor g`, and for `simple` SHALL also require every query triple to be well-formed. `checkRegime_sound` SHALL prove that `checkRegime r g q c = .ok ()` implies `r.Entails g q`. The theorem SHALL use no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.

#### Scenario: An accepted RDFS certificate gives RDFS entailment
- **WHEN** `checkRegime .rdfs` accepts the recorded certificate of `_:pet rdf:type ex:Mammal`
- **THEN** a Lean theorem `g.RDFSEntails q` is obtained from `checkRegime_sound`

#### Scenario: An accepted OWL certificate gives OWL entailment
- **WHEN** `checkRegime .owl` accepts a certificate that uses `prp-trp`
- **THEN** a Lean theorem `g.OWLEntails q` is obtained from `checkRegime_sound`

#### Scenario: An accepted list-rule certificate gives OWL entailment
- **WHEN** `checkRegime .owl` accepts a certificate that uses `cls-uni-3-2`
- **THEN** a Lean theorem `g.OWLEntails q` is obtained from `checkRegime_sound`

#### Scenario: The regime theorem is axiom-clean
- **WHEN** the axioms of `checkRegime_sound` are printed
- **THEN** they are among `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: A certificate is checked only under its regime
- **WHEN** a certificate that uses `rdfs9` is checked under `simple`
- **THEN** it is rejected with the reason `unknown rule rdfs9`

### Requirement: Envelope verification
With an envelope, `leanrdf-check` SHALL recompute the data and query digests and `Regime.digest` before checking, and require the envelope's `regime` to equal the regime in use. A mismatch SHALL be exit `2` with `envelope: graph digest mismatch`, `query digest mismatch`, `rules digest mismatch` or `regime mismatch`. `--emit-envelope OUT` SHALL write the accepted certificate as version 2. Version 1 SHALL be checked and reported unbound.

#### Scenario: A bound certificate is accepted
- **WHEN** a version-2 certificate written by `leanrdf-demo` is checked against the same data with the triples reordered and blank nodes renamed
- **THEN** it is accepted, and the JSON verdict carries the same `graph` digest as the envelope

#### Scenario: A certificate checked against other data is rejected
- **WHEN** the same certificate is checked against data with one unrelated triple added
- **THEN** it is rejected with `envelope: graph digest mismatch` and exit `2`, although the proof DAG alone would pass

#### Scenario: Version 1 is upgraded
- **WHEN** a version-1 certificate is checked with `--emit-envelope out.json`
- **THEN** the verdict says the input was unbound, and `out.json` is a version-2 certificate that passes envelope verification

#### Scenario: A 0.7.0 OWL certificate is re-bound
- **WHEN** a version-2 `owl` certificate written by 0.7.0 is checked
- **THEN** it is rejected with `envelope: rules digest mismatch`, its nodes alone are accepted, and `--emit-envelope` writes a certificate that passes

### Requirement: Clash certificate checking
With `--rules owl`, `el` or `rdfs` and a certificate with a `clash` member, `leanrdf-check` SHALL run `checkClash` with `r.rulesFor g` and the regime's clash rules for `g`, verify the envelope, and name `checkClash_sound_owlFor`, `checkClash_sound_elFor` or `checkClash_sound_rdfs`. Accepted SHALL exit 4 (`inconsistent`), rejected exit 2 (`rejected`). A clash certificate with `--query` SHALL exit 3.

#### Scenario: A clash certificate is verified
- **WHEN** `leanrdf-check --data cats.nt --rules owl --cert clash.json` runs on the cat-and-dog graph and the certificate written by `leanrdf-demo --profile owl --cert clash.json`
- **THEN** it prints `INCONSISTENT`, names `checkClash_sound_owlFor`, and exits 4

#### Scenario: A tampered clash certificate is rejected
- **WHEN** the same certificate is checked after its `clash` premises are reordered
- **THEN** `leanrdf-check` exits 2 with verdict `rejected`

#### Scenario: JSON verdict for a clash
- **WHEN** the verified clash certificate is checked with `--json`
- **THEN** the output has `"verdict": "inconsistent"`, `"exit": 4` and `"theorem": "checkClash_sound_owlFor"`

#### Scenario: A list clash is verified
- **WHEN** `leanrdf-check --rules owl` checks a clash certificate that uses `prp-adp-2-1-2` on `owl:AllDisjointProperties` with members `(ex:p ex:q)` and `ex:a ex:p ex:b . ex:a ex:q ex:b`
- **THEN** it exits 4 and names `checkClash_sound_owlFor`
