# elpi-bridge Specification

## Purpose
The untrusted search side of LeanRDF: RDF terms encoded for lean-elpi, Elpi clauses generated from the proven rule list, terminating semi-naive saturation, and the closure read back into Lean with each triple's rule and premises.

## Requirements

### Requirement: Term encoding
The bridge SHALL encode every RDF term and triple as an Elpi term in the signature of `saturate.elpi` (`rdf.iri`, `rdf.bnode`, `rdf.typed`, `rdf.lang`, `rdf.dirlang`, `rdf.tt`, `rdf.t`) and SHALL decode such terms back; decoding a term outside that signature SHALL be an error. A triple term SHALL be encoded as `rdf.tt S P O` with its components encoded recursively, and a directional literal as `rdf.dirlang Lex Tag Dir` with `Dir` the string `ltr` or `rtl`.

#### Scenario: Every term kind round-trips
- **WHEN** an IRI, a blank node, a simple literal with quotes and backslashes, a typed literal and a language-tagged literal are encoded and decoded
- **THEN** each decodes to itself, alone and inside a triple

#### Scenario: A malformed term is a decoding error
- **WHEN** an Elpi string is decoded as an RDF term
- **THEN** the result is an error

#### Scenario: RDF 1.2 terms round-trip
- **WHEN** a nested triple term and a directional literal are encoded and decoded, alone and inside a triple
- **THEN** each decodes to itself, and `rdf.dirlang "x" "en" "up"` is a decoding error

#### Scenario: Rules match triple terms as opaque terms
- **WHEN** `ex:p rdfs:range ex:C` and `ex:a ex:p <<( ex:b ex:q ex:c )>>` are saturated
- **THEN** the closure contains `<<( ex:b ex:q ex:c )>> rdf:type ex:C` and its certificate is accepted

### Requirement: Rule clauses
`stepClauses` SHALL generate the clauses of a Lean `Rule`:
- For a rule with premises, one `rdf.step Name Premises Head` clause per premise position. That premise is read from the last round and the others from all known triples, followed by one Elpi goal per guard. Triple-term patterns become Elpi triple-term terms with variables inside, so that Elpi unification matches inside triple terms.
- For a rule without premises, one `rdf.axiom Name Head` fact. `stepClauses` SHALL refuse such a rule if its head is not ground.

`program` SHALL load the driver with the clauses of a rule list, and saturation SHALL assert `rdf.is-cmp` for the container membership IRIs of the graph.

#### Scenario: One clause per premise
- **WHEN** the clauses of each rule of `rdfsRules` are generated
- **THEN** each rule with premises yields as many clauses as it has premises, and each axiom one fact

#### Scenario: Generated clauses load
- **WHEN** `program rdfsRules` is built
- **THEN** every clause typechecks and loads

#### Scenario: Guards and axioms run in Elpi
- **WHEN** a graph with a string literal, a language-tagged literal and `ex:seq rdf:_2 ex:a` is saturated under `rdfsRules`
- **THEN** the closure:
  - types the predicate, the resources and both literals;
  - contains the axioms and `rdf:_2 rdf:type rdfs:ContainerMembershipProperty`;
  - derives `ex:seq rdfs:member ex:a`;
  - does not type the language-tagged literal as `xsd:string`;
  - and the checker accepts every entry

#### Scenario: Proposition rules run in Elpi
- **WHEN** `ex:r rdf:reifies <<( ex:a ex:p <<( ex:c ex:q ex:d )>> )>> . ex:r ex:label "x"@en--rtl .` is saturated under `rdfsRules`
- **THEN** the closure:
  - types both triple terms `rdfs:Proposition`;
  - types the directional literal `rdf:dirLangString` and not `rdf:langString`;
  - types `ex:r` `rdfs:Resource`;
  - is finite;
  - and the checker accepts every entry

### Requirement: Saturation
`saturate rules g` SHALL return the closure of `g` under the rules: every triple of `g` and every derivable triple exactly once, each with the rule that produced it (`fact` for triples of `g`) and its premises in body order, every premise listed before the triple it justifies. Saturation SHALL terminate on graphs with `rdfs:subClassOf` and `rdfs:subPropertyOf` cycles.

#### Scenario: Cycles terminate
- **WHEN** `ex:A rdfs:subClassOf ex:B . ex:B rdfs:subClassOf ex:A . ex:x rdf:type ex:A .` is saturated
- **THEN** the closure adds exactly `ex:A rdfs:subClassOf ex:A`, `ex:B rdfs:subClassOf ex:B` and `ex:x rdf:type ex:B`

#### Scenario: Each triple once, premises first
- **WHEN** a chain of 12 `rdfs:subClassOf` links with one typed instance is saturated
- **THEN** the closure has 91 entries, no triple twice, and every premise before its conclusion

### Requirement: Golden closures
The bridge SHALL compute the hand-computed RDFS closures of the subclass, domain and range, and subproperty test graphs under `rdfsRules`.

#### Scenario: Subclass chain
- **WHEN** `ex:A ⊑ ex:B . ex:B ⊑ ex:C . ex:x rdf:type ex:A .` is saturated
- **THEN** the closure adds exactly `ex:A ⊑ ex:C`, `ex:x rdf:type ex:B` and `ex:x rdf:type ex:C`

#### Scenario: Domain and range
- **WHEN** `ex:p rdfs:domain ex:D . ex:p rdfs:range ex:R . ex:x ex:p ex:y .` is saturated
- **THEN** the closure adds exactly `ex:x rdf:type ex:D` and `ex:y rdf:type ex:R`

#### Scenario: Subproperty chain
- **WHEN** `ex:p ⊑ₚ ex:q . ex:q ⊑ₚ ex:r . ex:x ex:p ex:y .` is saturated
- **THEN** the closure adds exactly `ex:p ⊑ₚ ex:r`, `ex:x ex:q ex:y` and `ex:x ex:r ex:y`

### Requirement: Reflection
The closure SHALL be readable in Lean as entries with a conclusion, a rule name and premise triples, and SHALL support looking up the entry of a goal triple.

#### Scenario: Derivations read back
- **WHEN** `ex:x rdf:type ex:B` is looked up in the closure of `ex:A ⊑ ex:B . ex:x rdf:type ex:A .`
- **THEN** its entry names `rdfs9` with premises `ex:A ⊑ ex:B` and `ex:x rdf:type ex:A`, in that order

#### Scenario: Input triples are facts
- **WHEN** a graph of two triples is saturated
- **THEN** the first two entries are those triples, as `fact` with no premises

### Requirement: Expanded rule lists
Every Elpi entry point that reasons under OWL or EL (`leanrdf-demo --profile owl`, `leanrdf-classify`, the oxilite bridge with `--profile owl`, the benchmark) SHALL build its program with `program (owlRulesFor g)` or `program (owlELRulesFor g)` for its input graph `g`, and search for clashes with `owlClashRulesFor g`. The expansion SHALL be computed in Lean; Elpi SHALL NOT generate rules.

#### Scenario: A union derives in Elpi
- **WHEN** `ex:Pet owl:unionOf (ex:Cat ex:Dog ex:Fish) . ex:tom a ex:Fish .` is saturated under `owlRulesFor g`
- **THEN** the closure contains `ex:tom rdf:type ex:Pet` by `cls-uni-3-3`, and the checker accepts every entry

#### Scenario: Generated clauses load
- **WHEN** `program (owlELRulesFor g)` is built for the template test graph with lists of lengths 1 to 6
- **THEN** every clause typechecks and loads, and each instance yields as many clauses as it has premises

#### Scenario: A list clash is found
- **WHEN** `leanrdf-demo --profile owl` runs on a graph with `owl:AllDifferent` members `(ex:a ex:b)` and `ex:a owl:sameAs ex:b`
- **THEN** it reports the data inconsistent with a clash certificate using `eq-diff2-2-1-2`, which `leanrdf-check` accepts with exit 4
