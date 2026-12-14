---
type: Simplification
source: "per section: see each simplification's source:: line"
---
# Simplifications

Knowing departures of the formalization from the W3C texts. Code that implements one carries a `-- SIMPLIFICATION:` comment naming its section here.

List them with `tg cypher "MATCH (s:Simplification)-[:deviates_from]->(c) RETURN s.title, c.title"`; the `impact::` lines are for readers (tg reads typed properties from frontmatter only).

## Interpretations in universe zero

`Entails` quantifies over interpretations whose carrier lives in `Type`, not over every universe.

Soundness is unaffected, since a statement over all interpretations in `Type` is still proved for each. A future completeness proof must build its countermodels in `Type`, which the canonical small model does.

- source:: RDF 1.1 Semantics §5
- impact:: soundness-neutral
- deviates_from:: [[constraints#Simple interpretations]]

## Three recognized datatypes with abstract values

The base relations recognize exactly `{xsd:string, rdf:langString, rdf:dirLangString}`, with abstract value fields; the `Over` relations add five XSD datatypes, and every other datatype stays unrecognized.

`DInterp` keeps `strVal`, `langVal` and `dirLangVal` as fields, not an XSD implementation, and `SimpleEntails` to `RDFSEntails` stay over D₀. Since [[changes#add-d-entailment]], `XsdInterp ds` and `DEntailsOver`, `RDFEntailsOver`, `RDFSEntailsOver ds` recognize any subset `ds` of `xsd:string`, `xsd:integer`, `xsd:decimal`, `xsd:boolean` and `xsd:dateTime` with the values of `LeanRDF.Xsd` ([[decisions#Recognized datatypes as a parameter of a separate interpretation]]). Still unrecognized, and interpreted only through `IL`: `rdf:JSON`, `xsd:double`, `xsd:float`, the derived integer types (`xsd:int`, `xsd:long`, …) and the other XSD types ([[decisions#rdf:JSON stays unrecognized]], [[decisions#Values only for the five recognized IRIs]]); the RDF 1.2 tests that need `rdf:JSON` stay in the expected-not-run list. Because the base values are fields, every embedding of them is allowed, a larger class than the spec's, which only strengthens soundness. "I(aaa) is the datatype identified by aaa" (§7.1) is not expressed. The value spaces of `rdf:langString` and `rdf:dirLangString` are the tuples with lowercased tags, the only reading under which §8 and §9 agree.

The one D-clash over the base datatypes, an `xsd:string` literal outside the lexical space, is the clash rule `dClashString` since [[changes#add-inconsistency-certificates]]. Since [[changes#tighten-lexical-checks]], `DInterp` defines `strVal` exactly on that lexical space, so the RDFS clash theorem needs no extra assumption ([[decisions#Ill-typed strings in every D-interpretation]]).

No rule, checker or countermodel uses the `Over` relations yet: to every rule and to the base relations, `"01"^^xsd:integer` and `"1"^^xsd:integer` are still different terms, until `add-datatype-rules`. The decision procedure's fragment condition D8 (the classes of the three datatypes hold only their literals) keeps the canonical countermodel within the base value spaces ([[simplifications#Entailment decided only on a fragment]]).

- source:: RDF 1.2 Semantics §7 and §8
- impact:: scope
- deviates_from:: [[constraints#RDF 1.2 RDF interpretations]]
- explained_by:: [[decisions#Recognized datatypes as a parameter of a separate interpretation]]
- explained_by:: [[decisions#rdf:JSON stays unrecognized]]

## Lexical checks only at the syntax boundary

IRIs and language tags are checked by the parsers and canonical serializers only, so a term built in Lean code may hold an IRI that RFC 3987 rejects or a tag that is not well-formed by BCP 47.

The `IRI` type and the `Literal.lang` and `Literal.dirLang` constructors store unchecked strings.

The IRI recognizer `Rfc3987.check` is tested on the examples of RFC 3986 and RFC 3987 and on the W3C syntax suites, not proven against the grammar. The tag decider is proven (`Bcp47.isWellFormed_iff`). BCP 47 validity, meaning the subtag registry and duplicate variants or singletons, is not checked, as RDF 1.2 asks for well-formedness only. Soundness is unaffected: an IRI or a tag only names a term.

- source:: RDF 1.2 Concepts §3.2, §3.4; RFC 3987 §2.2; BCP 47 §2.1
- impact:: scope
- deviates_from:: [[constraints#IRIs are RFC 3987 IRIs]]
- deviates_from:: [[constraints#Directional language-tagged strings]]
- explained_by:: [[decisions#Lexical checks at the syntax boundary]]
- introduced_by:: [[changes#tighten-lexical-checks]]
## Container axioms only for occurring rdf:_n

The closure adds the axiomatic triples for `rdf:_n` only for `rdf:_n` IRIs that occur as a predicate in the input graph (rules `rdfs-axiom-cmp-*`, guard `containerMembership`).

The semantics keeps the infinite `∀ n` conditions; only the derivation side is finite, which loses completeness and not soundness. IRIs `rdf:_n` occurring only as subject or object get no axioms. The decision procedure's fragment condition D5 excludes such inputs ([[simplifications#Entailment decided only on a fragment]]).

- source:: RDF 1.1 Semantics §8 and §9 (axiomatic triples)
- impact:: incompleteness
- deviates_from:: [[constraints#RDF interpretations recognize two datatypes]]

## A subset of the OWL 2 RDF-Based conditions

`OWLConds` transcribes only the conditions the included rules need, and for some "iff" conditions only rule-shaped consequences of their reverse direction.

Omitted are the conditions on vocabulary no included rule or clash rule uses (lists, unions, keys, datatypes, and every cardinality other than zero and one) and, for `rdfs:domain`, `rdfs:range`, `rdfs:subPropertyOf` and `owl:equivalentProperty`, the extensional reverse directions. Every field is a consequence of the full semantics, so more interpretations qualify and every soundness theorem holds for full OWL 2 RDF-Based entailment.

- source:: OWL 2 RDF-Based Semantics §5
- impact:: soundness-neutral
- deviates_from:: [[constraints#OWL 2 RDF-Based Semantics]]

## OWL 2 RL without list rules

`owlRLRules` and `owlClashRules` leave out the OWL 2 RL rules whose premises run over an `rdf:List`, except `prp-spo2` for chains of two and three properties, and the datatype rules.

The omitted list rules are `prp-key`, `prp-spo2` for chains longer than three, `cls-int1`, `cls-int2`, `cls-uni`, `cls-oo`, `scm-int`, `scm-uni`, `prp-adp`, `cax-adc`, `eq-diff2` and `eq-diff3`.

A rule with a list premise has no fixed number of body patterns, which `Rule` and `ClashRule` need; `prp-spo2` is written once per chain length, for two and for three properties. The datatype rules (`dt-*`, `dt-not-type` among them) depend on value spaces the semantics does not interpret. The twelve fixed-arity rules that conclude `false` are clash rules since [[changes#add-inconsistency-certificates]]. Fewer rules lose completeness, and fewer clash rules lose inconsistencies, never soundness.

- source:: OWL 2 Profiles §4.3
- impact:: incompleteness
- deviates_from:: [[constraints#OWL 2 RL rules]]
- explained_by:: [[decisions#Property chains as one rule per length]] {note: "prp-spo2 for chains of two and three properties is included"}

## Recursive shapes are rejected

A shapes graph in which a shape refers to itself, directly or through other shapes, is a read error instead of being validated.

SHACL §3.4 leaves validation with recursive shapes to implementations, so rejecting them is allowed; it means some shapes graphs that other validators accept get no report. Term checks compare values only for the XSD datatypes of `LeanRDF.Xsd`, and `sh:pattern` uses LeanRDF's regex engine.

- source:: SHACL §3.4
- impact:: scope
- deviates_from:: [[constraints#SHACL Core]]

## EL rules for intersections of two or three classes

The EL rules decompose and build intersections whose `rdf:first`/`rdf:rest` list has two or three members; longer intersections, role chains, nominals and datatypes are not reasoned about.

Subsumptions that need them are missed, never wrong. The semantic condition itself holds for sequences of every length.

- source:: OWL 2 Profiles §2
- impact:: incompleteness
- deviates_from:: [[constraints#OWL 2 EL profile]]

## Datatype rules see asserted positions only

In the default `rdf` and `rdfs` regimes, the GrdfD1 rules type a literal that is the object of a triple; a literal inside a triple term, or in subject or predicate position, is not typed.

RDF 1.2 Semantics §8.1.1 states rdfD1 for a literal that *appears* in a triple, triple terms included. Soundness is unaffected, since every typing the rules derive is entailed; the rule set is only less complete. The decision procedure's fragment conditions D2 (no triple terms) and D6 (literals asserted as objects) exclude the inputs where this matters ([[simplifications#Entailment decided only on a fragment]]).

Since `add-datatype-rules`, the `Over` rule lists narrow it: `rdfsRulesOver ds`, for every `ds` including `[]`, types literals in subject position and at any depth inside propositions, and `rdfRulesOver ds` types literals of `ds` in subject and object position. `rdfsRules` and `rdfRules` keep it, so their digests do not change; a literal in predicate position, and under RDF a literal inside a triple term, is still not typed.

- source:: RDF 1.2 Semantics §8.1.1
- impact:: incompleteness
- deviates_from:: [[constraints#RDF 1.2 entailment patterns]]
- explained_by:: [[decisions#rdfsRules stays frozen]]

## Proposition rules are not exported to Datalog

The CertifyingDatalog export writes ground triple-term patterns as constants and leaves out rules whose triple-term patterns have variables, since Datalog has no function terms.

The six Grdfs14 rules are such rules, so a certificate that uses them does not re-check in CertifyingDatalog. The export is a cross-check, not part of LeanRDF's trusted base; LeanRDF's own checker accepts these certificates.

- source:: CertifyingDatalog `GraphProblemInput` format; RDF 1.2 Semantics §9.2.1
- impact:: scope
- deviates_from:: [[constraints#RDF 1.2 entailment patterns]]

## Canonical labels for blank nodes in triple terms

RDFC-1.0 predates RDF 1.2 triple terms, so LeanRDF extends it to blank nodes at any depth inside triple terms.

The extension has three parts. A blank node is mentioned by every quad it occurs in at any depth. The serialization for hashing writes `_:a` and `_:z` at every depth. A blank node nested in a triple term is related through the position of the top-level term that contains it.

On datasets without triple terms this is RDFC-1.0 unchanged, and the W3C suite passes. A future W3C canonicalization for RDF 1.2 may differ, and would then get its own digest prefix.

- source:: RDFC-1.0 §4.6–§4.8; RDF 1.2 Concepts §3.6
- impact:: interoperability
- deviates_from:: [[constraints#RDFC-1.0]]

## Canonicity is tested, not proven

That isomorphic datasets get the same canonical N-Quads depends on the hash ordering of RDFC-1.0. It is tested on the W3C rdf-canon suite and on relabeled and reordered copies, not proven. SHA-256 is likewise tested on the NIST vectors, not proven.

What is proven is that canonicalization never merges or invents blank nodes (`canonical_iso`). A canonicity bug would make two copies of the same data get different digests, so a good certificate would be rejected. It could not make a wrong certificate pass.

- source:: RDFC-1.0 §4.4
- impact:: assurance
- deviates_from:: [[constraints#RDFC-1.0]]
- deviates_from:: [[constraints#SHA-256 (FIPS 180-4)]]

## Entailment decided only on a fragment

`decideEntailment` is complete only on the fragment D1 to D11; outside it, a simple, RDF or RDFS entailment question may get UNKNOWN.

The fragment excludes inputs whose entailments have no witness in the closure (unanchored query blank nodes, D9) or whose canonical countermodel would not be a model (triple terms, D2; container IRIs not used as predicates, D5; literals not asserted as objects, D6; ill-typed strings under simple entailment, D10). D11, conservative seeds, is checked rather than proven from the others. Every verdict the procedure gives, inside or outside the fragment, is checked, so the departure is one of completeness only.

- source:: RDF 1.2 Semantics §5, §8, §9
- impact:: incompleteness
- deviates_from:: [[constraints#RDFS interpretation conditions]]
- explained_by:: [[decisions#Completeness relative to a decidable fragment]]

## Policy constraints limited to purpose classes and value classes

The policy vocabulary covers permissions and prohibitions over classes, a purpose class, and value classes comparing an asserted value with a constant; it has no duties, refinements, logical constraints or conflict strategies.

ODRL 2.2 constraints compare any left operand with any right operand and combine them with `odrl:and`, `odrl:or` and `odrl:xone`; rules can carry duties. LeanRDF keeps one pattern per rule kind so that a decision needs one certificate and one countermodel. Value classes read asserted triples only, not derived values or literals inside triple terms. Soundness is unaffected: a policy outside the subset cannot be written, so nothing is decided about it.

- source:: ODRL 2.2 Information Model §2.5
- impact:: scope
- deviates_from:: [[constraints#ODRL 2.2 policies]]
- explained_by:: [[decisions#Classes, not individuals, in rules]]
- explained_by:: [[decisions#Value classes as computed facts]]
