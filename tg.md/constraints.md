---
type: Constraint
source: "per section: see each constraint's source:: line"
openspec: [xsd-values]
---
# Constraints

Rules nobody on this project chose: the W3C texts LeanRDF formalizes, facts about lean-elpi and CertifyingDatalog, and limits of Lean and Lake. Each one constrains decisions.

Definitions derived from a W3C text cite its section in a doc comment. Toolchain facts were read on 2026-10-29; the full integration answers are in [[integration-contract]].

## Simple interpretations

A simple interpretation has a non-empty set IR, a set IP that may overlap IR, IEXT from IP to subsets of IR × IR, IS from IRIs into IR ∪ IP and a partial IL from literals into IR.

- source:: RDF 1.1 Semantics §5 (Simple Interpretations)
- constrains:: [[decisions#Single-carrier interpretations]] {strength: must}
- constrains:: [[decisions#Completeness relative to a decidable fragment]] {strength: must}
- constrains:: [[decisions#Memory checks run on the export]] {strength: must, note: "binds openspec:certified-memory#Memory soundness; the requirement resolves once add-proof-carrying-memory is archived"}

## Entailed blank nodes are existential

Blank nodes of an entailed graph are existentially quantified, and a graph entails every instance of a subgraph of itself (the interpolation lemma).

- source:: RDF 1.1 Semantics §5.2 (Blank nodes) and §6 (Simple entailment properties)
- constrains:: [[decisions#Graph queries with instance mappings]] {strength: must}
- constrains:: [[decisions#Completeness relative to a decidable fragment]] {strength: must}

## RDF interpretations recognize two datatypes

An RDF interpretation recognizes at least `rdf:langString` and `xsd:string`, satisfies the RDF semantic conditions and makes the RDF axiomatic triples true, including one for every `rdf:_n`.


RDF 1.1 history since add-rdf12-semantics: [[constraints#RDF 1.2 RDF interpretations]] replaces it, adding `rdf:dirLangString` and `rdf:reifies`.
- source:: RDF 1.1 Semantics §7 (Literals and datatypes) and §8 (RDF Interpretations)
- constrains:: [[decisions#Layered interpretations with a core]] {strength: must}

## RDFS interpretation conditions

An RDFS interpretation adds ICEXT and IC and the conditions on `rdfs:domain`, `rdfs:range`, `rdfs:subClassOf`, `rdfs:subPropertyOf`, the RDFS classes and the RDFS axiomatic triples.

- source:: RDF 1.2 Semantics §9 (RDFS Interpretations); RDF 1.1 Semantics §9 before add-rdf12-semantics
- constrains:: [[decisions#Layered interpretations with a core]] {strength: must}
- constrains:: [[decisions#Completeness relative to a decidable fragment]] {strength: must}
- constrains:: [[decisions#Applicability is entailment of a match pattern]] {strength: must, note: "decision soundness of openspec:policy-decisions; tg check does not resolve unarchived requirements"}
- constrains:: [[decisions#Absence by countermodel, not by query]] {strength: must, note: "decision soundness of openspec:policy-decisions"}

## Entailment rules use generalized RDF

The RDFS entailment patterns are sound over generalized RDF, where any term may appear in any position; rdfs3 can derive a triple with a literal subject.

- source:: RDF 1.1 Semantics §9.2.1 (Patterns of RDFS entailment); RDF 1.1 Concepts §7 (Generalized RDF)
- constrains:: [[decisions#Generalized triples inside]] {strength: must}
- constrains:: [[decisions#Horn rules matched by the checker]] {strength: must}

## Language tag iff langString

A literal has a language tag if and only if its datatype IRI is `rdf:langString`; tags may be lowercased, and term equality compares them character by character.


RDF 1.1 history since add-rdf12-core: [[constraints#Directional language-tagged strings]] replaces it, adding `rdf:dirLangString`.
- source:: RDF 1.1 Concepts §3.3 (Literals)
- constrains:: [[decisions#Literals are typed or language-tagged]] {strength: must}

## IRIs are RFC 3987 IRIs

An IRI in an RDF graph is a Unicode string conforming to RFC 3987, compared character by character without normalization.

- source:: RDF 1.1 Concepts §3.2 (IRIs)
- constrains:: [[decisions#Literals are typed or language-tagged]] {strength: should}
- constrains:: [[decisions#Lexical checks at the syntax boundary]] {strength: should}
- constrains:: [[decisions#BCP 47 proven, RFC 3987 tested]] {strength: must}

## N-Triples grammar

N-Triples documents follow the `ntriplesDoc` grammar of RDF 1.1 N-Triples §7: absolute IRIs only, no prefixes or abbreviations; canonical output (§4) uses no UCHAR and ECHAR only for `"`, `\`, LF and CR.


RDF 1.1 history since add-rdf12-core: [[constraints#RDF 1.2 N-Triples grammar]] replaces it; RDF 1.1 documents remain valid RDF 1.2 N-Triples.
- source:: RDF 1.1 N-Triples (W3C Recommendation, 25 February 2014) §2, §4, §7
- constrains:: [[decisions#N-Triples first, native Turtle later]] {strength: must}
- constrains:: [[decisions#Canonical N-Triples output]] {strength: must}

## Turtle grammar

Turtle documents follow the `turtleDoc` grammar of RDF 1.1 Turtle §6.5 and the parsing rules of §7: prefixes, base, abbreviated lists, `a`, property lists, collections, long strings and numeric shorthands.

- source:: RDF 1.1 Turtle (W3C Recommendation, 25 February 2014) §6.5, §7
- constrains:: [[decisions#N-Triples first, native Turtle later]] {strength: must}

## N-Quads grammar

N-Quads documents follow the `nquadsDoc` grammar of RDF 1.1 N-Quads §5: N-Triples statements with an optional graph label, an IRI or a blank node, before the final dot.


RDF 1.1 history since add-rdf12-core: [[constraints#RDF 1.2 N-Quads grammar]] replaces it.
- source:: RDF 1.1 N-Quads (W3C Recommendation, 25 February 2014) §2, §5
- constrains:: [[decisions#Datasets as sets of quads]] {strength: must}

## TriG grammar

TriG documents follow the `trigDoc` grammar of RDF 1.1 TriG §5 and the parsing rules of §6: Turtle statements in the default graph or in graph blocks.

A block may be preceded by `GRAPH` and a label; directives appear only outside blocks, and the last `.` in a block is optional.

- source:: RDF 1.1 TriG (W3C Recommendation, 25 February 2014) §5, §6
- constrains:: [[decisions#TriG on the Turtle statement parser]] {strength: must}

## XSD datatypes

The lexical spaces, lexical-to-value mappings and canonical mappings of the XSD datatypes follow XML Schema 1.1 Part 2: integers and their derived types with ranges, decimals, booleans, floats, doubles and `dateTime`.

- source:: W3C XML Schema Definition Language (XSD) 1.1 Part 2: Datatypes (5 April 2012) §3.3, §3.4, §E.3
- constrains:: [[decisions#Exact XSD values with proven canonical forms]] {strength: must, note: "lexical mappings, canonical forms, dateTime order"}
- constrains:: [[decisions#Values only for the five recognized IRIs]] {strength: must}
- constrains:: [[decisions#Value equality as a relation on literals]] {strength: must}
- constrains:: [[decisions#The dateTime canonical form keeps the timezone]] {strength: must, note: "dateTimeCanonicalMap, §3.3.7.2"}
- constrains:: [[decisions#Comparison guards over exact values]] {strength: must, note: "binds xsd-values#Semantic value order (§3.3.3, §3.3.7)"}

Since `add-d-entailment`, §3.3.1, §3.3.2, §3.3.3, §3.3.7 and §3.4.13 also bind the requirements `xsd-values#Recognized datatypes and their values` and `#Canonical literals of values` (must); they become typed edges when the change is archived and the requirements reach `openspec/specs/`.

## SPARQL operator mapping

SPARQL compares numbers after promotion along integer, decimal, float and double, strings by code point, and booleans with false before true.

- source:: SPARQL 1.1 Query Language (W3C Recommendation, 21 March 2013) §17.3; XPath and XQuery Functions and Operators §4.2, §7, §9
- constrains:: [[decisions#Exact XSD values with proven canonical forms]] {strength: must, note: "numeric promotion"}

## oxilite why trees

oxilite's `why` tool returns JSON trees: a `triple` of RDF/JS terms, a `status` (`asserted`, `inferred`, `absent`), and for inferred nodes a template `rule` and `premises`, or a `note`; the depth is capped at 8.

- source:: oxilite 0.9.1, `crates/oxilite-cli/src/studio/why.rs` and `mcp.rs` (github.com/Volland/oxilite)
- constrains:: [[decisions#Two ways to certify oxilite's answers]] {strength: must}

## oxilite explanations can be circular

oxilite 0.9.1 can explain an inference by a cycle, so a `why` tree is not a proof even when the answer is right.

In `examples/owl-rl-family/`, `:compilers :partOf :acme` (by transitivity) is explained by `prp-inv` from its own inverse, whose explanation points back to it ("explained above") and uses a premise marked `absent`.

- source:: oxilite 0.9.1, `why` output recorded in `examples/owl-rl-family/recorded/why-1.json`
- constrains:: [[decisions#Two ways to certify oxilite's answers]] {strength: must, note: "an explanation is never trusted; the Elpi route certifies the answer"}

## SPARQL results JSON

Query answers arrive as SPARQL 1.1 Query Results JSON: `head.vars` and `results.bindings`, each binding a `uri`, `bnode` or `literal` with `xml:lang` or `datatype`.

- source:: SPARQL 1.1 Query Results JSON Format (W3C Recommendation, 21 March 2013) §3
- constrains:: [[decisions#Two ways to certify oxilite's answers]] {strength: must}

## SPARQL algebra

SPARQL graph patterns denote multisets of solution mappings by the algebra of SPARQL 1.1 §18: BGPs with blank nodes as hidden variables, Join, LeftJoin, Filter, Union, Graph, Extend, Minus, VALUES, and the modifiers.

- source:: SPARQL 1.1 Query Language (W3C Recommendation, 21 March 2013) §18.2, §18.3, §18.5, §18.6
- constrains:: [[decisions#A proven reference evaluator for SPARQL]] {strength: must}

## SPARQL datasets

A query's `FROM` and `FROM NAMED` clauses replace the service's dataset: the default graph is the RDF merge of the `FROM` graphs, empty with `FROM NAMED` only, and each `FROM NAMED` IRI names one graph.

- source:: SPARQL 1.1 Query Language (W3C Recommendation, 21 March 2013) §13, §13.2
- constrains:: [[decisions#The dataset of a query is a pure function]] {strength: must, note: "requirement sparql-algebra › Query datasets"}
- constrains:: [[decisions#FROM resolves in the store first, then in files]] {strength: must, note: "requirement sparql-syntax › SPARQL command line"}

## SPARQL expressions

Expressions evaluate to RDF terms or errors: `&&` and `||` by the §17.2 truth tables, comparisons by RDF term equality and the operator mapping, and the functions of §17.4.

- source:: SPARQL 1.1 Query Language §17; XPath and XQuery Functions and Operators 3.1 §5.6 (regular expressions)
- constrains:: [[decisions#A proven reference evaluator for SPARQL]] {strength: must}

## SPARQL grammar

SPARQL queries follow the `QueryUnit` grammar of SPARQL 1.1 §19, with codepoint escapes replaced before parsing (§19.2) and the restrictions of §19.8 checked after it.

- source:: SPARQL 1.1 Query Language (W3C Recommendation, 21 March 2013) §19
- constrains:: [[decisions#SPARQL syntax, extensions and the W3C suite]] {strength: must}

## SPARQL results formats

Answers are written as SPARQL 1.1 Query Results JSON, XML, CSV and TSV, and graph answers as N-Triples.

- source:: SPARQL 1.1 Query Results JSON Format; SPARQL Query Results XML Format (Second Edition); SPARQL 1.1 Query Results CSV and TSV Formats (W3C Recommendations, 21 March 2013)
- constrains:: [[decisions#SPARQL syntax, extensions and the W3C suite]] {strength: must}

## RFC 3986 reference resolution

Relative IRI references in Turtle resolve against the base by RFC 3986 §5.2, including dot-segment removal.

- source:: RFC 3986 §5.2–§5.4; RDF 1.1 Turtle §6.3
- constrains:: [[decisions#N-Triples first, native Turtle later]] {strength: must}
- constrains:: [[decisions#RDF/XML in the core package on its own XML reader]] {strength: must, note: "xml:base, rdf:about, rdf:resource"}
- constrains:: [[decisions#FROM resolves in the store first, then in files]] {strength: must, note: "relative FROM IRIs against the query base"}

## W3C tests reject colons in blank-node labels

The W3C N-Triples suite marks `_::a` and `_:abc:def` as negative syntax tests, although production [158s] of the 2014 grammar lets `PN_CHARS_U` contain `:`. LeanRDF follows the tests.

- source:: w3c/rdf-tests `rdf/rdf11/rdf-n-triples`, `nt-syntax-bad-bnode-01` and `-02`, commit `d01b141` (2026-10-28)
- constrains:: [[decisions#Recursive-descent N-Triples parser]] {strength: must}

## Lean toolchain 4.35

lean-elpi v0.3.3 and CertifyingDatalog both pin `leanprover/lean4:v4.35.0`, and LeanRDF pinned the same toolchain up to release 0.5.0. Replaced by [[constraints#Lean toolchain 4.37]]; kept because the archived changes cite it.

- source:: `lean-toolchain` of lean-elpi v0.3.3 and of knowsys/CertifyingDatalog (main, 2026-10-29)

## Lean toolchain 4.37

Every LeanRDF package pins `leanprover/lean4:v4.37.0-rc1`. lean-elpi v0.3.3 pins v4.35.0 and builds unchanged on it, so the packages share one toolchain.

In 4.37 a `match` with a wildcard adds `Classical.choice` to a declaration's axioms, so the core sets `backward.match.sparseCases := false` to keep the pinned axioms. A 4.36.0 port (PR #2) was folded into this one.

Lean 4.36.0 is also supported: no source file depends on 4.37, and CI builds and tests every package on 4.36.0 with `scripts/toolchain.sh`. Two differences are known: 4.36 has no JSON nesting limit, so deeply nested input is rejected at its end and not at level 10,000, and one `simp only []` in `sparql/` is a no-op there. The check tests expect the message of the Lean they are built with, so a lost nesting limit on 4.37 fails them.

`scripts/toolchain.sh` saves each `lean-toolchain` as `lean-toolchain.pinned`, writes the other version, and moves the saved files back on exit, also after an interrupt or a kill signal. A saved file left by a run that could not restore is kept by the next run and not overwritten, so the pinned version is never lost.

- source:: `lean-toolchain` of each LeanRDF package; `lean-toolchain` of lean-elpi v0.3.3
- constrains:: [[scripts/check_release.py#check_toolchain_job]] {strength: must, note: "requires the CI job that runs scripts/toolchain.sh v4.36.0 on every package"}
- constrains:: [[decisions#Dependency-free core package]] {strength: must}

## lean-elpi has no dependencies

lean-elpi's manifest lists no packages: no Mathlib and no Batteries. Lean core `Std` already provides `HashSet`, `ExtHashSet` and `TreeSet` with their lemma files.

- source:: `lake-manifest.json` of lean-elpi v0.3.3; `src/lean/Std/Data/` of Lean 4.35.0
- constrains:: [[decisions#Dependency-free core package]] {strength: should}

## lean-elpi has no tabling

Plain lean-elpi programs run in a fixed depth-first order with a fuel budget; only LF goals get bounded or iterative-deepening strategies. Transitive rules loop under backward chaining.

- source:: `Elpi/LF/Strategy.lean` and `defaultFuel` in `Elpi/Runtime/Api.lean`, lean-elpi v0.3.3
- constrains:: [[decisions#Forward-chaining saturation in Elpi]] {strength: must}
- constrains:: [[decisions#Comparison facts precomputed outside Elpi]] {strength: must}

## cmp_term orders only numbers and strings

lean-elpi's `cmp_term` compares with `<`, which accepts numbers and strings only; on compound terms it fails with "Wrong arguments to <", so `std.set` and `std.map` need string or number keys.

- source:: `lib/elpi/std.elpi` of lean-elpi v0.3.3; observed with a prototype on 2026-10-29
- constrains:: [[decisions#Forward-chaining saturation in Elpi]] {strength: must}

## Derived Elpi names follow the Lean names

`deriving Elpi` names a kind after the lowercased type name and an inductive's constructors by their bare names, so `LeanRDF.Term` would become the kind `term`, which lean-elpi already uses for Lean expressions.

- source:: `tests/Interop/Params.lean` and `openspec/specs/lean-interop/spec.md` of lean-elpi v0.3.3
- constrains:: [[decisions#Hand-written Elpi term encoding]] {strength: must}

## LF proof terms are trees

lean-elpi's LF layer records proof terms and exports them as fully explicit constructor applications for the kernel, with no sharing between equal subderivations.

- source:: `Elpi/LF/ProofTerm.lean`, `Elpi/LF/Export.lean`, `tg.md/papers/certified-lf.md` of lean-elpi v0.3.3
- constrains:: [[decisions#Own checker first, LF backend later]] {strength: should}

## CertifyingDatalog needs Mathlib

CertifyingDatalog requires mathlib4. Its DAG input is a list of atom-keyed vertices with premise atoms, without rule names, over constant-only terms, checked against Datalog least-model semantics.

- source:: `lakefile.lean` and `CertifyingDatalog/Parsing.lean` (`GraphProblemInput`) of knowsys/CertifyingDatalog, main, 2026-10-29
- constrains:: [[decisions#Own certificate format with a Datalog export]] {strength: must}

## String hash is opaque to the kernel

`String.hash` is an `@[extern]` opaque function, so the kernel cannot reduce `Std.HashSet String`-keyed membership and `decide` cannot run the checker on real graphs.

- source:: Lean 4.35.0 core, `String.hash`
- constrains:: [[decisions#Axiom-clean library]] {strength: must}
- constrains:: [[decisions#A list checker for the kernel beside the hash-set checker]] {strength: must}

## String slicing is opaque to the kernel

`String.drop`, `String.toNat?` and `Xsd.isStringLexical` do not reduce under `decide` or `decide +kernel`, so container-membership and ill-typed-string guards cannot be evaluated in the kernel.

Observed on Lean 4.37.0-rc1: `decide +kernel` gets stuck on `containerIndex? (rdf.member 3)` (at the `match` on `(i.val.drop 44).toString.toNat?`) and on `Xsd.isStringLexical "abc"` (at `String.Slice` position arithmetic), as on `hash "a"`. It does evaluate `String` equality, `List.lookup` over string keys and the kernel checker on `rdfs11` chains, depending only on `propext`, `Classical.choice` and `Quot.sound`.

- source:: Lean 4.37.0-rc1 core, `String.drop` and `String.toNat?`
- constrains:: [[decisions#Small certificates by fixed bounds]] {strength: must}
- constrains:: [[decisions#Kernel-safe guards only]] {strength: must}

## native_decide adds an axiom per use

Each `native_decide` adds an auxiliary axiom named after its declaration, `<decl>._native.native_decide.ax_<i>_<j>`, so a declaration depends on `native_decide` exactly when its axioms include one.

Observed with `#print axioms` on Lean 4.37.0-rc1 and 4.36.0: `theorem t : 2 + 2 = 4 := by native_decide` depends on `t._native.native_decide.ax_1_1`, and `pets_not_tom_dog` on `LeanRDF.Tests.Countermodels.pets_not_tom_dog._native.native_decide.ax_1_1`. Elaborated through `Lean.Elab.process`, the name is `….ax_1`. Older toolchains used `Lean.ofReduceBool`. `TrustTests/Axioms.lean` pins one such theorem.

- source:: Lean 4.37.0-rc1, observed with `#print axioms`
- constrains:: [[decisions#native_decide found by its axioms]] {strength: must, note: "realizes openspec:trust-manifest#native_decide dependencies"}
- constrains:: [[decisions#The manifest is generated from the environment]] {strength: should}

## String toLower is opaque to decide

`String.toLower` is defined by well-founded recursion, so kernel `decide` cannot evaluate it; facts about lowercased tags are checked with `#guard` or proved symbolically.

- source:: Lean 4.35.0 core, `String.map` and `String.mapAux`; observed in `Tests/Core/Literal.lean`
- constrains:: [[decisions#Literals are typed or language-tagged]] {strength: should}

## Lake requires per package

A Lake `require` applies to a whole package, so every library of a package makes its downstream users fetch and build all of the package's dependencies.

- source:: Lake DSL, Lean 4.35.0
- constrains:: [[decisions#Dependency-free core package]] {strength: must}

## OWL 2 RDF-Based Semantics

OWL 2 interpretations extend RDFS interpretations with conditions on the OWL vocabulary: `owl:sameAs` is identity, equivalent classes and properties share extensions, characteristics and restrictions constrain property extensions.

- source:: OWL 2 Web Ontology Language RDF-Based Semantics (W3C Recommendation, 11 December 2012) Definitions 4.1 and 4.2 and §5.1–§5.15, with §5.4, §5.6, §5.9, §5.13 and §5.15 for the clash rules
- constrains:: [[decisions#OWL 2 RL as sound rules over a subset of the RDF-Based conditions]] {strength: must}
- constrains:: [[decisions#The OWL conditions for clash rules]] {strength: must}
- constrains:: [[decisions#Full conditions as a separate structure]] {strength: must, note: "openspec:owl-rl#Full OWL conditions, typed edge once archived"}
- constrains:: [[decisions#The full conditions imply the rule conditions]] {strength: must, note: "openspec:owl-rl#Full conditions imply the rule conditions, typed edge once archived"}
- constrains:: [[decisions#Instances are sound for every length]] {strength: must, note: "stands for openspec:owl-rl#List rule soundness, which tg check cannot resolve before add-list-rule-expansion is archived"}

## OWL 2 RL rules

OWL 2 RL/RDF is a set of first-order implications over triples, in tables for equality, properties, classes, class axioms, datatypes and the schema vocabulary; some have list premises or conclude `false`.

- source:: OWL 2 Web Ontology Language Profiles (W3C Recommendation, 11 December 2012) §4.3, Tables 4 to 9
- constrains:: [[decisions#OWL 2 RL as sound rules over a subset of the RDF-Based conditions]] {strength: must}
- constrains:: [[decisions#Clash rules are a separate rule kind]] {strength: must}
- constrains:: [[decisions#List rules as templates expanded per occurring length]] {strength: must, note: "stands for openspec:owl-rl#List rule templates, which tg check cannot resolve before add-list-rule-expansion is archived"}

## SHACL Core

A data graph conforms to a shapes graph when every focus node of every shape conforms; SHACL Core defines targets, property paths, value nodes and the Core constraint components, and leaves validation with recursive shapes undefined.

- source:: Shapes Constraint Language (SHACL) (W3C Recommendation, 20 July 2017) §2 to §4
- constrains:: [[decisions#SHACL Core with a validator proven against its semantics]] {strength: must}
- constrains:: [[decisions#Admission is a pure function with theorems]] {strength: must}

## Approximation fixpoint theory for recursive SHACL

For recursive SHACL with negation, the well-founded semantics is the well-founded fixpoint of the approximator of the violation operator: monotone in positive and antitone in negative references, with stable fixpoints alternating to it.

The semantics is three-valued, two-valued on stratified schemas, and its total typings are supported models in the sense of Corman, Reutter and Savković. It binds the `shacl-core` requirements *Recursive shape semantics* and, with [[constraints#SHACL Core]], *Agreement with the tree semantics*, added by [[changes#add-shacl-recursion]]; their typed edges are written when the change is archived and the requirements reach `openspec/specs/`.

- source:: Bogaerts and Jakubowski, "Fixpoint semantics for recursive SHACL", ICLP 2021; Corman, Reutter and Savković, "Semantics and validation of recursive SHACL", ISWC 2018
- constrains:: [[decisions#Recursive shapes by the well-founded violation fixpoint]] {strength: must}

## OWL 2 EL profile

OWL 2 EL allows intersections, existential restrictions, `owl:Thing`, `owl:Nothing` and class and property hierarchies, among other constructs; in RDF an intersection is a node with `owl:intersectionOf` and an `rdf:first`/`rdf:rest` list.

- source:: OWL 2 Web Ontology Language Profiles (W3C Recommendation, 11 December 2012) §2; OWL 2 Mapping to RDF Graphs §3
- constrains:: [[decisions#EL classification by fixed-length lists and certified subsumptions]] {strength: must}
- constrains:: [[decisions#List rules as templates expanded per occurring length]] {strength: must, note: "stands for openspec:owl-el#Intersections of any length, which tg check cannot resolve before add-list-rule-expansion is archived"}

## RDF 1.2 triples and triple terms

A triple's subject is an IRI or blank node, its predicate an IRI, and its object an IRI, blank node, literal or triple; a triple used as an object is a triple term. Isomorphism maps blank nodes inside triple terms.

Triple terms are equal when their triples are equal. A triple appears in a graph if it is asserted or occurs as a triple term, and a triple term is not asserted by occurring. Symmetric and generalized RDF (§7) relax the positions non-normatively.

- source:: RDF 1.2 Concepts §3.1 (Triples), §3.6 (Triple Terms), §3.7 (Graph Comparison), §7.2 (Generalized RDF); Candidate Recommendation, 7 April 2026
- constrains:: [[decisions#Triple terms are a recursive Term constructor]] {strength: must}
- constrains:: [[decisions#Reifier export is primary]] {strength: must}

## Directional language-tagged strings

A literal with datatype `rdf:dirLangString` has a language tag and a base direction, `ltr` or `rtl`. Tags compare case-insensitively, and a tag is present exactly for `rdf:langString` and `rdf:dirLangString`.

- source:: RDF 1.2 Concepts §3.4 (Literals) and §5 (Datatypes)
- constrains:: [[decisions#Directional literals are a third Literal constructor]] {strength: must}
- constrains:: [[decisions#Lexical checks at the syntax boundary]] {strength: should}
- constrains:: [[decisions#BCP 47 proven, RFC 3987 tested]] {strength: must}

## RDF 1.2 conformance levels

Full conformance supports triple terms. Basic conformance supports only graphs and datasets without them. The version labels are `1.2`, `1.2-basic` and `1.1`, and each level's data is valid at the next.

- source:: RDF 1.2 Concepts §2 (Conformance) and §2.1 (Version Labels)
- constrains:: [[decisions#Strict well-formedness is recursive; Triple stays generalized]] {strength: must}
- constrains:: [[decisions#Opaque pass-through downstream]] {strength: should}
- constrains:: [[decisions#Version announcements are hints]] {strength: should}

## Triple-term denotation

A simple interpretation has an injective `IT` from `IR × IP × IR` into `IR`. A ground triple term denotes `IT(I(s), I(p), I(o))`, and blank nodes inside a triple term are interpreted by the same assignment.

The propositions of an interpretation are the image of `IT`.

- source:: RDF 1.2 Semantics §5 (Simple Interpretations), §5.1 (Blank nodes), §5.3; Candidate Recommendation Draft, 24 September 2026
- constrains:: [[decisions#IT is part of SimpleInterp from the first change]] {strength: must}
- constrains:: [[decisions#Small models become free triple-term extensions]] {strength: must}
- constrains:: [[decisions#Triple-term sorts keyed by component sorts]] {strength: must}
- constrains:: [[decisions#The finder works on normalized graphs]] {strength: must, note: "binds countermodels#Negative entailment conformance"}
- constrains:: [[decisions#Completeness relative to a decidable fragment]] {strength: must, note: "D2"}

## RDF 1.2 N-Triples grammar

N-Triples 1.2 statements are triples or a case-sensitive `VERSION` directive. Objects may be triple terms `<<( s p o )>>`, and literals take `LANG_DIR` with an optional `--` direction.

Canonical N-Triples has no `VERSION`, lowercase `LANG_DIR` and single spaces inside triple terms. The version is a hint.

- source:: RDF 1.2 N-Triples §3 (Canonical), §5.3 (Grammar), §6 (Parsing); Working Draft, 23 October 2026
- constrains:: [[decisions#N-Triples and N-Quads 1.2 move with the core]] {strength: must}
- constrains:: [[decisions#Lexical checks at the syntax boundary]] {strength: must}

## RDF 1.2 N-Quads grammar

N-Quads 1.2 is N-Triples 1.2 statements with an optional graph label, an IRI or a blank node, before the final dot.

- source:: RDF 1.2 N-Quads; Working Draft, 10 October 2026
- constrains:: [[decisions#N-Triples and N-Quads 1.2 move with the core]] {strength: must}

## Turtle 1.2 grammar

Turtle 1.2 adds `@version`/`VERSION`, `LANG_DIR`, triple terms with `ttSubject`/`ttObject`, reified triples `<< s p o ~ r >>`, and annotations `~ r` and `{| … |}` after an object.

The keyword case rules are those of §6.5, and the version announcement is a hint (§2.4).

- source:: RDF 1.2 Turtle §2.4, §2.10, §6.5 productions [3], [6], [9]–[11], [13], [17], [22], [28]–[36], [42]; Working Draft, 23 October 2026
- constrains:: [[decisions#Triple terms parsed by restricted productions]] {strength: must}
- constrains:: [[decisions#Version announcements are hints]] {strength: must}
- constrains:: [[decisions#Lexical checks at the syntax boundary]] {strength: must}

## Turtle 1.2 reification mapping

Each reifier yields one `rdf:reifies` triple, and a missing reifier is a fresh blank node. A reified triple does not assert its triple. An annotation asserts it, and an annotation block without a reifier gets its own fresh one.

- source:: RDF 1.2 Turtle §2.11, §2.11.1, §7.2, §7.3.1–§7.3.4
- constrains:: [[decisions#Reification as sugar in the statement parser]] {strength: must}

## TriG 1.2 grammar

TriG 1.2 is Turtle 1.2 statements in the default graph or in graph blocks, with directives only outside blocks.

- source:: RDF 1.2 TriG §5, §6; Working Draft, 7 October 2026
- constrains:: [[decisions#TriG on the Turtle statement parser]] {strength: must}

## Statement Graph definition

A Statement Graph is a directed acyclic graph of leaves, which hold values, and internal vertices, which hold statement identifiers. Each internal vertex has exactly three edges, labelled subject, predicate and object.

The subject and object may point at another statement; the predicate may not. It is a logical model with no physical layout.

- source:: Gelling, Fletcher and Schmidt, arXiv 2304.13097 and DOI 10.1007/978-981-97-5575-2_27; as restated in Pavlyshyn, *When Is a Temporal Statement Store a Statement Graph?*, rev. 4, Zenodo 10.5281/zenodo.23335652
- constrains:: [[decisions#Vendored abstract proofs, concrete layer on top]] {strength: must}
- constrains:: [[decisions#Executable kernel proven against K]] {strength: must}
- constrains:: [[decisions#Admit tiramemsu's sets]] {strength: should}

## tiramemsu record model

A tiramemsu record is `(eid, s, p, o, tAdd, tRet?, vFrom?, vTo?)`. Its subject or object can be another record's eid. Rows are never deleted, and only self-reference is forbidden, so snapshots may dangle and replays may cycle.

Views combine `now`, `asOf t` or `history` with an optional valid-time point. The namespaces `urn:tiramemsu:sys:` and `urn:tiramemsu:tm:` are reserved, and statements are named `urn:tiramemsu:stmt:N`.

- source:: tiramemsu `lean/Tiramemsu/Store/Types.lean`, `crates/tm-sparql/src/dataset.rs`; tiramemsu.com, *Statement Graphs* and *Statement-store export*
- constrains:: [[decisions#Bitemporal records with eid references]] {strength: must}
- constrains:: [[decisions#Assertion is derived from a view]] {strength: must}
- constrains:: [[decisions#Exact decoder and the reserved names]] {strength: must}
- constrains:: [[decisions#Admit tiramemsu's sets]] {strength: must}
- constrains:: [[decisions#Provenance as statements about statements]] {strength: must}
- constrains:: [[decisions#Removals retract by exact match]] {strength: must}
- constrains:: [[decisions#Citations live beside the certificate]] {strength: must, note: "binds openspec:certified-memory#Citations (eid meaning, liveness, clocks); the requirement resolves once add-proof-carrying-memory is archived"}

## RDF 1.2 RDF interpretations

D-interpretations recognize `rdf:langString`, `rdf:dirLangString` and `xsd:string`. A directional literal denotes `⟨sss, ttt', bbb⟩` with the tag lowercased, and the RDF axioms include `rdf:reifies rdf:type rdf:Property`.

The special datatypes `rdf:langString` and `rdf:dirLangString` have no ill-typed literals.

- source:: RDF 1.2 Semantics §7.1 (D-interpretations) and §8 (RDF Interpretations)
- constrains:: [[decisions#Three recognized datatypes with abstract values]] {strength: must}
- constrains:: [[decisions#Completeness relative to a decidable fragment]] {strength: must}
- constrains:: [[decisions#Recognized datatypes as a parameter of a separate interpretation]] {strength: must}
- constrains:: [[decisions#Countermodels over recognized datatypes]] {strength: must, note: "binds countermodels#Countermodels over recognized datatypes"}

Since `add-d-entailment`, §7.1, §7.2, §8 and §9 also bind the requirements `rdf-semantics#XSD interpretations`, `#XSD semantic conditions` and `#Entailment over recognized datatypes` (must); they become typed edges when the change is archived.

## RDF 1.2 RDFS conditions

RDFS interpretations add `ICEXT(I(rdf:dirLangString))`, put every `IT(x, y, z)` in the class `rdfs:Proposition`, and add three axioms.

The axioms are `rdf:reifies rdfs:domain rdfs:Resource`, `rdf:reifies rdfs:range rdfs:Proposition` and `rdfs:Proposition rdfs:subClassOf rdfs:Resource`.

- source:: RDF 1.2 Semantics §9 (RDFS Interpretations)
- constrains:: [[decisions#Propositions are the image of IT on its domain]] {strength: must}
- constrains:: [[decisions#Conditions over triple terms are checked on every triple sort]] {strength: must}

## RDF 1.2 entailment patterns

RDF entailment has the patterns rdfD1, rdfD1a and rdfD2. RDFS adds rdfs14, which replaces a triple term with a blank node typed `rdfs:Proposition`, and rdfs14a, which says some proposition exists.

- source:: RDF 1.2 Semantics §8.1.1 (RDF entailment patterns) and §9.2.1 (RDFS entailment patterns)
- constrains:: [[decisions#rdfs14 as generalized Horn rules plus graph queries]] {strength: must}
- constrains:: [[decisions#Triple-term patterns in rules]] {strength: must}
- constrains:: [[decisions#Regime rule sets for simple and RDF entailment]] {strength: must}
- constrains:: [[decisions#Datatype rules in every position]] {strength: must, note: "binds rdfs-entailment#Datatype rules over recognized datatypes and #Datatype typing in every position"}

## RDF 1.2 semantics test suite

The W3C RDF 1.2 semantics suite has 29 active positive and negative entailment tests in the simple, RDF, RDFS and RDFS-Plus regimes. It is distributed under the W3C Test Suite and 3-clause BSD licences.

- source:: w3c/rdf-tests `rdf/rdf12/rdf-semantics/manifest.ttl`
- constrains:: [[decisions#The W3C semantics suite in the bridge package]] {strength: must}
- constrains:: [[decisions#Vacuity with propositions]] {strength: should}
- constrains:: [[decisions#The suite runner reads the recognized datatypes]] {strength: must, note: "binds rdf-semantics#RDF 1.2 semantics conformance"}

## RDFC-1.0

W3C RDF Dataset Canonicalization (Recommendation, 21 May 2024) fixes the canonical labeling of blank nodes and the sorted canonical N-Quads output.

It fixes first-degree hashes, N-degree hashing and the issuer order. Its test suite has 86 tests and is distributed under the W3C Test Suite and 3-clause BSD licences.

- source:: https://www.w3.org/TR/rdf-canon/ and w3c/rdf-canon `tests/manifest.jsonld`
- constrains:: [[decisions#RDFC-1.0 written in the core, with an isomorphism theorem]] {strength: must}
- constrains:: [[decisions#Digests over RDFC-1.0 canonical N-Quads]] {strength: must}
- constrains:: [[decisions#Canonical N-Quads as the comparison]] {strength: must, note: "requirement differential-testing › Document differential against oxilite"}
- constrains:: [[decisions#Canonicity proven where first-degree hashes are distinct]] {strength: must}
- constrains:: [[decisions#Steps 2 to 4 of RDFC as pure functions]] {strength: must}

## SHA-256 (FIPS 180-4)

SHA-256 is fixed by FIPS 180-4. It is the hash of RDFC-1.0, of graph digests and of rule digests. LeanRDF's implementation is tested on the NIST example vectors and is not proven against the standard.

- source:: FIPS 180-4 §6.2
- constrains:: [[decisions#Digests over RDFC-1.0 canonical N-Quads]] {strength: must}
- constrains:: [[decisions#Rules digest from a canonical rendering]] {strength: must}
- constrains:: [[decisions#Source digests per executable]] {strength: must, note: "realizes openspec:trust-manifest#Trusted executables and source digests"}

## Ill-typed literals have no denotation

A literal of a recognized datatype whose lexical form is not in the datatype's lexical space has no denotation, so a graph containing it has no D-interpretation. The lexical space of `xsd:string` is the strings of XML `Char`.

- source:: RDF 1.1 Semantics §7, RDF 1.2 Semantics §7.1; XSD 1.1 Part 2 §3.3.1
- constrains:: [[decisions#The datatype clash is about xsd:string only]] {strength: must}
- constrains:: [[decisions#Ill-typed strings in every D-interpretation]] {strength: must}
- constrains:: [[decisions#Ill-typed strings get sort 0 in presentations]] {strength: must}
- constrains:: [[decisions#Value equality as a relation on literals]] {strength: must}
- constrains:: [[decisions#Ill-typed literals clash at any depth]] {strength: must, note: "binds inconsistency#Ill-typed literal clashes"}

Since `add-d-entailment`, this constraint also binds the requirement `rdf-semantics#XSD interpretations` (must), and since `add-datatype-rules` the requirement `inconsistency#Ill-typed literal clashes` (must).

## OWL 2 inconsistency test suite

The W3C OWL 2 test suite has 128 inconsistency tests, 118 of them approved, published in a static manifest. W3C test suites are distributed under the W3C Test Suite and 3-clause BSD licences.

- source:: https://www.w3.org/2009/11/owl-test/all.rdf
- constrains:: [[decisions#W3C inconsistency tests selected by the clash search]] {strength: should}

## W3C negative entailment tests

The W3C RDF 1.2 semantics suite marks some tests as negative entailments: the data does not entail the result graph. They bind the countermodel finder and checker together with the positive tests, which must never be refuted.

- source:: w3c/rdf-tests `rdf/rdf12/rdf-semantics/manifest.ttl`
- constrains:: [[decisions#Canonical presentation from the closure]] {strength: must}
- constrains:: [[decisions#Triple-term sorts keyed by component sorts]] {strength: must}

## RDF/XML grammar

RDF/XML is read by the grammar of RDF 1.1 XML Syntax §7, with the RDF 1.2 productions for triple terms, annotations, base direction and the version announcement.

- source:: RDF 1.1 XML Syntax §2, §7 (W3C Recommendation, 25 February 2014); RDF 1.2 XML Syntax §2.8, §2.19, §2.20, §3.1, §5.1.2, §6.2 (Working Draft, 10 December 2026)
- constrains:: [[decisions#RDF/XML in the core package on its own XML reader]] {strength: must, note: "requirement rdf-xml › RDF XML parsing"}
- constrains:: [[decisions#The version announcement gates RDF 1.2 in RDF/XML]] {strength: must, note: "requirement rdf-xml › RDF 1.2 additions to RDF XML"}

## XML 1.0 and Namespaces in XML

RDF/XML documents are XML 1.0 documents with namespaces: well-formedness, references, entities and namespace resolution follow those two Recommendations.

- source:: XML 1.0 (Fifth Edition) §2 to §4; Namespaces in XML 1.0 (Third Edition)
- constrains:: [[decisions#RDF/XML in the core package on its own XML reader]] {strength: must, note: "requirement rdf-xml › XML reader"}

## oxilite command line

The flags of `oxilite load` and `oxilite query` that `leanrdf-fuzz` relies on, as of the commit in `fuzz/OXILITE_REV` (oxilite 0.10.0).

`load --location DB --file FILE [--format F] --no-system-graphs`, exit 1 with `error: Parser error ...` on a syntax error; `query --location DB --query Q --results-format json --no-system-graphs` (without the flag a store created by `query` gets system graphs); a query parse error starts `error: error at L:C:`.

- source:: `crates/oxilite-cli/src/main.rs` at `fuzz/OXILITE_REV`
- constrains:: [[decisions#oxilite through its command line]] {strength: must, note: "requirements differential-testing › Document differential against oxilite and SPARQL differential against oxilite"}

## ODRL 2.2 policies

ODRL 2.2 expresses policies as permissions, prohibitions and duties over parties, actions and assets, refined by constraints with operators and combined by logical constraints and conflict strategies.

The policy vocabulary of `leanrdf-policy` maps a subset of it; the mapping table is in the package documentation.

- source:: ODRL Information Model 2.2 (W3C Recommendation, 2018), §2.3–§2.6
- constrains:: [[decisions#Classes, not individuals, in rules]] {strength: should, note: "the ODRL mapping of the policy vocabulary"}
- constrains:: [[decisions#Value classes as computed facts]] {strength: should, note: "ODRL comparison operators lt … gt"}

## Model Context Protocol 2025-06-18

MCP is JSON-RPC 2.0 between a client and a server; over stdio, each message is one line of JSON, and the server writes nothing else to standard output.

A session starts with `initialize` (the client proposes a protocol version, the server answers one it supports, with its capabilities and `serverInfo`) and the `notifications/initialized` notification. A server with the tools capability lists tools with a name, a description and a JSON Schema `inputSchema` (`tools/list`), and answers `tools/call` with `content`, optional `structuredContent`, and `isError` for errors of the tool's own execution; unknown tools and invalid arguments are JSON-RPC errors. Notifications get no response.

- source:: Model Context Protocol specification, revision 2025-06-18: Base Protocol, Lifecycle, Transports (stdio), Server Features › Tools
- constrains:: [[decisions#Line-delimited JSON-RPC without a library]] {strength: must}
- constrains:: [[decisions#Only input errors are tool errors]] {strength: should, note: "isError is for errors of the tool's execution"}

## No Lean toolchain to check

Checking a certificate, deciding, validating or serving the checkers over MCP must not need elan, Lean or Lake on the user's machine.

The roadmap's F13 states it for releases on macOS and Linux, a container image, and Python and TypeScript wrappers over the `--json` command lines. Building from source, the libraries and the Elpi tools still need the toolchain.

- source:: docs/ROADMAP.md, F13 · Distribution
- constrains:: [[decisions#Statically linked executables in a tarball]] {strength: must}
- constrains:: [[decisions#Release the checkers, not the Elpi tools]] {strength: should}
- constrains:: [[openspec:distribution#No Lean toolchain needed]] {strength: must}

## Notation3 rules

Notation3 writes rules as implications between formulas, `{ body } => { head } .`, over the terms of Turtle, with `?v` universal variables and built-ins such as `math:lessThan`.

- source:: Notation3 Language, W3C Community Group Report (2023), §2.5 and §4; Notation3 Builtin Functions (`math:` namespace)
- constrains:: [[decisions#N3 subset for domain rules]] {strength: should}

## SPARQL 1.1 Entailment Regimes

Under an entailment regime a basic graph pattern is matched against the graph the data entails, not the asserted one, with answers restricted to a finite vocabulary so that there are finitely many.

The RDF and RDFS regimes take the vocabulary of the active graph and the regime's axioms; the regime is named per query, and other operators keep their algebra over the regime's BGP solutions.

- source:: SPARQL 1.1 Entailment Regimes (W3C Recommendation, 21 March 2013) §2 (extending BGP matching), §3 (RDF), §4 (RDFS)
- constrains:: [[decisions#SPARQL under a regime runs over the decide closure]] {strength: must}
- constrains:: [[decisions#Completeness of a regime query is decided per answer]] {strength: should, note: "answers over a finite vocabulary"}
- constrains:: [[openspec:sparql-entailment#Regime soundness]] {strength: must}

## Assurance pack contents

Each release must carry, for a third party, a trust-base manifest, the simplifications with their impact, the W3C pass report, reproducible builds, signed binaries with SLSA provenance, and a mapping to AI regulation.

The roadmap's F12 asks for these per release, and says most of the content exists already: the feature packages it.

- source:: docs/ROADMAP.md, F12 · Assurance pack
- constrains:: [[decisions#The assurance pack reads what the build already checks]] {strength: must}
- constrains:: [[decisions#The assurance pack travels with the tarballs]] {strength: must}
- constrains:: [[openspec:assurance-pack#Assurance pack script]] {strength: must}

## EU AI Act and ISO/IEC 42001

The EU AI Act (Regulation (EU) 2024/1689) sets record-keeping (Art. 12) and accuracy, robustness and cybersecurity (Art. 15) obligations for providers of high-risk AI systems; ISO/IEC 42001:2023 lists AI management-system controls in Annex A.

Both bind the provider or organization, not a component such as LeanRDF. Their texts are not reproduced in this repository.

- source:: Regulation (EU) 2024/1689, Articles 12 and 15; ISO/IEC 42001:2023, Annex A
- constrains:: [[decisions#The compliance mapping points to evidence only]] {strength: must}
- constrains:: [[openspec:assurance-pack#Compliance mapping]] {strength: must}
