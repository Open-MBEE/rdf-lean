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

It also binds `OWLCondsFull` ([[simplifications#OWL 2 full conditions relative to LeanRDF's datatypes]]).

SinceNo rule, checker or countermodel uses the `Over` relations yet: to every rule and to the base relations, `"01"^^xsd:integer` and `"1"^^xsd:integer` are still different terms, until `add-datatype-rules`. The decision procedure's fragment condition D8 (the classes of the three datatypes hold only their literals) keeps the canonical countermodel within the base value spaces ([[simplifications#Entailment decided only on a fragment]]).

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

Omitted are the conditions on vocabulary no included rule or clash rule uses (datatypes, and every cardinality other than zero and one) and, for `rdfs:domain`, `rdfs:range`, `rdfs:subPropertyOf` and `owl:equivalentProperty`, the extensional reverse directions. Every field is a consequence of the full semantics, so more interpretations qualify and every soundness theorem holds for full OWL 2 RDF-Based entailment. This is now the theorem `OWLCondsFull.toOWLConds`, whose proof found `avf` too strong outside `IR` ([[decisions#The full conditions imply the rule conditions]]).

- source:: OWL 2 RDF-Based Semantics §5
- impact:: soundness-neutral
- deviates_from:: [[constraints#OWL 2 RDF-Based Semantics]]

## OWL 2 full conditions relative to LeanRDF's datatypes

`OWLCondsFull` reads the datatype side of OWL 2 RDF-Based Semantics over D₀ and canonical literals only; §5.7 and the datatype map of Definition 4.1 are not transcribed.

OWL refutations, once a checker exists, are relative to D₀ = `{xsd:string, rdf:langString, rdf:dirLangString}` and the canonical literals of `xsd:nonNegativeInteger` and `"true"^^xsd:boolean`. The field `numbers` is an assumption standing in for Definition 4.1, and non-canonical numerals (`"02"^^xsd:nonNegativeInteger`) are not read as numbers. The rows with `owl:onProperties` are read for a single property. Positive results are unaffected.

- source:: OWL 2 RDF-Based Semantics Definition 4.1 and §5.7
- impact:: scope
- deviates_from:: [[constraints#OWL 2 RDF-Based Semantics]]
- deviates_from:: [[constraints#XSD datatypes]]
- explained_by:: [[decisions#Full conditions relative to the recognized datatypes]]

## OWL 2 RL list rules up to a length cap

`owlRulesFor g` and `owlClashRulesFor g` have the list rules for the lists of `g` up to 64 members, 16 for pair rules; the datatype rules are left out.

What stays incomplete: lists longer than `maxListLength` (64), and for `prp-adp`, `cax-adc`, `eq-diff2` and `eq-diff3` longer than `maxPairListLength` (16), which get no rule and are reported as skipped; lists that are malformed, or created only by derivation (the expansion reads the data, not the closure); and the datatype rules (`dt-*`, `dt-not-type` among them), which depend on value spaces the semantics does not interpret. Measured over the 705 RDF/XML ontologies of the W3C OWL 2 test manifest, no list exceeds 64 members; two tests (`WebOnt-miscellaneous-001` and `-002`) have an `owl:distinctMembers` list of 41, over the pair cap. Fewer rules lose completeness, and fewer clash rules lose inconsistencies, never soundness: every instance of every length is proven sound.

- source:: OWL 2 Profiles §4.3
- impact:: incompleteness
- deviates_from:: [[constraints#OWL 2 RL rules]]
- explained_by:: [[decisions#List rules as templates expanded per occurring length]]

## Term checks within LeanRDF's datatypes and regex engine

SHACL term checks compare values only for the XSD datatypes of `LeanRDF.Xsd`, and `sh:pattern` uses LeanRDF's regex engine.

A value of another datatype is compared as a term, and a pattern outside the engine's syntax is a read error, so some shapes graphs that other validators accept get another report or none.

- source:: SHACL §4.3, §4.4, §4.6
- impact:: scope
- deviates_from:: [[constraints#SHACL Core]]

## Recursive shapes by a chosen fixpoint semantics

SHACL §3.4 leaves recursion undefined; LeanRDF validates recursive shapes under the well-founded violation fixpoint, which adds `undetermined` beside conforms and violates.

`readShapes` still rejects recursive shapes for the tree validator; `readSchema` and `validateSchema` accept them. A positive cycle conforms, and a shape that depends negatively on itself can leave a focus node undetermined, which fails validation without a `sh:ValidationResult`.

- source:: SHACL §3.4
- impact:: scope
- deviates_from:: [[constraints#SHACL Core]]
- explained_by:: [[decisions#Recursive shapes by the well-founded violation fixpoint]]

### Oxilite on a self-loop

On the recorded `recursive` sample, oxilite (rudof) reports `ex:c`, which knows only itself, as violating `ex:PersonShape`; under LeanRDF's typing the positive cycle conforms.

Every other result of the sample agrees on focus node, path and component. The test `ShaclTests/Oxilite.lean` names this one difference.

## EL rules for intersections of two or three classes

Role chains, nominals and datatypes are not reasoned about under EL, nor intersections over the list cap; intersections of any other length are, by `el-int-e` and `el-int-i` instances.

The ten static EL rules handle two and three members, and `elListRules g` the other lengths of `g` up to 64. Subsumptions that need what is left out are missed, never wrong. The semantic condition holds for sequences of every length.

- source:: OWL 2 Profiles §2
- impact:: incompleteness
- deviates_from:: [[constraints#OWL 2 EL profile]]
- explained_by:: [[decisions#List rules as templates expanded per occurring length]]

## Datatype rules see asserted positions only

In the default `rdf` and `rdfs` regimes, the GrdfD1 rules type a literal that is the object of a triple; a literal inside a triple term, or in subject or predicate position, is not typed.

RDF 1.2 Semantics §8.1.1 states rdfD1 for a literal that *appears* in a triple, triple terms included. Soundness is unaffected, since every typing the rules derive is entailed; the rule set is only less complete. The decision procedure's fragment conditions D2 (no triple terms) and D6 (literals asserted as objects) exclude the inputs where this matters ([[simplifications#Entailment decided only on a fragment]]).

Since `add-datatype-rules`, the `Over` rule lists narrow it: `rdfsRulesOver ds`, for every `ds` including `[]`, types literals in subject position and at any depth inside propositions, and `rdfRulesOver ds` types literals of `ds` in subject and object position. `rdfsRules` and `rdfRules` keep it, so their digests do not change; a literal in predicate position, and under RDF a literal inside a triple term, is still not typed.

- source:: RDF 1.2 Semantics §8.1.1
- impact:: incompleteness
- deviates_from:: [[constraints#RDF 1.2 entailment patterns]]
- explained_by:: [[decisions#rdfsRules stays frozen]]

## Canonical labels for blank nodes in triple terms

RDFC-1.0 predates RDF 1.2 triple terms, so LeanRDF extends it to blank nodes at any depth inside triple terms.

The extension has three parts. A blank node is mentioned by every quad it occurs in at any depth. The serialization for hashing writes `_:a` and `_:z` at every depth. A blank node nested in a triple term is related through the position of the top-level term that contains it.

On datasets without triple terms this is RDFC-1.0 unchanged, and the W3C suite passes. A future W3C canonicalization for RDF 1.2 may differ, and would then get its own digest prefix. The canonicity theorems cover the extension as implemented, since its blank nodes are hashed by the same functions.

- source:: RDFC-1.0 §4.6–§4.8; RDF 1.2 Concepts §3.6
- impact:: interoperability
- deviates_from:: [[constraints#RDFC-1.0]]

## Canonicity is tested, not proven

Canonicity is proven only where distinct blank nodes have distinct first-degree hashes (`canonicalNQuadsWith_iso`); beyond, where Hash N-Degree Quads runs, it is tested. SHA-256 is tested on the NIST vectors, not proven.

On the fragment the theorem holds for every hash function, so it does not depend on SHA-256. `firstDegreeDistinct` decides the fragment, and 33 of the 64 W3C rdf-canon evaluation tests are in it. The others, and relabeled and reordered copies of them, are tested.

`leanrdf-fuzz` also exercises canonicity on generated datasets: the document oracle compares LeanRDF's and oxilite's canonical N-Quads for every case both accept.

What is proven is that canonicalization never merges or invents blank nodes (`canonical_iso`). A canonicity bug would make two copies of the same data get different digests, so a good certificate would be rejected. It could not make a wrong certificate pass.

- source:: RDFC-1.0 §4.4
- impact:: assurance
- deviates_from:: [[constraints#RDFC-1.0]]
- deviates_from:: [[constraints#SHA-256 (FIPS 180-4)]]
- explained_by:: [[decisions#Canonicity proven where first-degree hashes are distinct]]
- changed_by:: [[changes#prove-rdfc-canonicity]] {note: "narrowed to the datasets outside the fragment"}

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

## No classify tool

`leanrdf-mcp` serves nine tools, `explain` among them since F16; the roadmap's F3 also names `classify`, which is not served.

Classification is `leanrdf-classify`, in `leanrdf-elpi`: it uses lean-elpi's search, which the server does not depend on. Lean alone can classify: `saturate` of `leanrdf-decide` with `Owl.owlELRulesFor g` (181 rules, `RulesOK` holds) closed `examples/owl-el-anatomy/anatomy.ttl` to 716 triples and 228 subsumptions, but took 131,602 ms interpreted with naive rounds, against well under a second in Elpi. A served `classify` needs a semi-naive Lean closure first. Soundness is unaffected: a tool that is not listed claims nothing. An agent can classify with `leanrdf-classify` and check its certificates with the `check` tool.

- source:: docs/ROADMAP.md, F3 · Agent surface
- impact:: scope
- deviates_from:: [[constraints#Model Context Protocol 2025-06-18]] {note: "the tools a client discovers with tools/list are fewer than the roadmap's list"}
- explained_by:: [[decisions#An MCP server package without Elpi]]

## Reachability-minimal certificates only

`--minimize` removes the nodes no answer or clash depends on; it does not look for a smaller derivation, so a minimized certificate may be larger than the smallest one for the same answers.

`minimize_used` is the claim: every node is a goal, a clash premise or a premise of a later node. A smallest certificate over all derivations would need a search over alternatives the certificate does not hold, and is NP-hard in general. Soundness is unaffected: the minimized certificate is accepted by the same checker (`minimize_accepted`).

- source:: docs/ROADMAP.md, F16 · Minimal certificates and faithful explanations
- impact:: scope
- deviates_from:: [[constraints#oxilite why trees]] {note: "minimal means minimal for the derivation given, not over every derivation"}
- explained_by:: [[decisions#Minimization by backward reachability]]

## Refutations explained by ground query triples only

For an accepted countermodel, `--explain` lists the ground query triples the model makes false. A query triple with blank nodes fails under every assignment of the model's sorts but has no single witness, so it is not listed; the text says so.

`--explain` is an input error with `--datatypes` countermodels, and `--minimize` and `--explain` with memory certificates (`--statements`). Soundness is unaffected: the verdict and its theorem are the checker's, the explanation only adds a reading of it.

- source:: docs/ROADMAP.md, F16 · Minimal certificates and faithful explanations
- impact:: scope
- deviates_from:: [[constraints#oxilite why trees]] {note: "a refutation is explained by its model's false triples, not by a tree"}
- explained_by:: [[decisions#Refutations are explained by the model]]

## No Windows builds

Releases have tarballs for Linux x86_64 and macOS arm64 only; there are no Windows, Linux arm64 or macOS x86_64 executables.

The release workflow runs on `ubuntu-latest` and `macos-latest`. On other platforms the container image (linux/amd64) or a build from source serves. Soundness is unaffected: the same code is compiled everywhere, and a platform without a tarball claims nothing.

- source:: docs/ROADMAP.md, F13 · Distribution
- impact:: scope
- deviates_from:: [[constraints#No Lean toolchain to check]] {note: "Windows users need the image or a toolchain"}
- explained_by:: [[decisions#Statically linked executables in a tarball]]

## No Elpi tools in the release

`leanrdf-demo`, `leanrdf-oxilite` and `leanrdf-classify` are not in the tarballs or the image; they are built from source with lean-elpi.

They search; the shipped checkers check what they find. `leanrdf-decide` finds certificates and countermodels for simple, RDF and RDFS entailment without Elpi. Soundness is unaffected.

- source:: docs/ROADMAP.md, F13 · Distribution
- impact:: scope
- deviates_from:: [[constraints#No Lean toolchain to check]] {note: "searching with Elpi still needs the toolchain"}
- explained_by:: [[decisions#Release the checkers, not the Elpi tools]]

## Wrappers not on PyPI or npm

`leanrdf` and `@leanrdf/client` are installed from the repository; no workflow publishes them, and their READMEs describe the manual steps.

Publishing a package name is a decision for the maintainer, with accounts and tokens outside the repository. Until then `pip install` from a Git URL and `npm install` from a checkout serve. Soundness is unaffected.

- source:: docs/ROADMAP.md, F13 · Distribution
- impact:: scope
- deviates_from:: [[constraints#No Lean toolchain to check]] {note: "installing the wrappers needs the repository, not a registry"}
- explained_by:: [[decisions#Wrappers spawn the command lines]]

## An N3 subset for domain rules

Domain rules read only Horn rules: one head triple, triple patterns and six `math:` comparisons in the body, no blank nodes, nested formulas, negation or other built-ins.

Each rule maps one to one to a `Rule` the checkers already handle. Everything outside the subset is refused with a position, never read with another meaning. Soundness is unaffected.

- source:: docs/ROADMAP.md, F14 · Domain rules as declared axioms
- impact:: scope
- deviates_from:: [[constraints#Notation3 rules]] {note: "only safe Horn rules with one head triple"}
- explained_by:: [[decisions#N3 subset for domain rules]]

## Domain-rule countermodels ignore comparisons

The model check of domain rules drops their comparison guards, so a countermodel that satisfies a rule only because a comparison fails is rejected.

`leanrdf-decide --axioms` then answers UNKNOWN, never a wrong REFUTED. There is no fragment and no completeness theorem under domain rules.

- source:: docs/ROADMAP.md, F14 · Domain rules as declared axioms
- impact:: incompleteness
- deviates_from:: [[constraints#Notation3 rules]] {note: "comparisons are not evaluated in countermodels"}
- explained_by:: [[decisions#Countermodels check domain rules over sorts]]

## Domain rules without datatypes or memory

`--axioms` cannot be combined with `--datatypes`, with memory certificates (`--statements`) or with `--emit-lean`; each is an input error.

The `Over` regimes, the memory view and the kernel emitter have their own rule lists and digests; combining them with domain rules is left for later. Soundness is unaffected.

- source:: docs/ROADMAP.md, F14 · Domain rules as declared axioms
- impact:: scope
- deviates_from:: [[constraints#XSD datatypes]] {note: "domain rules are checked under D₀ only"}
- explained_by:: [[decisions#Domain rules are trusted axioms]]

## No OWL 2 RL regime for SPARQL

`--regime` takes simple, rdf and rdfs; there is no OWL 2 RL regime, though the roadmap names one.

The certified OWL 2 RL closure lives in `leanrdf-owl` and `leanrdf-check` and is not a saturation trace of `leanrdf-decide`, which the regime theorems are about. Soundness is unaffected.

- source:: docs/ROADMAP.md, F10 · SPARQL under entailment regimes
- impact:: scope
- deviates_from:: [[constraints#SPARQL 1.1 Entailment Regimes]] {note: "the OWL 2 RDF-Based and Direct Semantics regimes, §5 and §6"}
- explained_by:: [[decisions#SPARQL under a regime runs over the decide closure]]

## Regime queries saturate the default graph only

Under a regime only the query's default graph is replaced by its closure; named graphs (`GRAPH`) are matched as loaded, and property paths are evaluated over the closure without regime semantics of their own.

An answer with `GRAPH` or a property path is never marked complete. Its rows over the default graph are still entailed.

- source:: docs/ROADMAP.md, F10 · SPARQL under entailment regimes
- impact:: incompleteness
- deviates_from:: [[constraints#SPARQL 1.1 Entailment Regimes]] {note: "the regime applies to every BGP of the active graph"}
- explained_by:: [[decisions#Completeness of a regime query is decided per answer]]

## Regime completeness only on the closure's vocabulary

`complete: true` needs the V1 conditions for the whole closure's vocabulary, no blank node in the closure, and every query term in the regime graph; under domain rules an answer is never complete.

Outside these conditions the answer is relative to the closure: rows are entailed, and a missing row is not a refutation.

- source:: docs/ROADMAP.md, F10 · SPARQL under entailment regimes
- impact:: incompleteness
- deviates_from:: [[constraints#SPARQL 1.1 Entailment Regimes]] {note: "answers relative to a closure instead of the entailed graph"}
- explained_by:: [[decisions#Completeness of a regime query is decided per answer]]

## Regime graph without the axiomatic propositions

On data without triple terms the regime graph drops the closure's triple-term triples, the two RDF 1.2 RDFS axioms about `<<( rdf:type rdf:type rdf:Property )>>`.

A query over such data cannot match them with a term of the data, but `SELECT * WHERE { ?s ?p ?o }` no longer lists them. Soundness is unaffected: the regime graph is a subset of the closure.

- source:: docs/ROADMAP.md, F10 · SPARQL under entailment regimes
- impact:: soundness-neutral
- deviates_from:: [[constraints#RDF 1.2 triples and triple terms]] {note: "axiomatic triple terms are not queried on basic data"}
- explained_by:: [[decisions#SPARQL under a regime runs over the decide closure]]

## Release tarballs are not bit-reproducible

The executables of a release rebuilt bit for bit in the one experiment made (macOS arm64, two clean builds), but the `.tar.gz` files differ, because `tar` and `gzip` record file times and owners.

`scripts/dist.sh` packs with the system tools. The `SHA256SUMS` inside each tarball identifies its contents, and `reproducibility.md` of the assurance pack says to compare those. Linux builds, a second machine and unstripped executables have not been compared.

- source:: docs/ROADMAP.md, F12 · Assurance pack ("reproducible builds")
- impact:: assurance
- deviates_from:: [[constraints#Assurance pack contents]] {note: "reproducibility measured once, tarballs not reproducible"}
- explained_by:: [[decisions#The assurance pack travels with the tarballs]]

## No code signing of the executables

Release files are covered by SHA-256 digests and SLSA build provenance signed with a short-lived Sigstore certificate; the executables are not code-signed, and on macOS carry an ad hoc signature only.

The roadmap asks for signed binaries. Provenance ties each tarball to the release workflow and the tagged commit, which is what a signature by a long-lived key would assert, without the key ([[decisions#Publish only on a tag push]]). macOS Gatekeeper and Windows signing are not addressed. The container image has no attestation.

- source:: docs/ROADMAP.md, F12 · Assurance pack ("signed binaries with SLSA provenance")
- impact:: scope
- deviates_from:: [[constraints#Assurance pack contents]] {note: "provenance, not code signing"}
- explained_by:: [[decisions#The assurance pack travels with the tarballs]]

## Some W3C counts are checked in CI, not in the pack build

The W3C report of a release pack takes the counts of the Elpi suites (RDF 1.2 Semantics, its countermodels, the OWL 2 inconsistency tests) from their pinned values, checked by the `elpi` CI job, since the release does not build `lean-elpi`.

The other suites' test libraries are built by the pack's own build, and SHACL Core is run. Each suite of the report says where it was checked.

- source:: docs/ROADMAP.md, F12 · Assurance pack ("the W3C pass report")
- impact:: assurance
- deviates_from:: [[constraints#Assurance pack contents]] {note: "Elpi suites checked by CI"}
- explained_by:: [[decisions#The assurance pack reads what the build already checks]]
