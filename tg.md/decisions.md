---
type: Decision
status: accepted
date: 2026-10-29
owner: Volodymyr Pavlyshyn
openspec: [rdf-core, ntriples, rdf-semantics, rdfs-entailment, elpi-bridge, certificates, demo, turtle, release, datasets, xsd-values, oxilite-bridge, sparql-algebra, sparql-syntax, owl-rl, shacl-core, owl-el, statement-graphs, certificate-check, rdf-canonicalization, inconsistency, countermodels, write-gate, entailment-decision, rdf-xml, differential-testing, kernel-check, trust-manifest, certified-memory, policy-decisions, mcp-server, distribution, sparql-entailment, assurance-pack]
---
# Decisions

The architecture decisions of LeanRDF, from the design interview of 2026-10-29 over the v0.1 handoff. The rules they answer to are in [[constraints]]; departures from the W3C texts are in [[simplifications]].

Each decision states its context, the choice and its consequences, then typed edges to the constraints and earlier decisions that force it.

## Elpi finds, Lean checks

Search runs in untrusted Elpi code; a result is reported as entailed only when a verified Lean checker accepts its certificate. The trusted base is the kernel, the checker and the semantics.

**Context.** Rule closure needs search, and search code is large and changes often. Proving the search correct would freeze it.

**Decision.** Untrusted: lean-elpi, the generated rule clauses, the saturation driver, any external engine. Trusted: the Lean kernel, `LeanRDF.Semantics`, `Derives` and the certificate checker with its soundness theorem.

**Consequences.** Every search bug shows up as a rejected certificate, never as a wrong answer. The checker and its proofs carry the whole guarantee, so they stay small.

- motivated_by:: [[constraints#Simple interpretations]] {weight: secondary}

## Own checker first, LF backend later

Certificates are proof DAGs checked by a computable Lean function with a soundness theorem; lean-elpi's LF proof terms are a later, optional second backend.

**Context.** lean-elpi offers two routes: plain Elpi returning answers, with the proof built as an explicit argument, or the LF layer, which records proof terms and exports them for the kernel.

**Decision.** Build the DAG certificate and `check`/`check_sound` route first (M4, M5). Keep `Rule` plain data so that an LF signature can be generated from it later. Rejected for now: LF export as the only route, because its proofs are trees without sharing, it accepts certificates only from lean-elpi, and it would need a bridge theorem from the exported inductive to `Derives`.

**Consequences.** External engines such as Nemo or Oxigraph can emit certificates for the same checker. The LF backend stays possible without changing the rule format.

- motivated_by:: [[constraints#LF proof terms are trees]] {weight: primary}
- motivated_by:: [[decisions#Elpi finds, Lean checks]]

## Forward-chaining saturation in Elpi

The Elpi side computes the closure by semi-naive forward chaining, recording each triple's justification in a `std.map`; queries are lookups in the closure.

**Context.** Backward `derive` clauses loop on `rdfs5`, `rdfs7` and `rdfs11` as soon as a graph has a `subClassOf` or `subPropertyOf` cycle, and lean-elpi has no tabling.

**Decision.** A fixed driver `saturate.elpi` applies all rules until no new triple appears, keyed by triple, with value = rule name plus premise triples. The API is `saturate : Graph → Closure` plus a goal lookup, replacing the handoff's "first derivation of the goal". Rejected: visited-set backward search (no sharing, re-searches per query) and iterative deepening (exponential in chain length, complete only up to the bound).

**Consequences.** Termination holds by construction: the rules invent no terms, so the closure has at most |terms|³ triples. The readout is already a proof DAG with sharing. As first built, known triples were hypothetical `rdf.known` clauses and the seen set was a `std.set` of printed triples. Since [[changes#perf-10x]], Lean drives the semi-naive rounds over interned terms; see [[decisions#Lean-driven rounds over interned terms]].

- motivated_by:: [[constraints#lean-elpi has no tabling]] {weight: primary}
- changed_by:: [[changes#perf-10x]] {date: 2026-11-25, note: "Lean drives the rounds; Elpi runs one clause step per predicate"}

## Own certificate format with a Datalog export

LeanRDF defines its own certificate: nodes with ids, a rule name and premise ids in body order, over N-Triples-style terms. An exporter writes CertifyingDatalog's `GraphProblemInput` for cross-checks.

**Context.** The handoff asked for compatibility with CertifyingDatalog. Its format has no rule names (the checker searches all rules per node), keys nodes by atom, allows constant terms only, and its library needs Mathlib.

**Decision.** Own format and checker in core Lean. Terms serialize as `<iri>`, `_:b`, `"lex"^^<dt>`, `"lex"@lang`, reusing the N-Triples parser. A separate exporter encodes triples as `triple(s,p,o)` and the rules as Datalog for the CertifyingDatalog binary, used as an independent test, not a trust dependency. Rejected: depending on CertifyingDatalog and bridging its Datalog semantics to `Derives`.

**Consequences.** Checking is one pass with one match per node. The project has no Mathlib anywhere, which removes the handoff's exception for `LeanRDF.Cert`. As built: `check_sound` gives `Derives`, `checkQuery_sound` gives RDFS entailment, and Boolean forms (`checkB`, `checkQueryB`) let tests obtain both with `native_decide`, because `Except` has no decidable equality. Since `shrink-trusted-base` the export covers every rule (guards and triple terms as facts), and the `datalog` CI job runs CertifyingDatalog on every recorded certificate; small certificates are also proven with `decide +kernel` through the kernel checker.

- motivated_by:: [[constraints#CertifyingDatalog needs Mathlib]] {weight: primary}
- motivated_by:: [[decisions#Dependency-free core package]]

## Opaque hash-set graph

`Graph` wraps `Std.HashSet Triple` and is opaque: its API is membership, with lemmas `mem_empty`, `mem_insert`, `mem_union`, `mem_singleton` and `mem_ofList`.

**Context.** Hash sets are fast for the checker's "fact ∈ g" test but not extensional, and their iteration order depends on hashing and insertion history.

**Decision.** Proofs and callers use only `∈` and the membership lemmas, never graph equality or the representation. Serializers (N-Triples, certificates) sort triples. Rejected: `ExtHashSet` (extensionality is never needed) and `TreeSet` (O(log n) lookups for an order that sorting gives anyway).

**Consequences.** Round-trips and golden tests are stable regardless of input order. Switching the representation later touches one file.

- motivated_by:: [[constraints#lean-elpi has no dependencies]] {weight: secondary}

## Generalized triples inside

Terms of any kind may appear in any position of a `Triple`; `Triple.WellFormed` and a smart constructor give strict RDF 1.1 triples where the input requires them.

**Context.** Closure under the RDFS rules leaves strict RDF: `rdfs3` concludes `"5" rdf:type C` from a literal object.

**Decision.** `Triple` is generalized, as in the handoff; parsers produce well-formed triples and `Satisfies` is defined for generalized ones.

**Consequences.** Derivations and certificates may contain literal subjects; serializing such a triple to N-Triples is an error, and certificates use their own term syntax.

- motivated_by:: [[constraints#Entailment rules use generalized RDF]] {weight: primary}

## Literals are typed or language-tagged

`Literal` is `typed lex dt | lang lex tag`, so a language tag without `rdf:langString` cannot be represented; parsers and smart constructors lowercase tags.

**Context.** The handoff's structure with `datatype` and `lang : Option String` admits states RDF forbids.

**Decision.** `Literal.datatype` is derived (`.lang` gives `rdf:langString`). `Literal.mk?` rejects `.typed _ rdf:langString`, and parsers use only smart constructors. Language tags are lowercased, which RDF 1.1 Concepts allows. IRIs stay unvalidated strings in Core; the N-Triples parser enforces `IRIREF` and unescapes `\u` and `\U`.

**Consequences.** No well-formedness hypothesis travels with every literal. `"a"@EN` and `"a"@en` are the same term.

- motivated_by:: [[constraints#Language tag iff langString]] {weight: primary}
- motivated_by:: [[constraints#IRIs are RFC 3987 IRIs]] {weight: secondary}

## Single-carrier interpretations

An interpretation has one carrier `Dom : Type` with `IR` and `IP` as predicates on it, a well-typed `IEXT`, `IS` into `IR ∪ IP` and a partial `IL` into `IR`.

**Context.** The handoff sketched `IR` and `IP` as separate types. RDFS needs one element to be both a resource and a property (the `?a` of `rdfs2`), and `IS` has no single target type when they are separate.

**Decision.** `Dom : Type`; `IR IP : Dom → Prop` with `IR` non-empty; `IEXT : Dom → Dom → Dom → Prop` with `IEXT p x y → IP p ∧ IR x ∧ IR y`; `IS : IRI → Dom` into `IR ∪ IP`; `IL : Literal → Option Dom` into `IR`; blank-node assignments `A : BlankNode → Dom` into `IR`. Rejected: `IP ⊆ IR` as a simplification, and two types.

**Consequences.** A direct transcription of §5 with no simplification except the universe level. Proofs get side conditions such as `IR (I y)`, discharged from the well-typedness of `IEXT`.

- motivated_by:: [[constraints#Simple interpretations]] {weight: primary}

## Layered interpretations with a core

`SimpleInterp`, `RDFInterp` and `RDFSInterp` transcribe the spec's condition tables in full; soundness is proved against a minimal `RDFSCore` and lifted.

**Context.** Soundness over a larger class of interpretations is the stronger theorem. The six M3 rules use only the conditions on `rdf:type`, domain, range, `subClassOf` and `subPropertyOf`.

**Decision.** Full structures, citing each condition, including the axiomatic triples as `∀ n` conditions and the two required datatypes through abstract value fields `strVal` and `langVal`. `RDFSCore` holds the conditions the proven rules use; `RDFSInterp → RDFSCore` lifts `Derives.sound`. Each rule added later pulls its conditions into the core.

**Consequences.** The semantics names what it covers honestly, and the proofs stay small. D-entailment beyond the two datatypes is a recorded simplification. Since `add-rdfs-full` the core also holds the RDF condition on `IP`, the axioms and the literal-value consequences of §7.1, so it is derived from `IsRDFS` (`DInterp.IsRDFS.toCore`) rather than from the RDFS conditions alone.

- motivated_by:: [[constraints#RDF interpretations recognize two datatypes]] {weight: primary}
- motivated_by:: [[constraints#RDFS interpretation conditions]] {weight: primary}

## Readings of the condition tables

Where the RDF 1.1 Semantics tables leave room, LeanRDF reads them one fixed way and records it here, so a reader checking the transcription knows what to expect.

**Context.** Some table rows are compressed: "transitive and reflexive on IP", "rdf:_1, rdf:_2, …", and two descriptions of the `rdf:langString` class.

**Decision.** Transitive everywhere and reflexive on `IP` (and on `IC`). Container membership properties are `rdf:_(n+1)` for every `n`, so `rdf:_0` gets no axioms. The `rdf:langString` value space is the pairs with lowercased tags. Blank-node mappings are total into `IR`. RDF and RDFS conditions are Prop structures over a `DInterp`, one field per row.

**Consequences.** Each field cites one row; a disagreement with the spec is a one-field fix.

- motivated_by:: [[constraints#RDF interpretations recognize two datatypes]] {weight: primary}
- motivated_by:: [[constraints#RDFS interpretation conditions]] {weight: primary}

## Small-model family for vacuity

All vacuity countermodels come from one parametric RDFS interpretation over `Term`, in which `rdfs:subClassOf` is inclusion of class extensions; each countermodel only chooses empty classes or properties.

**Context.** Countermodels must satisfy every RDFS condition, including the infinite `rdf:_n` axioms. A canonical-closure model would amount to a completeness proof.

**Decision.** Every element is a resource and a property. Every class contains everything except `xsd:string`, `rdf:langString` and the custom classes. Non-vocabulary properties relate everything except the custom properties. `rdfs:subPropertyOf` is reflexivity plus everything below `rdfs:member` plus the `isDefinedBy` axiom, and domains and ranges are defined against an over-approximation of the extensions. Custom classes must avoid `universalClasses`, the classes the axioms force to be total.

**Consequences.** The model existence theorem, three non-entailments and their RDFS conditions are kernel proofs in `Tests/Semantics/`. A new axiom whose object is a new class must be added to `universalClasses`.

- motivated_by:: [[decisions#Semantics tested against vacuity]] {weight: primary}

## Horn rules matched by the checker

A `Rule` has a name, body and head triple patterns, and decidable guards; rules are range-restricted with unique names, and the checker computes σ by matching premises in body order.

**Context.** The checker must reject wrong instances without searching. Some RDFS 1.1 patterns need side conditions: `rdfs1` and `GrdfD1` need `ddd ∈ D`, and the axiomatic triples for `rdf:_n` need an IRI test.

**Decision.** `Pat := var n | const t`; `Rule := {name, body : List (Pat × Pat × Pat), head, guards : List Guard}` with `Guard` a small closed inductive of decidable predicates, each with a semantic lemma. Guards exist from M3; `add-rdfs-full` gives them three constructors (container membership IRI, `xsd:string` literal, language-tagged literal), each decided by `Guard.check` and proven by `Guard.check_sound`. Axiomatic triples are rules without premises. `check` matches each body pattern against its premise's conclusion, fails on inconsistent bindings, evaluates guards, and compares `σ(head)` with the node's conclusion. Every RDFS 1.1 pattern is Horn: `rdfD1` is replaced by `GrdfD1` over generalized RDF.

**Consequences.** `check_sound` rests on one matching lemma, `match p t = some σ → σ.apply p = t`. Adding the remaining RDFS rules in `add-rdfs-full` changes no format.

- motivated_by:: [[constraints#Entailment rules use generalized RDF]] {weight: primary}
- motivated_by:: [[decisions#Own certificate format with a Datalog export]]

## Rules generated from Lean

The Lean `List Rule` is the single source of truth: a Lean function emits one Elpi `step` clause per rule, and a fixed hand-written driver runs the saturation.

**Context.** A hand-written `rdfs.elpi` duplicates the proven rules; drift is never unsound but shows up as certificates the checker rejects.

**Decision.** `stepClauses : Rule → Except String (List String)` generates clauses asserted at load time; `saturate.elpi` is hand-written and rule-independent. Terms cross through a hand-written encoding ([[decisions#Hand-written Elpi term encoding]]). Rejected: hand-written rules, and a generic rule interpreter in Elpi (loses indexing).

**Consequences.** New rules, including OWL RL later, are a Lean change only. The generator is untrusted like the rest of the Elpi side.

- motivated_by:: [[decisions#Horn rules matched by the checker]]
- motivated_by:: [[decisions#Elpi finds, Lean checks]]

## Hand-written Elpi term encoding

RDF terms cross to Elpi through a hand-written encoder and decoder with `rdf.`-prefixed constructors, not through `deriving Elpi`.

**Context.** The interview assumed `deriving Elpi` on `IRI`, `Literal`, `Term` and `Triple`. Derived names follow the Lean names, so the kind would be `term`, which lean-elpi uses for Lean expressions, and the constructors would be bare `iri`, `bnode`, `lit`.

**Decision.** `encodeTerm`/`decodeTerm` over `rdf.iri S`, `rdf.bnode L`, `rdf.typed Lex Dt`, `rdf.lang Lex Tag`, and `rdf.t S P O` for triples, declared in `saturate.elpi`. Literals are flattened into the term kind. Decoding is untrusted.

**Consequences.** About 30 lines instead of four `deriving` clauses, and no name clashes. The certificate checker never sees Elpi terms.

- motivated_by:: [[constraints#Derived Elpi names follow the Lean names]] {weight: primary}
- motivated_by:: [[decisions#Elpi finds, Lean checks]]

## Axiom-clean library

Library theorems use only `propext`, `Quot.sound` and `Classical.choice`; `native_decide` is allowed only under `Tests/`, and the runtime guarantee is "verified checker, compiled".

**Context.** `check` returns `Except String Triple`. Kernel `decide` cannot evaluate it on hash-set graphs; `native_decide` adds `Lean.ofReduceBool` and trusts the compiler.

**Decision.** A test runs `#print axioms` on `Derives.sound`, `check_sound` and the other key theorems and fails on any other axiom. Golden tests may use `native_decide` to state `Derives rdfsRules g t` and `g.RDFSEntails h` for concrete graphs. The demo trusts the compiled checker and says so. No kernel-reducible checker in v0.x; amended by `shrink-trusted-base`: small certificates on literal data now have a kernel path (`LeanRDF.Cert.Kernel`, `decide +kernel`), and each remaining `native_decide` names its reason.

**Consequences.** The library claims exactly what is proven; tests show the propositions are obtainable; the compiler is a named part of the runtime trust base. Since `add-trust-manifest` the rule is checked over the whole library by the `trust` CI job ([[decisions#Library code uses the three axioms only]]), not only by the pins.

- motivated_by:: [[constraints#String hash is opaque to the kernel]] {weight: primary}
- changed_by:: [[changes#add-trust-manifest]] {note: "checked over every library declaration by the trust job"}

## N-Triples first, native Turtle later

M2 is a native N-Triples parser and serializer, tested on the W3C `rdf-n-triples` suite; Turtle is a native parser in M7, after the demo; the oxrdfio bridge is dropped.

**Context.** Turtle adds prefixes, base resolution, abbreviations and collections. The handoff's fallback, an FFI bridge to oxrdfio, would add Rust and break the dependency-free core.

**Decision.** Vendor the W3C N-Triples suite under `Tests/data/` and run all positive and negative syntax tests. Round-trip stability means `parse ∘ serialize ∘ parse = parse` as graphs compared by membership, with blank-node labels preserved. M7 uses the `rdf-turtle` suite the same way.

**Consequences.** The critical path to the demo stays short; Turtle reuses the N-Triples terminals. As built (M7), the Turtle parser passes all 313 W3C Turtle tests, resolves relative IRIs by RFC 3986 §5.2, keeps numeric lexical forms as written, and names generated blank nodes `genidN` away from document labels.

- motivated_by:: [[decisions#Dependency-free core package]]

## Recursive-descent N-Triples parser

The N-Triples parser is hand-written recursive descent over a character array, building terms only through the Core smart constructors, with line and column in every error.

**Context.** M2 needs exact conformance to the W3C suite and errors a user can act on, with no dependencies.

**Decision.** A `ReaderT (Array Char) (StateT Nat (Except (Nat × String)))` monad with `partial` loops (no proofs about the parser in v0.x). IRIs must be absolute, and escaped characters IRIREF forbids raw are rejected. Blank-node labels exclude `:` and give trailing dots back to the triple. The W3C suite is vendored with a generated index and runs on every `lake test`. Rejected: `Lean.Parsec` (no positions in errors) and parser-combinator packages (dependencies).

**Consequences.** All 41 positive and 29 negative W3C tests pass. `parse` only ever yields well-formed triples.

- motivated_by:: [[constraints#N-Triples grammar]] {weight: primary}
- motivated_by:: [[constraints#W3C tests reject colons in blank-node labels]]
- motivated_by:: [[decisions#Literals are typed or language-tagged]]

## Canonical N-Triples output

The serializer writes only canonical N-Triples and returns an error instead of output that would not re-parse; `Term.toNTriples` is the shared term syntax for certificates.

**Context.** Round-trip stability (M2) and readable certificates (M5) both need one deterministic term syntax.

**Decision.** `Graph.toNTriples` writes `Graph.toList` order, one ` .`-terminated line per triple, no UCHAR, ECHAR for exactly four characters and no `^^xsd:string`. It fails on non-well-formed triples, non-absolute IRIs, IRIs with forbidden characters, and invalid labels or tags. `Term.toNTriples` writes any term in any position, so generalized triples in certificates use the same syntax.

**Consequences.** Parse, serialize, parse, serialize is a fixed point on the whole W3C corpus.

- motivated_by:: [[constraints#N-Triples grammar]] {weight: primary}
- motivated_by:: [[decisions#Opaque hash-set graph]]

## Graph queries with instance mappings

An entailment query is a graph `h`; its certificate adds a mapping `μ` of `h`'s blank nodes to terms and one derivation per triple of `μ(h)`.

**Context.** The handoff's theorem covers one triple. Real queries are graphs with existential blank nodes, and later SPARQL basic graph patterns need the same shape.

**Decision.** `Derives.sound_graph : (∀ t ∈ h, Derives rdfsRules g (μ.apply t)) → g.RDFSEntails h`, from one extra lemma: `I ⊨ μ(h)` implies `I ⊨ h` with assignment `[I+A] ∘ μ`. Unmapped blank nodes map to themselves, which is still an instance mapping, so the checker needs no coverage check. Finding `μ` is an untrusted join over the closure. The single-triple theorem is the case `h = {t}`.

**Consequences.** The demo answers real queries, and `LeanSPARQL` gets its entry point.

- motivated_by:: [[constraints#Entailed blank nodes are existential]] {weight: primary}

## Specs and typed docs over a design file

Each milestone is an OpenSpec change, requirements and scenarios live in capabilities, and decisions, constraints and simplifications live in `tg.md/`; there is no separate `DESIGN.md`.

**Context.** The handoff asked for `docs/DESIGN.md` and `docs/integration-contract.md`. The repository is already set up for OpenSpec and the tg typed graph, as lean-elpi is.

**Decision.** Changes per milestone (listed in [[changes]]), archived when their acceptance criteria pass, which is also the commit point. Code carries `@tg: implements::`, tests carry `@tg: verifies::`, and `tg trace --gaps` is the acceptance check. Task 0's answers are [[integration-contract]]. Departures from the spec are `Simplification` sections, a type added to `Types/` for this.

**Consequences.** The handoff's conventions (cite the spec, record blockers, do not widen scope silently) become things `tg check` and `tg trace` verify. `docs/DESIGN.md` is a short pointer.

## Dependency-free core package

The repository holds two Lake packages: `leanrdf` at the root with no dependencies, and `leanrdf-elpi` under `elpi/`, which requires `leanrdf` by path and lean-elpi from git at `v0.3.3`.

**Context.** A Lake `require` applies to the whole package; users of the model and checker, and the later layers, do not need Elpi.

**Decision.** The core package holds Core, Parse, Semantics, Entailment and Cert and never imports `Elpi`. The bridge package holds the encoding, generated rules, the driver, the demo and the end-to-end tests. A commented path override in `elpi/lakefile.lean` switches to a sibling lean-elpi checkout for local work. No Batteries: Lean core `Std` suffices.

**Consequences.** "Core has no dependencies" is a property of the build. Test libraries need distinct module names (`Tests`, `BridgeTests`) because Lake resolves modules across packages.

- motivated_by:: [[constraints#Lake requires per package]] {weight: primary}
- motivated_by:: [[constraints#lean-elpi has no dependencies]]
- motivated_by:: [[constraints#Lean toolchain 4.37]]

## Static site from a standard-library generator

The documentation site (home, a fifteen-chapter book, a documentation section, examples, reference, roadmap, blog) is Markdown in `site/content/`, built by `site/build.py` with the Python standard library and published to GitHub Pages by a workflow.

**Context.** The library needs an introduction to RDF semantics in Lean that people can read without a checkout. lean-elpi already uses a small standard-library generator; `docs/` here holds design files, not site output.

**Decision.** Reuse lean-elpi's generator design with a Lean highlighter, write output to the ignored `_site/`, and deploy it with `actions/deploy-pages` on pushes that touch `site/`. The logo is an SVG entailment turnstile whose bars end in graph nodes. Book examples are adapted from the test suite, and demo output is copied from a real run. The book and the documentation are ordered sections with a contents sidebar, built by one `section` function; the documentation is the manual (tools, API per package, formats, testing, contributing) and the book explains the ideas. The German legal pages (Impressum, Datenschutzerklärung, AGB) and an English privacy page are copied from pavlyshyn.me, adapted to this site's links and fonts, linked from every page's footer and served with `lang: de` where German. Snippets on the documentation pages are compiled from `Tests/Guide/`, `SparqlTests/Examples.lean`, `ShaclTests/Examples.lean`, `BridgeTests/CustomRule.lean` and `StatementsTests/Guide.lean`. The Lean of the standalone article `docs/articles/statement-graphs-in-lean.html` (self-contained HTML, meant to be pasted into a blog) is compiled from `StatementsTests/Article.lean`, theorems included. A blog (`site/content/blog/`, one dated post per file, newest first, with an Atom feed at `/blog/atom.xml`) announces each finished change; its Lean snippets quote the library's statements and are not compiled.

**Consequences.** No build dependencies and no committed output. A change to the library's API must be reflected in the book by hand.

- motivated_by:: [[decisions#Dependency-free core package]] {weight: secondary}

## Semantics tested against vacuity

M3 cannot be archived without kernel-checked evidence that the semantics is not vacuous: a model exists, some non-entailments hold, and each rule's entailment has a hand proof.

**Context.** If the transcribed RDFS conditions were unsatisfiable, every entailment would hold and `Derives.sound` would be trivially true. Soundness alone cannot detect it.

**Decision.** `Tests/Semantics/` holds, without `native_decide`: a concrete `RDFSInterp` satisfying a nontrivial graph; at least three `¬ g.RDFSEntails h` with countermodels (`{a subClassOf b} ⊭ {b subClassOf a}`, `{x type C} ⊭ {x type D}`, a domain case that must not fire); and one semantic hand proof per rule. All countermodels come from one canonical small-model construction over the graph's terms, the vocabulary and a token for each `rdf:_n`.

**Consequences.** M3 costs more, and catches the transcription errors that matter most.

- motivated_by:: [[decisions#Layered interpretations with a core]]

## No datasets in v0.x

LeanRDF v0.x has graphs only; datasets return together with N-Quads and named-graph semantics as one change.

**Context.** The handoff made datasets optional in M1 while keeping named-graph semantics out of scope.

**Decision.** No `Dataset` type, no N-Quads.

**Consequences.** No unused surface to keep in sync with parsers and semantics.

## Demo never claims non-entailment

`lake exe leanrdf-demo DATA.nt QUERY.nt [--cert OUT.json] [--datalog OUT.json]` prints the verdict, `μ` and the pruned certificate. A missing derivation means "not derived", never "not entailed".

**Context.** Completeness is not proven in v0.x, so a failed search proves nothing about entailment.

**Decision.** Exit codes: `0` entailed and checked, `1` not derived, `2` certificate rejected (a bug on the untrusted side), `3` input or parse error. The certificate is pruned to nodes reachable from the goals. A small ontology and three queries live in `elpi/examples/`.

**Consequences.** The demo's output is exactly as strong as what is proven. As built, `Demo.verdict` (the checker) is the only source of exit codes `0` and `2`, a failed Elpi run also exits `2`, and the logic lives in `LeanRDF.Demo.run` so tests drive it without processes.

- motivated_by:: [[decisions#Graph queries with instance mappings]]
- motivated_by:: [[decisions#Own certificate format with a Datalog export]]

## LeanRDF is the proof layer for oxilite

LeanRDF does not become a database. oxilite stores, queries and reasons; LeanRDF checks what oxilite claims, and gives SPARQL a semantics and a reference evaluator to test oxilite against.

**Context.** oxilite (github.com/Volland/oxilite) is an Oxigraph-compatible SPARQL store on SQLite with RDFS and OWL-QL rewriting, OWL 2 RL materialization, Datalog and SHACL, and a `why` tool that explains inferences as proof trees. A second store in Lean would duplicate it without making it more trustworthy.

**Decision.** The roadmap after v0.1 (`tg.md/changes.md`, the site's roadmap page) certifies oxilite's answers and explanations, proves a SPARQL evaluator against the algebra semantics and compares oxilite with it, and extends the proven rules to OWL 2 RL and EL and SHACL Core. LeanRDF talks to oxilite only through its command line and MCP tools; no change to oxilite is required.

**Consequences.** "Elpi finds, Lean checks" generalizes to "oxilite finds, Lean checks". Certification proves soundness of answers, never completeness; completeness questions are answered by the proven SPARQL evaluator, not by certificates.

- motivated_by:: [[decisions#Own checker first, LF backend later]]
- motivated_by:: [[decisions#Demo never claims non-entailment]] {weight: secondary}

## Layers as packages in one repository

SPARQL, OWL and SHACL are Lake packages in this repository (`sparql/`, `owl/`, `shacl/`), each requiring the core by path, rather than separate repositories.

**Context.** The layers reuse `Rule`, `Derives`, the certificate checker and the parsers, and building them changes those. Lean packages must share one toolchain.

**Decision.** One repository, one package per layer, one CI. A layer moves to its own repository only when it gets its own contributors or release cadence, or a heavy dependency (Mathlib, an FFI).

**Consequences.** A core change and its users land in one commit. Downstream users still fetch only the packages they require, with `require … from git … / "owl"`.

- motivated_by:: [[constraints#Lake requires per package]] {weight: primary}
- motivated_by:: [[decisions#Dependency-free core package]]

## Dual licence, CI and a tagged release

LeanRDF is licensed `MIT OR Apache-2.0`, built and tested by CI in both packages on every push, and released as `v0.1.0` from a public repository.

**Context.** The site links to the source, downstream lakefiles need a tag to pin, and lean-elpi (Apache-2.0) and oxilite (MIT or Apache-2.0) set the licence norm.

**Decision.** The dual licence of oxilite, `LICENSE-MIT` and `LICENSE-APACHE` at the root and in both lakefiles' metadata. `.github/workflows/ci.yml` runs `leanprover/lean-action` for the root package and for `elpi/`, checks the release contract with `scripts/check_release.py`, then runs the demo. Reservoir eligibility is not a CI gate: it needs a licence GitHub detects as one SPDX identifier and at least two stars, neither of which a build can fix. The repository went public after a scan of the tree and history found no secrets.

**Consequences.** Every later change is checked by CI. A package added under the roadmap needs its own CI job.

- motivated_by:: [[decisions#Dependency-free core package]]
- motivated_by:: [[decisions#Layers as packages in one repository]] {weight: secondary}

## Datasets as sets of quads

`Quad` is a triple with `g : Option Term`, and `Dataset` an opaque set of quads used through `mem_*` lemmas, like `Graph`. Default, named and union graphs are views of it.

**Context.** SPARQL (`GRAPH`, `FROM NAMED`) and oxilite's per-ontology graphs need named graphs, which [[decisions#No datasets in v0.x]] left out.

**Decision.** One hash set of quads, not a map from names to graphs: one lemma set, and N-Quads is quads already. An empty named graph is not represented, since no syntax here produces one. N-Quads shares the N-Triples statement parser, with the graph label allowed only in N-Quads mode. Datasets get no model theory, because RDF 1.1 defines none.

**Consequences.** `Dataset.ofGraph` embeds every graph; entailment remains between graphs.

- supersedes:: [[decisions#No datasets in v0.x]] {since: "add-datasets", reason: "SPARQL and oxilite need named graphs"}
- motivated_by:: [[decisions#LeanRDF is the proof layer for oxilite]]
- motivated_by:: [[decisions#Recursive-descent N-Triples parser]] {weight: secondary}

## TriG on the Turtle statement parser

TriG is parsed by the Turtle parser with a current graph in its state: Turtle statements emit quads into that graph, and TriG adds blocks, `GRAPH` and graph labels around them.

**Context.** TriG §5 reuses Turtle's statements, terms, prefixes and IRI resolution; a second copy would drift.

**Decision.** The parser state holds `graph : Option Term` and `quads`. `directive` is shared; `block` handles `{ … }`, `GRAPH label { … }`, `label { … }`, `[] { … }` and triples in the default graph. Generated blank nodes are renamed over graph names too. `@prefix` and `@base` are lexed as whole tokens, so `@prefix:` is the empty prefix (found by the W3C TriG suite, harmless for Turtle).

**Consequences.** `Turtle.parse` is unchanged in behaviour (its 313 W3C tests still pass) and `TriG.parse` passes the 357 TriG tests.


Since add-rdf12-syntax, reified triples and annotations are expanded by the same statement parser, so their `rdf:reifies` triples land in the graph of the statement that yields them.
- motivated_by:: [[decisions#N-Triples first, native Turtle later]]

## Exact XSD values with proven canonical forms

Integers are `Int`, decimals `Rat`, floats and doubles `Float`, and the lexical forms of the exact types are parsed and printed on character lists so that round trips are theorems.

**Context.** SPARQL `FILTER` and `ORDER BY` and SHACL range constraints compare values, not lexical forms; a comparison that is wrong on integers would make every query result suspect.

**Decision.** `Literal.value?` maps the supported datatypes; `XsdValue.compare?` promotes along integer, decimal, float and double. Proven: `parseInteger_canonical`, `parseDecimal_canonical`, `parseBoolean_canonical`, and `compare_integer_iff`/`compare_decimal_iff` (agreement with the order of `Int` and `Rat`). Floats are tested, not proven; the canonical double is the shortest decimal that reads back to the same float. `dateTime` compares on the UTC timeline with the XSD 1.1 rule for a missing timezone.

**Consequences.** Values live beside the base model theory; see [[simplifications#Three recognized datatypes with abstract values]]. Since [[changes#add-d-entailment]] the semantics uses them too: `Literal.dvalue?` gives values to five recognized datatypes for `XsdInterp`, through the same lexical mappings, and `DateTime.parse_canonical` adds the `dateTime` round trip ([[decisions#Canonical literals as values]]).

- motivated_by:: [[constraints#XSD datatypes]] {weight: primary}
- motivated_by:: [[constraints#SPARQL operator mapping]]
- motivated_by:: [[decisions#LeanRDF is the proof layer for oxilite]] {weight: secondary}
- changed_by:: [[changes#add-d-entailment]] {note: "values used by the semantics"}

## Two ways to certify oxilite's answers

`leanrdf-oxilite` certifies each answer oxilite gives under RDFS reasoning from oxilite's own `why` tree (mode `why`) and from an Elpi certificate (mode `elpi`); an answer is certified when the checker accepts either.

**Context.** oxilite needs no change for either: `oxilite query --reasoning rdfs` gives the answers, and `oxilite mcp` serves `why`, whose trees name OWL 2 RL templates and their premises.

**Decision.** The query is a Turtle pattern whose blank nodes are variables, rendered as `SELECT *`, so no SPARQL parser is needed yet. A `why` step is translated by trying the rules (template names only order the attempts) against every order of its premises with `Cert.checkNode`, so a translated step is one the checker accepts; notes, `absent` nodes and unmatched steps make an answer `untranslated`. Running oxilite (a temporary project and store, one MCP session) is plumbing whose failures exit with 3; recorded outputs (`--record`, `--results`, `--why-dir`) let `lake test` replay oxilite 0.9.1 without it.

**Consequences.** "oxilite finds, Lean checks" holds for RDFS today. A certified answer is proven sound, never complete: oxilite may return fewer answers than RDFS entails.

- motivated_by:: [[decisions#LeanRDF is the proof layer for oxilite]] {weight: primary}
- motivated_by:: [[decisions#Demo never claims non-entailment]]
- motivated_by:: [[decisions#Own certificate format with a Datalog export]] {weight: secondary}

## A proven reference evaluator for SPARQL

`leanrdf-sparql` specifies SPARQL 1.1 by transcribing §18.5 on lists up to permutation, and proves its evaluator equal to it: `evalN_perm` for every pattern, `runQuery_answer` for every query.

**Context.** Answers that depend on absence (`OPTIONAL`, `MINUS`, `NOT EXISTS`) cannot be certified one at a time, so the evaluator itself must be proven to be useful as a reference for oxilite.

**Decision.** Mappings are strictly sorted association lists (equal mappings are equal lists). The BGP specification enumerates assignments over the graph's terms; the evaluator matches triple patterns one at a time, and `bgp_perm` proves them equal as multisets. `EXISTS` uses substitution (§18.6) with fuel, one unit per nesting level, so it stays inside the proof. ORDER BY keys are lexicographic triples in `Nat × Rat × String`, a proven total preorder, so `orderBy_sorted` follows from `List.pairwise_mergeSort`, and a query's answer is any sorted permutation (`Spec.Answer`), since SPARQL leaves ties open. A bind join was dropped: a VALUES row may bind a BGP's blank-node variable, which the semantics projects away but a bind join would constrain.

**Consequences.** Expressions are one function shared by the specification and the evaluator, so they are tested, not proven. The evaluator is a reference for small data, not a production engine.

- motivated_by:: [[decisions#LeanRDF is the proof layer for oxilite]] {weight: primary}
- motivated_by:: [[constraints#SPARQL algebra]]
- motivated_by:: [[decisions#Layers as packages in one repository]] {weight: secondary}

## SPARQL syntax, extensions and the W3C suite

SPARQL 1.1 queries are parsed by a hand-written recursive-descent parser, translated to the algebra by §18.2, run through the proven evaluator, and checked on the W3C query suite with a skip list that names a reason for every skipped test.

**Context.** The proven core needs real queries: the W3C suite and oxilite both speak full SPARQL, with property paths, aggregates and subqueries that the core semantics leaves out.

**Decision.** Paths, grouping with aggregates and subqueries are pattern constructors whose operators are shared by the specification and the evaluator, applied to the evaluator's sub-results on both sides, so `evalN_perm` stays unconditional and says nothing about them. MD5 and the SHA functions are implemented, and RDF/XML data is read with `RdfXml.parse`, so the skip list is empty. A test on the skip list that passes fails the build. `scripts/sparql-diff.sh` runs every evaluation test on oxilite too; the committed `sparql/diff-report.md` lists the differences, and a difference counts as a LeanRDF bug only if oxilite matches the expected result and LeanRDF does not.

**Consequences.** 97 of 97 syntax tests and 267 evaluation tests pass, none skipped. Against oxilite 0.10.0 every one of the 254 evaluation tests is compared: 246 agree, the ten RDF/XML subqueries and two of the four `FROM` tests among them; LeanRDF has no bug; seven oxilite differences (two of them `FROM NAMED` tests, `bindings/graph-from-named-1` and `-3`) and one oxilite parse error are leads for oxilite. Results of a query with ORDER BY are compared as sequences.

- motivated_by:: [[decisions#A proven reference evaluator for SPARQL]] {weight: primary}
- motivated_by:: [[constraints#SPARQL grammar]]
- motivated_by:: [[decisions#LeanRDF is the proof layer for oxilite]]
- changed_by:: [[changes#add-rdf-xml]] {note: "no rdfxml skips; the subqueries are compared"}
- changed_by:: [[changes#complete-sparql-datasets]] {note: "FROM tests compared; every evaluation test compared"}

## SPARQL keywords by the longest match

The SPARQL parser reads a keyword wherever its letters come next, unless a prefixed name or a longer keyword starts there, so `FROMNAMED<g>` is `FROM NAMED <g>`.

**Context.** The parser asked a keyword to end at a word boundary. The weekly differential run on seed 202651 (rq case 1532) found `FROMNAMED` rejected by LeanRDF and read by oxilite. SPARQL 1.1 §19.8 (note 3) reads terminals by the longest match, and §19.3 asks for white space only between terminals that would otherwise be read as one; no terminal is `FROMNAMED`.

**Decision.** `kwAhead` matches the keyword's letters case-insensitively, then yields to a prefixed name (a run of name characters followed by `:`) and to any longer keyword of the SPARQL 1.1 and 1.2 grammars that matches at the same place. Built-in function names are still read as whole words.

**Consequences.** `LIMIT1` and `FROMNAMED` parse; `from:p` is still a prefixed name and `ORDERBY ?s LIMITS 1` is still rejected. The W3C syntax tests still pass.

- motivated_by:: [[constraints#SPARQL grammar]] {weight: primary}
- motivated_by:: [[decisions#SPARQL syntax, extensions and the W3C suite]]
- changed_by:: [[changes#add-differential-testing]] {note: "found by the weekly run of seed 202651"}

## OWL 2 RL as sound rules over a subset of the RDF-Based conditions

`leanrdf-owl` transcribes the OWL 2 RDF-Based Semantics conditions the OWL 2 RL rules need, encodes the fixed-arity OWL 2 RL/RDF rules as `Rule` values, and proves each sound, so `Derives owlRules g t` gives `g.OWLEntails {t}`.

**Context.** oxilite materializes an OWL 2 RL closure, and its `why` trees name OWL 2 RL templates. Certifying them needs rules the checker knows and a semantics they are sound for.

**Decision.** `OWLConds` keeps one field per condition, and where the semantics states an "iff" it keeps only the consequences the rules use: for `rdfs:domain`, `rdfs:range` and `owl:equivalentProperty` these are rule-shaped (a domain extends along `rdfs:subClassOf`; mutual subproperties are equivalent), not the extensional reverse direction. Every field follows from the full semantics, so soundness carries over to full OWL 2 RDF-Based entailment, and a concrete model (`OwlTests/Model.lean`) shows the fields are satisfiable together. The rules are 49 derivation rules plus the OWL axiomatic triples, on top of the 67 RDFS rules (`owlRules`, 127). Rules over `rdf:List` premises and the inconsistency rules are left out. The bridge takes `--profile owl` and certifies oxilite's materialized closure one triple at a time with `--materialized`.

**Consequences.** On the recorded sample, oxilite's answers and 18 of its 31 materialized inferences are certified. The other 13 type a resource as `owl:Thing`, which OWL 2 RL has no rule for (oxilite's `why` names no template), so they are `not derived`.

- motivated_by:: [[decisions#Two ways to certify oxilite's answers]] {weight: primary}
- motivated_by:: [[constraints#OWL 2 RDF-Based Semantics]]
- motivated_by:: [[constraints#OWL 2 RL rules]]
- motivated_by:: [[decisions#Layers as packages in one repository]] {weight: secondary}

## SHACL Core with a validator proven against its semantics

`leanrdf-shacl` states when a focus node conforms to a shape as propositions (`Conforms`), and proves that its validator reports no result exactly then (`results_nil`), so a report's "conforms", which is a claim about absence, is a theorem too.

**Context.** oxilite validates with SHACL through rudof, and nothing checks the reports. A violation can be certified on its own, but "conforms" cannot, so the validator itself has to be proven.

**Decision.** Shapes are a finite tree: references to other shapes hold the shapes, and a recursive shape is a read error, as SHACL §3.4 allows. Paths are an inductive relation `ValueNode`, and the computed value nodes are proven exact (`valueNodes_iff`), with a fixpoint for `*` and `+` paths whose termination is bounded by the terms of the graph. Counts are stated with lists without duplicates. Checks of a single term (datatype, ranges, lengths, patterns, languages, `sh:in`) are functions shared by the semantics and the validator, as SPARQL expressions are. `validate_conforms` and `validate_sound` follow, with only Lean's standard axioms. The W3C suite runs as compiled code in the `lake test` driver, since the interpreter takes about a minute on the self-validating `shacl-shacl` test.

**Consequences.** All 98 W3C SHACL Core tests pass with an empty skip list. On the two recorded samples, oxilite (rudof) and LeanRDF agree on every result's focus node, path and component. Only `"true"^^xsd:boolean` turns a boolean parameter on (`uniqueLang-002`).

- motivated_by:: [[decisions#LeanRDF is the proof layer for oxilite]] {weight: primary}
- motivated_by:: [[constraints#SHACL Core]]
- motivated_by:: [[decisions#A proven reference evaluator for SPARQL]] {weight: secondary}
- motivated_by:: [[decisions#Layers as packages in one repository]] {weight: secondary}

## EL classification by fixed-length lists and certified subsumptions

`owlELRules` adds ten EL completion rules to `owlRules`, over intersection lists of two or three classes and existential restriction nodes, and `leanrdf-classify` certifies each derived subsumption between named classes before printing it.

**Context.** OWL 2 RL cannot classify ontologies built from intersections and existentials, the shape of OWL 2 EL. Their RDF encoding uses `rdf:first`/`rdf:rest` lists, and `Rule` has a fixed number of premises.

**Decision.** `OWLConds` gains the forward direction of the §5.4 condition for `owl:intersectionOf` over sequences (`ListOf`), on resources. Rules match lists of length two or three in full, down to `rdf:nil`, so every list a rule reads is a sequence and the condition applies; a partial-list rule would be unsound. The rules are intersection elimination (each conjunct, both lengths), introduction (both lengths), existential monotonicity, existentials through subproperties, and `owl:Nothing` through existentials. Each is proven sound against `OWLCore`. Classification saturates once with Elpi and certifies each subsumption as its own query; an uncertified one is reported, never printed as part of the hierarchy.

**Consequences.** On the example ontology, all 20 subsumptions and both unsatisfiable classes computed by hand are derived and certified, and `:Mother ⊑ :Parent` needs the EL rules. Intersections of more than three classes, role chains and nominals are out of scope. The OWL model of the non-vacuity tests interprets `owl:intersectionOf` as empty.

- motivated_by:: [[decisions#OWL 2 RL as sound rules over a subset of the RDF-Based conditions]] {weight: primary}
- motivated_by:: [[constraints#OWL 2 EL profile]]
- motivated_by:: [[constraints#OWL 2 RDF-Based Semantics]]
- motivated_by:: [[decisions#Forward-chaining saturation in Elpi]] {weight: secondary}

## Runnable examples with recorded outputs

`examples/` holds one runnable example per command-line tool, and `scripts/examples.sh` compares each run's output and exit code with a recorded copy in `expected/`; CI runs it in the package jobs.

**Context.** The book and documentation quote tool output, and an example that silently drifts from the tools teaches the wrong thing. oxilite is not available in CI.

**Decision.** Every example run writes its output followed by `# exit N` to `examples/<dir>/expected/<name>.txt`; `--update` rewrites them after an intended change. The oxilite example replays outputs recorded by `scripts/examples-record.sh` (`--results`, `--why-dir`, `--inferred`), as the bridge tests do. Lean examples of the library APIs live in the test libraries, so `lake test` compiles them.

**Consequences.** A behaviour change in any tool shows up as a diff in CI. Re-recording after an oxilite upgrade turns a change in oxilite's answers or explanations into a reviewable diff; the first recording already shows a circular `why` explanation.

- motivated_by:: [[decisions#Static site from a standard-library generator]] {weight: primary}
- motivated_by:: [[decisions#Two ways to certify oxilite's answers]]
- motivated_by:: [[constraints#oxilite explanations can be circular]] {weight: secondary}

## Aggregate errors follow §18.5 literally

An error among the values of `SUM`, `AVG`, `MIN`, `MAX` or `GROUP_CONCAT`, including an unbound variable, makes the aggregate an error, and `COUNT` counts the values that are not errors.

**Context.** §18.5 evaluates the aggregate's expression on every solution of the group, and evaluating an unbound variable is an error (§17.2). Oxigraph and oxilite skip unbound values instead, so `AVG(?pages)` over a group where one book has no page count differs between the engines.

**Decision.** Follow the text: `aggregateValue` is shared by the semantics and the evaluator and reads §18.5 literally. The W3C test `agg-err-01` expects this behaviour for a non-numeric value.

**Consequences.** `examples/sparql-library/2-books-per-author.rq` leaves an average unbound where oxilite answers 204; the SPARQL chapter and the documentation explain the difference instead of hiding it.

- motivated_by:: [[constraints#SPARQL algebra]] {weight: primary}
- motivated_by:: [[constraints#SPARQL expressions]]
- motivated_by:: [[decisions#SPARQL syntax, extensions and the W3C suite]] {weight: secondary}

## Triple terms are a recursive Term constructor

`Term` gains `triple (s p o : Term)`, a direct recursive constructor rather than one holding a `Triple`, so `Term` and `Triple` are not mutually inductive and `deriving` keeps working.

**Context.** RDF 1.2 Concepts makes a triple usable as a term. About 34 files in five packages match on `Term` exhaustively.

**Decision.** `inductive Term | iri | bnode | lit | triple (s p o : Term)` with `DecidableEq`, `Hashable`, `Ord` and `Repr` derived. `Triple.toTerm` and `Term.asTriple?` convert. Rejected:
- `triple (t : Triple)`, which brings mutual induction and hand-written instances;
- a separate `Term12`, which means two models, with every proof needed twice;
- a generic `Term α`, which changes every signature.

**Consequences.** Every exhaustive match gains a case in one change. Blank-node renaming and isomorphism recurse into triple terms.

- motivated_by:: [[constraints#RDF 1.2 triples and triple terms]] {weight: primary}
- supersedes:: [[decisions#Generalized triples inside]] {reason: "Triple stays generalized, WellFormed becomes recursive"}
- introduced_by:: [[changes#add-rdf12-core]]

## Strict well-formedness is recursive; Triple stays generalized

`Triple` still allows any term anywhere. `Triple.WellFormed` is the strict RDF 1.2 condition, recursive on the object, and `Basic` separately says "no triple term anywhere".

**Context.** RDF 1.2 allows a triple term only as an object, and its subject must be an IRI or a blank node. Closure under rdfs14 needs triple terms in subject position.

**Decision.** In a well-formed triple, the subject is an IRI or a blank node and the predicate is an IRI. The object is an IRI, a blank node, a literal, or `.triple s p o` with `⟨s, p, o⟩` well formed. Decidable `Term.Basic`, `Triple.Basic`, `Graph.Basic` and `Dataset.Basic` say "no triple term". Parsers build only well-formed triples.

**Consequences.** A well-formed Basic triple is an RDF 1.1 triple, apart from directional literals. One model serves both RDF 1.2 Basic and RDF 1.2 Full conformance.

- motivated_by:: [[constraints#Entailment rules use generalized RDF]] {weight: primary}
- motivated_by:: [[constraints#RDF 1.2 conformance levels]]
- introduced_by:: [[changes#add-rdf12-core]]

## Directional literals are a third Literal constructor

`Literal` gains `dirLang lex tag (dir : Direction)` with `Direction := ltr | rtl`, so each constructor has exactly one datatype: the given IRI, `rdf:langString` or `rdf:dirLangString`.

**Context.** RDF 1.2 adds a base direction to language-tagged strings, with the datatype `rdf:dirLangString`. Tags compare case-insensitively.

**Decision.** `Literal.mk?` rejects `typed _ rdf:dirLangString` as it rejects `typed _ rdf:langString`. Smart constructors lowercase tags. Value-level code reads the tag of `dirLang` like that of `lang`. Rejected:
- an `Option Direction` on `lang`, which changes the arity of every pattern;
- rejecting `--ltr`, which the W3C suites use.

**Consequences.** No well-formedness hypothesis travels with literals. `"a"@EN--ltr` and `"a"@en--ltr` are one term.

- motivated_by:: [[constraints#Directional language-tagged strings]] {weight: primary}
- supersedes:: [[decisions#Literals are typed or language-tagged]]
- introduced_by:: [[changes#add-rdf12-core]]

## IT is part of SimpleInterp from the first change

Simple interpretations gain an injective `IT` on `IR × IP × IR` into `IR`. A triple term denotes `IT` of its components only when they denote inside that domain, and has no referent otherwise.

**Context.** `denote` must be total over the new `Term`. Leaving triple terms without a referent would make every graph that holds one unsatisfiable, so it would entail everything.

**Decision.** `IT : Dom → Dom → Dom → Dom`, with injectivity and `IT_IR` on the domain. `denote` returns `some (IT x y z)` when the components denote `x`, `y`, `z` with `IR x ∧ IP y ∧ IR z`, decided classically, and `none` otherwise. `IL` on `dirLang` literals stays unconstrained until [[changes#add-rdf12-semantics]].

**Consequences.** Existing soundness theorems keep their statements. `denote` is noncomputable, which [[decisions#Axiom-clean library]] allows. rdfs14 can be proven sound later, because every denoted triple term lies in the image of `IT` on its domain.

```mermaid
flowchart LR
  tt["&lt;&lt;( s p o )&gt;&gt;"] --> ds{"denote s, p, o"}
  ds -- "x ∈ IR, y ∈ IP, z ∈ IR" --> it["some (IT x y z) ∈ IR"]
  ds -- "a component undefined<br/>or outside the domain" --> none["none: a triple using it is false"]
```

- motivated_by:: [[constraints#Triple-term denotation]] {weight: primary}
- amends:: [[decisions#Single-carrier interpretations]] {note: "adds IT on the single carrier"}
- introduced_by:: [[changes#add-rdf12-core]]

## Small models become free triple-term extensions

The vacuity models need an injective `IT`, which no finite carrier has once `IR` has two elements; their carrier is `Term`, already free under `Term.triple`, so `IT := Term.triple`.

**Context.** The design planned a new `Free D := base d | tt x y z` carrier. The small-model family in `Tests/Semantics/SmallModel.lean` turned out to use `Term` itself as its carrier, with every IRI and literal denoting itself.

**Decision.** `IT` is `Term.triple`: injective by constructor injectivity, total, and every element is a resource, so `IT_wt` is trivial. No new carrier type. Rejected: the planned `Free D`, which would have duplicated what `Term` already is.

**Consequences.** Every existing countermodel survives unchanged, and the same family gives the countermodel for "a triple term is not asserted" (`Tests/Semantics/TripleTerms.lean`).

- motivated_by:: [[constraints#Triple-term denotation]] {weight: primary}
- amends:: [[decisions#Small-model family for vacuity]] {since: "add-rdf12-core", note: "IT is Term.triple on the Term carrier"}
- introduced_by:: [[changes#add-rdf12-core]]

## N-Triples and N-Quads 1.2 move with the core

The N-Triples and N-Quads parsers and the canonical serializer move to RDF 1.2 in the core change, because certificates, bridges and fixtures all exchange terms in N-Triples.

**Context.** [[decisions#Canonical N-Triples output]] makes N-Triples the shared term syntax, and opaque pass-through needs it to carry triple terms. The W3C RDF 1.2 suites showed three things the plan missed: the grammar is token-based, base directions are lowercase only, and canonical form escapes control characters.

**Decision.**
- The parser gains `tripleTerm` objects (never subjects), `LANG_DIR` with a lowercase `ltr`/`rtl` direction and subtags of at most eight characters, white space between a string and `@` or `^^`, and a case-sensitive `VERSION` directive, read and ignored. Certificates read terms with a generalized term parser, so a triple term may hold any term there.
- The serializer writes canonical 1.2: lowercase `LANG_DIR`, single spaces inside `<<( … )>>`, no `VERSION`, `ECHAR` for `"`, `\`, BACKSPACE, TAB, LF, FORM FEED and CR, and uppercase `\uXXXX` for the other control characters, U+007F, U+FFFE and U+FFFF.

**Consequences.** A string with TAB or another control character is written differently from RDF 1.1 (`\t` rather than a raw TAB); everything else is byte-identical, and the RDF 1.1 round-trip tests pass unchanged. The W3C RDF 1.2 `rdf-n-triples` and `rdf-n-quads` syntax and canonicalization suites pass in full.

- motivated_by:: [[constraints#RDF 1.2 N-Triples grammar]] {weight: primary}
- motivated_by:: [[constraints#RDF 1.2 N-Quads grammar]]
- amends:: [[decisions#Canonical N-Triples output]] {since: "add-rdf12-core", note: "canonical 1.2 forms and escapes"}
- amends:: [[decisions#Recursive-descent N-Triples parser]] {since: "add-rdf12-core", note: "tripleTerm, LANG_DIR, VERSION"}
- introduced_by:: [[changes#add-rdf12-core]]

## Opaque pass-through downstream

Every downstream package accepts triple terms and directional literals with the least behaviour their specs define, and adds no RDF 1.2 features.

**Context.** The interview deferred SPARQL 1.2 and wanted nothing to break on RDF 1.2 input.

**Decision.**
- Elpi encodes `rdf.tt` and `rdf.dirlang`, and certificates use N-Triples 1.2.
- SPARQL binds triple terms and compares them by equality. `isIRI`, `isBlank` and `isLiteral` are false on them. Results use the RDF 1.2 result forms.
- SHACL gives them no node kind.
- OWL rules bind them like any term.
- The oxilite bridge reads `triple` bindings.

Rejected: rejecting non-Basic input at package boundaries, and a full SPARQL 1.2 upgrade now.

**Consequences.** Downstream proofs gain a case and keep their statements. RDF 1.2 features above the data model come in later changes.

```mermaid
flowchart LR
  T["Term.triple / Literal.dirLang"] --> NT["N-Triples 1.2"]
  NT --> CJ["certificates JSON"]
  T --> EL["elpi: rdf.tt, rdf.dirlang"]
  NT --> SP["sparql: bind, compare, results"]
  T --> SH["shacl: no node kind"]
  T --> OW["owl: rules bind any term"]
  NT --> OX["oxilite: triple bindings"]
```

- motivated_by:: [[constraints#RDF 1.2 conformance levels]] {weight: primary}
- amends:: [[decisions#Hand-written Elpi term encoding]] {note: "rdf.tt and rdf.dirlang"}
- introduced_by:: [[changes#add-rdf12-core]]

## Reification as sugar in the statement parser

Reified triples and annotations are expanded while parsing, into `rdf:reifies` triples in the current graph. No reified-triple node exists in any data structure.

**Context.** RDF 1.2 Turtle §7.3 is written as one-pass rules over `curReifier`. The Turtle parser already emits triples as it reads, and TriG shares it.

**Decision.**
- `reifiedTriple` is an alternative of `object` and of the subject of `triples`. It emits `r rdf:reifies <<( s p o )>>` with `r` the given reifier or a fresh blank node, and returns `r`.
- `objectList` parses an annotation after each object: one reifying triple per reifier, and a fresh reifier for a block without one.
- Only annotated triples are asserted.

**Consequences.** Nesting needs no extra code, and TriG gets reification for free. Statement graphs read reifiers from plain graphs.

```mermaid
flowchart TD
  rt["&lt;&lt; s p o ~ r &gt;&gt;"] --> q{"reifier given?"}
  q -- "~ iri / ~ bnode" --> r1["r"]
  q -- "absent or bare ~" --> r2["fresh _:genidN"]
  r1 & r2 --> y["emit r rdf:reifies &lt;&lt;( s p o )&gt;&gt;<br/>s p o not asserted"]
  ann["s p o ~ r {| q v |}"] --> a1["emit s p o (asserted)"]
  ann --> a2["emit r rdf:reifies &lt;&lt;( s p o )&gt;&gt;"]
  ann --> a3["emit r q v"]
```

- motivated_by:: [[constraints#Turtle 1.2 reification mapping]] {weight: primary}
- motivated_by:: [[decisions#TriG on the Turtle statement parser]] {weight: secondary}
- introduced_by:: [[changes#add-rdf12-syntax]]

## Triple terms parsed by restricted productions

`tripleTerm` is its own production with `ttSubject` and `ttObject`, not a call to `object`, so collections, property lists and reified triples inside a triple term are syntax errors by construction.

**Context.** The grammar restricts triple-term components more than ordinary objects. `object` emits triples for collections, which would then have to be withdrawn.

**Decision.** `<<(` is one token, matched before `<<` and `<`. Every triple term the parser builds is strictly well formed. Rejected: parsing with `object` and checking afterwards, which gives worse error positions.

**Consequences.** Negative syntax tests fail at the right column, and no well-formedness check runs after parsing.

- motivated_by:: [[constraints#Turtle 1.2 grammar]] {weight: primary}
- introduced_by:: [[changes#add-rdf12-syntax]]

## Version announcements are hints

`@version "…" .` and `VERSION "…"` are parsed and their label discarded. A `1.2-basic` document with triple terms still parses.

**Context.** RDF 1.2 Turtle §2.4 calls the version label a hint. The core change chose one RDF 1.2 model with a `Basic` predicate, not parser modes.

**Decision.** No mode switch, and no rejection of unknown labels. If a W3C negative test requires otherwise, the test wins and this decision is amended.

**Consequences.** One parser for every document. Basic conformance is a property of the result, decided by `Graph.Basic`. This holds for Turtle and TriG; RDF/XML gates two RDF 1.2 productions on the announcement ([[decisions#The version announcement gates RDF 1.2 in RDF/XML]]).

- motivated_by:: [[constraints#Turtle 1.2 grammar]] {weight: primary}
- motivated_by:: [[constraints#RDF 1.2 conformance levels]]
- introduced_by:: [[changes#add-rdf12-syntax]]
- changed_by:: [[changes#add-rdf-xml]] {note: "now for Turtle and TriG only"}

## Generated reifiers share the genid scheme

Fresh reifiers come from the existing fresh-node generator and are renamed with every other generated node. The label scan and the renaming recurse into triple terms.

**Context.** The Turtle parser already generates NUL-prefixed blank nodes and renames them to `genidN`, avoiding document labels.

**Decision.** There is no second counter or prefix. A `_:genid1` inside `<<( … )>>` counts as a document label and is avoided.

**Consequences.** There is one collision-free scheme. Evaluation tests compare up to isomorphism, which now maps blank nodes inside triple terms.

- motivated_by:: [[decisions#TriG on the Turtle statement parser]] {weight: secondary}
- introduced_by:: [[changes#add-rdf12-syntax]]

## RDF 1.2 suites beside the RDF 1.1 suites

The W3C RDF 1.2 Turtle and TriG suites are vendored at one pinned commit next to the RDF 1.1 copies, without following their `mf:include` of the 1.1 tree.

**Context.** The RDF 1.2 manifests include the RDF 1.1 suites, and the existing 1.1 requirements cite their own paths and counts.

**Decision.** `Tests/data/rdf12-turtle/` and `Tests/data/rdf12-trig/` hold the `syntax` and `eval` sub-manifests. `scripts/w3c-index.py` learns sub-manifests.

**Consequences.** The 1.1 suites and their requirements stay untouched, and the 1.2 suites add their own counts.

- motivated_by:: [[constraints#Turtle 1.2 grammar]]
- motivated_by:: [[constraints#TriG 1.2 grammar]]
- introduced_by:: [[changes#add-rdf12-syntax]]

## Three recognized datatypes with abstract values

D-interpretations recognize `rdf:dirLangString` through an injective abstract field `dirLangVal`, beside `strVal` and `langVal`.

**Context.** RDF 1.2 Semantics §8 says `rdf:dirLangString` MUST be recognized. A directional literal denotes the triple of its lexical form, lowercased tag and base direction.

**Decision.** `IL_dirLang : IL (.dirLang s t d) = some (dirLangVal s t.toLower d)`. The RDF and RDFS conditions gain one field each for the new class. `datatypes` and `datatypeAxioms` include it. Rejected: reusing `langVal` with an optional direction, which would blur two value spaces.

**Consequences.** D grows to three datatypes, and the simplification on abstract values is renamed to match.

```mermaid
flowchart TB
  S["SimpleInterp + IT"] --> D["DInterp<br/>strVal · langVal · dirLangVal"]
  D --> R["RDFConditions<br/>+ dirLangString_class, rdf:reifies axiom"]
  R --> RS["RDFSConditions<br/>+ dirLangString_ext, proposition, new axioms"]
  RS -- "IsRDFS.toCore" --> C["RDFSCore"]
  R -- "IsRDF.toRDFCore" --> RC["RDFCore"]
```

- motivated_by:: [[constraints#RDF 1.2 RDF interpretations]] {weight: primary}
- amends:: [[decisions#Layered interpretations with a core]]
- introduced_by:: [[changes#add-rdf12-semantics]]

## Propositions are the image of IT on its domain

The RDFS proposition condition is transcribed one way, as its table row states it: every `IT x y z` with `IR x`, `IP y`, `IR z` is in `ICEXT(I(rdfs:Proposition))`.

**Context.** §9's prose calls the class "exactly the set of propositions", but its condition is one-way. Quantifying over all of `IT`'s image would narrow the class of interpretations.

**Decision.** `RDFSConditions.proposition` and `RDFSCore.proposition` over the domain. Rule soundness relies on `denote` giving triple terms referents only on that domain ([[decisions#IT is part of SimpleInterp from the first change]]).

**Consequences.** Every denoted triple term is a proposition in every RDFS interpretation. That is exactly what rdfs14 needs, without strengthening the entailment relation beyond the spec's.

- motivated_by:: [[constraints#RDF 1.2 RDFS conditions]] {weight: primary}
- motivated_by:: [[constraints#Triple-term denotation]] {weight: primary}
- amends:: [[decisions#Readings of the condition tables]]
- introduced_by:: [[changes#add-rdf12-semantics]]

## Triple-term patterns in rules

`Pat` gains `triple (s p o : Pat)`, so a rule can match inside a triple term and build one in its head. The checker's matching lemma and the Elpi clause generator follow.

**Context.** rdfs14 types triple terms, including nested ones. A guard can test that a value is a triple term but cannot name its components.

**Decision.** `matchPat` matches only `Term.triple` against `Pat.triple` and recurses into it. `match p t = some σ → σ.apply p = t` extends by induction. Codegen writes Elpi triple-term terms with variables. Rejected: a `tripleTerm` guard, and a special rule kind for rdfs14.

**Consequences.** One format and one checker path. The format stays Horn and range-restricted.

- motivated_by:: [[constraints#Entailment rules use generalized RDF]] {weight: primary}
- amends:: [[decisions#Horn rules matched by the checker]]
- amends:: [[decisions#Rules generated from Lean]]
- introduced_by:: [[changes#add-rdf12-semantics]]

## rdfs14 as generalized Horn rules plus graph queries

rdfs14 and rdfs14a become generalized rules that type a triple term itself as `rdfs:Proposition`. The spec's blank-node forms follow as graph queries with an instance mapping, as rdfD1 follows from GrdfD1.

**Context.** rdfs14 replaces a triple term by a fresh blank node, and the rule format has no existential heads.

**Decision.**
- `Grdfs14-s`, `Grdfs14-p` and `Grdfs14-o` type a top-level triple term.
- `Grdfs14-in-s`, `Grdfs14-in-p` and `Grdfs14-in-o` type a triple term inside a proposition.
- `rdfs14a` is the ground `<<( rdf:type rdf:type rdf:Property )>> rdf:type rdfs:Proposition`.

Rejected: existential heads, and leaving rdfs14 out.

**Consequences.** Heads reuse body subterms, so saturation stays finite. The W3C tests on propositions are certified.

```mermaid
flowchart LR
  G["ex:r rdf:reifies &lt;&lt;( a p b )&gt;&gt;"] -- "Grdfs14-o" --> P["&lt;&lt;( a p b )&gt;&gt; rdf:type rdfs:Proposition"]
  Q["query: _:n rdf:type rdfs:Proposition .<br/>ex:r rdf:reifies _:n ."] -- "μ: _:n ↦ &lt;&lt;( a p b )&gt;&gt;" --> I["μ(query) derivable"]
  P --> I
  G --> I
  I -- "Derives.sound_graph" --> E["RDFS entailment (rdfs14)"]
```

- motivated_by:: [[constraints#RDF 1.2 entailment patterns]] {weight: primary}
- motivated_by:: [[constraints#Entailed blank nodes are existential]]
- amends:: [[decisions#Graph queries with instance mappings]]
- introduced_by:: [[changes#add-rdf12-semantics]]

## Regime rule sets for simple and RDF entailment

`simpleRules` (no rules) and `rdfRules` (rdfD2, GrdfD1 for D, the RDF axioms) get their own soundness theorems, so positive tests of those regimes are proven at their own strength.

**Context.** Certifying a simple or RDF positive test with `rdfsRules` proves only RDFS entailment, which is weaker than the test's claim.

**Decision.** `Derives.sound_graph_simple` from the interpolation lemma. `Derives.sound_graph_rdf` from a new `RDFCore` derived from `IsRDF`. Checker corollaries `checkQuery_sound_simple` and `checkQuery_sound_rdf`.

**Consequences.** The certificate format is unchanged; only the rule list chosen per regime differs.

- motivated_by:: [[constraints#RDF 1.2 semantics test suite]] {weight: primary}
- amends:: [[decisions#Layered interpretations with a core]]
- introduced_by:: [[changes#add-rdf12-semantics]]

## The W3C semantics suite in the bridge package

The W3C RDF 1.2 `rdf-semantics` suite runs in `leanrdf-elpi`: a positive test passes on an accepted certificate under its regime, and a negative test passes as "not derived".

**Context.** No semantics suite runs today. Saturation needs Elpi, and completeness is not proven.

**Decision.**
- For each test, the runner parses with Turtle 1.2, picks the rule list by `mf:entailmentRegime`, saturates, certifies the result graph as a query and checks the certificate.
- Negative tests about triple terms also get kernel countermodels.
- An expected-not-run file lists `RDFS-Plus` tests and tests that need datatypes outside D, each with its reason.

**Consequences.** Every reported pass is as strong as what is proven. "Not derived" is never reported as "not entailed".

```mermaid
flowchart LR
  M["manifest entry"] --> R{"regime"}
  R -- simple --> S0["simpleRules"]
  R -- RDF --> S1["rdfRules"]
  R -- RDFS --> S2["rdfsRules"]
  R -- RDFS-Plus --> X["expected-not-run"]
  S0 & S1 & S2 --> SAT["Elpi saturate"] --> C["certify + check"]
  C -- "positive, accepted" --> PASS["entailment proven"]
  C -- "negative, no certificate" --> ND["not derived<br/>(+ countermodel if listed)"]
```

- motivated_by:: [[constraints#RDF 1.2 semantics test suite]] {weight: primary}
- motivated_by:: [[decisions#Elpi finds, Lean checks]]
- motivated_by:: [[decisions#Demo never claims non-entailment]]
- introduced_by:: [[changes#add-rdf12-semantics]]

## Vacuity with propositions

The small-model family makes `rdfs:Proposition` a universal class and gives `rdf:dirLangString` an exact extension. It adds a model with a reifier, the non-assertion countermodel and hand proofs of rdfs14.

**Context.** New conditions could make the RDFS semantics unsatisfiable, so that every entailment would hold vacuously.

**Decision.** Kernel proofs in `Tests/Semantics/`, without `native_decide`, over the free triple-term extension.

**Consequences.** The RDF 1.2 conditions are shown satisfiable and non-trivial before v0.2.0 ships.

- amends:: [[decisions#Small-model family for vacuity]]
- amends:: [[decisions#Semantics tested against vacuity]]
- introduced_by:: [[changes#add-rdf12-semantics]]

## Bitemporal records with eid references

A statement graph is a finite map from eids to records `(eid, s, p, o, txAdded, txRetracted?, validFrom?, validTo?)`. The subject and object are a term or another record's eid.

**Context.** tiramemsu stores exactly these rows, and the paper's history theorems need the transaction order. The interview chose bitemporal records over an atemporal model.

**Decision.** `Node := term (t : Term) | eid (e : Nat)` matches the paper's `Node T E`. Transaction time is `Nat`, since only its order matters. Valid time is `Int` epoch milliseconds, as tiramemsu stores it. Other metadata, such as provenance or confidence, is ordinary records about an eid. Rejected: an atemporal model, and a generic `meta : M` parameter.

**Consequences.** The vendored theorems instantiate by substitution. The `tm:` export and the history theorems live in LeanRDF.

- motivated_by:: [[constraints#tiramemsu record model]] {weight: primary}
- introduced_by:: [[changes#add-statement-graphs]]

## Assertion is derived from a view

A record has no stored `asserted` flag. It is live in a view (`now`, `asOf t` or `history`, with an optional valid-time point), and the export asserts exactly the live records.

**Context.** The interview first chose a per-statement flag. With two clocks, a stored flag could disagree with them, and tiramemsu has no such state.

**Decision.**
- `now`: not retracted.
- `asOf t`: `txAdded ≤ t` and not `txRetracted ≤ t`.
- `history`: always live.
- A valid-time point is checked against `[validFrom, validTo)`.

**Consequences.** One statement graph has one export per view, and all of them decode to the same records.

- motivated_by:: [[constraints#tiramemsu record model]] {weight: primary}
- introduced_by:: [[changes#add-statement-graphs]]

## Reifier export is primary

Each record exports as `stmt:e rdf:reifies <<( s' p o' )>>`, its `tm:` clock triples, and its base triple when live, with eid references replaced by `stmt:` IRIs. That is strict RDF 1.2, with no closure or acyclicity needed.

**Context.** Strict RDF 1.2 forbids triple terms in subject position, including inside a triple term. The paper's quoting map nests a referenced statement there.

**Decision.** References are names, so dangling references and cycles export as plain IRIs. Two records with equal content give two reifiers of one triple term. In Turtle 1.2 a reference reads `<< << :FRA :route :LHR ~ stmt:1 >> :distance 655 ~ stmt:2 >>`. Rejected: quoting as the primary export, and reifiers without a quoting view.

**Consequences.** Every well-formed statement graph exports, including snapshots and replays. The paper's theorems stay reachable through the quoting view.

```mermaid
flowchart LR
  subgraph SG["statement graph"]
    e1["e1: (:FRA, :route, :LHR) · tx 1"]
    e2["e2: (eid 1, :distance, 655) · tx 2"]
    e2 -- subject --> e1
  end
  subgraph RDF["RDF 1.2 (view now)"]
    r1["stmt:1 rdf:reifies &lt;&lt;( :FRA :route :LHR )&gt;&gt;"]
    r2["stmt:2 rdf:reifies &lt;&lt;( stmt:1 :distance 655 )&gt;&gt;"]
    t["stmt:1 tm:txAdded 1 · stmt:2 tm:txAdded 2"]
    a1[":FRA :route :LHR"]
    a2["stmt:1 :distance 655"]
  end
  e1 ==> r1
  e1 ==> a1
  e2 ==> r2
  e2 ==> a2
  e1 & e2 ==> t
```

- motivated_by:: [[constraints#RDF 1.2 triples and triple terms]] {weight: primary}
- motivated_by:: [[constraints#Statement Graph definition]]
- introduced_by:: [[changes#add-statement-graphs]]

## Exact decoder and the reserved names

`decode v` accepts exactly the exports of well-formed statement graphs under `v`, and both round-trip directions are theorems. `WellFormed` keeps the export's own names out of user content.

**Context.** Without reserved names, a user IRI `urn:tiramemsu:stmt:5` would read as eid 5, and a record `(eid 1, tm:txAdded, 7)` would collide with eid 1's clock.

**Decision.**
- `WellFormed` forbids `stmt:` IRIs anywhere in content, inside triple terms included.
- It forbids `rdf:reifies` and the four time predicates as record predicates, and self-reference.
- It enforces strict RDF 1.2 positions.
- The theorems are `decode_toRDF : decode v (sg.toRDF v) = .ok sg` and `toRDF_decode`: `decode v g = .ok sg` gives `sg.WellFormed` and `sg.toRDF v = g`.

Rejected: time triples in a named graph, escaping clashing IRIs, and a lenient decoder.

**Consequences.** The certify bridge for tiramemsu can check an export by decoding it. Arbitrary RDF 1.2 import is a separate, later function.

```mermaid
flowchart LR
  sg["sg (WellFormed)"] -- "toRDF v" --> g["RDF graph"]
  g -- "decode v" --> r{"result"}
  r -- ".ok sg'" --> eq["sg' = sg and toRDF v sg' = g"]
  r -- ".error e" --> err["located error:<br/>missing clock, extra triple,<br/>two reifies, reserved name"]
```

- motivated_by:: [[constraints#tiramemsu record model]] {weight: primary}
- introduced_by:: [[changes#add-statement-graphs]]

## Admit tiramemsu's sets

The statement-graph type admits dangling references and reference cycles, and forbids only self-reference. Closed and acyclic are preconditions only of the Statement Graph and quoting theorems.

**Context.** tiramemsu snapshots can dangle, and correction replays can cycle. A subtype of closed, acyclic graphs could not represent them.

**Decision.** One type covers every tiramemsu state. `isClosed`, `isAcyclic` and `kernel` explain what a state lacks. Rejected: closed and acyclic by type, and closed with cycles allowed.

**Consequences.** The reifier export and the decoder are total. `leanrdf-sg check` reports dangling references and cycles as warnings, not errors.

- motivated_by:: [[constraints#tiramemsu record model]] {weight: primary}
- motivated_by:: [[constraints#Statement Graph definition]]
- introduced_by:: [[changes#add-statement-graphs]]

## Vendored abstract proofs, concrete layer on top

The paper's abstract Lean (Kernel, Export, History, Quoting; about 1.4k lines, core only) is vendored into `statements/` with its DOI and source commit. It is ported to Lean 4.35 and instantiated with `T := Term`, `E := Nat`, `L := Term`.

**Context.** The paper proves `direct_export_iff`, `K_greatest`, `history_closed` and `bgp_view` over abstract types on Lean 4.34.1.

**Decision.** `Abstract/` keeps the paper's names and statements. The concrete layer maps `QT Term` into `Term.triple`. The history theorems are proven again on records, with transactions by `txAdded` in place of the paper's insert batches. Rejected: a Lake git dependency on the tiramemsu subdirectory, re-proving concretely, and a shared third repository.

**Consequences.** Neither build depends on the other repository. Drift is visible through the recorded commit.

- motivated_by:: [[constraints#Statement Graph definition]] {weight: primary}
- motivated_by:: [[constraints#Lean toolchain 4.37]]
- introduced_by:: [[changes#add-statement-graphs]]

## Clocks are integer literals

All four clocks are exported as `xsd:integer` literals: transaction numbers as they are, and valid times as epoch milliseconds rather than `xsd:dateTime`.

**Context.** The interview chose `xsd:dateTime` for valid time. The exact decoder then needs a proven round trip between epoch milliseconds and the proleptic Gregorian calendar. `omega` cannot prove Hinnant's civil-from-days inverse directly, and a case analysis was slow and still incomplete.

**Decision.** Integer literals, whose round trip is `parseInteger_canonical`, already proven in the core. Chosen by the user on 2026-10-31 over proving the calendar (open-ended) and over a tested-only date codec (the decoder theorems would rest on an unproven lemma).

**Consequences.** Both decoder theorems are proven with no hypothesis about dates. Readers that want dates convert the milliseconds. The names of the two valid-time predicates changed in v0.3.1; see [[decisions#Valid time under its own names]].

- motivated_by:: [[constraints#tiramemsu record model]]
- introduced_by:: [[changes#add-statement-graphs]]
- changed_by:: [[changes#align-sg-with-tiramemsu]]

## Valid time under its own names

Valid time is exported as `tm:validFromMs` and `tm:validToMs`, not `tm:validFrom` and `tm:validTo`.

**Context.** In tiramemsu's SPARQL and Cypher, `tm:validFrom` and `tm:validTo` are virtual predicates whose values are `xsd:dateTime`. v0.3.0 used the same IRIs for `xsd:integer` milliseconds, so one IRI had two datatypes. This came to light when tiramemsu implemented the export.

**Decision.** Rename the export's two predicates, and reserve the new names in `WellFormed`. The user chose this on 2026-10-31, over keeping the integer meaning on `tm:validFrom` and over proving a calendar codec so that the export could use `xsd:dateTime`. The transaction predicates already agreed and are unchanged.

**Consequences.** No IRI means two things across the two systems. This is a format change in a patch release, recorded in the v0.3.1 notes. No proof changed beyond the names.

- motivated_by:: [[decisions#Clocks are integer literals]] {note: "keeps its integers, renames two predicates"}
- motivated_by:: [[constraints#tiramemsu record model]]
- introduced_by:: [[changes#align-sg-with-tiramemsu]]

## Executable kernel proven against K

`kernel` is a Kahn-style peel with `mem_kernel_iff : e ∈ kernel sg ↔ K e`. `isClosed` and `isAcyclic` are decided by the same machinery and proven equal to the paper's `Closed` and `Acyclic`.

**Context.** The paper computes the export kernel in linear time but defines it as a relation.

**Decision.** Start from no records and add, round by round, every record whose references are all in, for at most one round per record plus one; `peel_stops` shows the last round adds nothing. `leanrdf-sg kernel` reports each dropped record as dangling, on a reference cycle, or depending on a dropped record. The linear-time bound is not mechanized.

**Consequences.** `leanrdf-sg kernel` and the quoting view run on proven code. The exhaustive check compares it with brute force on all 406,901 graphs of at most four records over its alphabet.

- motivated_by:: [[constraints#Statement Graph definition]]
- introduced_by:: [[changes#add-statement-graphs]]

## A separate package with a CLI

Statement graphs live in `statements/` (`leanrdf-statements`), requiring only the core. It provides the library, tests and `leanrdf-sg check|export|decode|kernel|quote` over JSON-lines records.

**Context.** The package carries tiramemsu's `tm:` and `stmt:` IRIs, views and bitemporal records, which do not belong in the dependency-free core.

**Decision.** The core gains nothing. The `tm:` IRIs never enter `LeanRDF.Vocab`. Records are read as JSON lines whose terms use N-Triples 1.2 syntax.

**Consequences.** Users of the core never build statement graphs. v0.3.0 adds the package to CI and the release.

```mermaid
flowchart LR
  tm[("tiramemsu store<br/>records + clocks")] -- "JSONL rows" --> sg["StatementGraph<br/>WellFormed"]
  sg -- "toRDF v" --> rdf["RDF 1.2 graph<br/>reifiers + tm: clocks<br/>+ live base triples"]
  rdf -- "decode v" --> sg
  sg -- "kernel" --> k["greatest closed,<br/>acyclic subset"]
  k -- "quote" --> q["generalized RDF 1.2<br/>(paper's QT)"]
  k -. "direct_export_iff" .-> gfs["GFS Statement Graph"]
```


- motivated_by:: [[decisions#Layers as packages in one repository]] {weight: primary}
- motivated_by:: [[decisions#Dependency-free core package]]
- introduced_by:: [[changes#add-statement-graphs]]

## LeanRDF's export is the reference format

LeanRDF's `toRDF` (the export; `export` is a Lean keyword) defines the RDF 1.2 form of a tiramemsu store. tiramemsu follows it with `tm export --format sg-nt12`, and LeanRDF checks tiramemsu's recorded exports byte for byte.

**Context.** Before v0.3.1, `tm export` wrote only live, flat statements: no reifiers, no `stmt:` names and no clocks.

**Decision.** The spec in `openspec/specs/statement-graphs` is the contract. tiramemsu copies LeanRDF's triple order and string escapes. `scripts/statements-tm-record.sh` records the outputs of tiramemsu's export tests into `statements/StatementsTests/data/tm/`. `lake test` decodes each one in its view and requires the re-export to equal it byte for byte.

**Consequences.** The Rust exporter and the Lean definition are checked against each other on every build, with no Rust toolchain in LeanRDF's CI. tiramemsu's route export equals the hand-written golden. LeanRDF plays the same role towards tiramemsu as towards oxilite.

- motivated_by:: [[decisions#LeanRDF is the proof layer for oxilite]] {note: "same role towards tiramemsu"}
- introduced_by:: [[changes#add-statement-graphs]]

## A checker package without the search

`leanrdf-check` is a package in `check/` that requires the core and `leanrdf-owl` and not lean-elpi. Its executable checks certificates and never searches.

**Context.** Certificates are meant to travel between agents. The one that receives a certificate needs the checker, not the search, and should not have to build or trust lean-elpi.

**Decision.** A seventh package. The core cannot hold the tool, because the OWL rules live in `leanrdf-owl`. `elpi/` cannot hold it either, because that would put lean-elpi into the trusted tool's build.

**Consequences.** The program an auditor installs contains the checker, the parsers and the semantics. CI builds and tests it in its own job, and the release contract lists its lakefile.

- motivated_by:: [[decisions#Elpi finds, Lean checks]] {weight: primary}
- motivated_by:: [[decisions#Layers as packages in one repository]]
- introduced_by:: [[changes#add-certificate-check]]

## Regimes as a closed inductive with a soundness theorem

`Regime` is `simple | rdf | rdfs | owl | el`. Each regime has its rule list, its entailment proposition and the name of its theorem. `checkRegime_sound` is one theorem over all five.

**Context.** The checker is generic in its rule list. Reporting only "derivable under these rules" would leave the reader to work out which entailment that is.

**Decision.** `checkRegime` dispatches to `checkQuery` with the regime's rules, and for `simple` it also decides that the query is well-formed. `checkRegime_sound` is a case split over `checkQuery_sound_simple`, `checkQuery_sound_rdf`, `checkQuery_sound`, `Derives.owl_sound_graph` and `Derives.el_sound_graph`. It is axiom-clean.

**Consequences.** Every verdict names the entailment and the theorem. A certificate is checked only under the regime asked for, so an RDFS certificate under `simple` is rejected for its unknown rules.

- motivated_by:: [[decisions#Layered interpretations with a core]]
- introduced_by:: [[changes#add-certificate-check]]

## One verdict vocabulary for every tool

The JSON `verdict` is one of `proven`, `unknown`, `rejected`, `input-error`, `inconsistent` or `refuted`, with exit codes 0 to 5 in that order.

**Context.** Agents branch on verdicts. If later tools renamed verdicts or reused exit codes, every agent integration would break.

**Decision.** `LeanRDF.Check.Verdict` fixes all six verdicts now. `leanrdf-check` produces only `proven`, `rejected` and `input-error`. `inconsistent` and `refuted` are reserved for the planned changes `add-inconsistency-certificates` and `add-countermodels`.

**Consequences.** `unknown` is never `refuted`, which carries the demo's rule into the machine-readable protocol.

- motivated_by:: [[decisions#Demo never claims non-entailment]] {weight: primary}
- introduced_by:: [[changes#add-certificate-check]]

## Turtle by extension in the checker

`leanrdf-check` reads data and query files ending in `.ttl` as Turtle, and every other file as N-Triples.

**Context.** Agents keep knowledge in Turtle more often than in N-Triples. Certificates use N-Triples terms either way.

**Decision.** The extension picks the parser. A wrong parse cannot make a wrong certificate pass: the theorem is about the parsed graph, and the report prints its size.

**Consequences.** The checker accepts the same files as the other tools, except that it does not read datasets.

- motivated_by:: [[decisions#N-Triples first, native Turtle later]]
- introduced_by:: [[changes#add-certificate-check]]

## The envelope is untrusted metadata

A version-2 certificate's envelope names the data, query and rule digests, the regime, the theorem, the checker and the toolchain. The checker never reads it; `leanrdf-check` verifies it beside the proof by recomputing the digests.

**Context.** A certificate alone does not say which graph it is about, so a proof could be presented as being about other data. Binding it to its data must not enlarge what a proof trusts.

**Decision.** `Certificate.envelope` is an `Option Envelope` that `checkQuery` ignores. `Envelope.verify` compares the recomputed digests and the regime, and `leanrdf-check` rejects on the first mismatch before it checks the proof. `checkQuery_sound` and `checkRegime_sound` are unchanged.

**Consequences.** A wrong envelope can make a check fail, never pass. A bug in SHA-256 or RDFC-1.0 could reject a good certificate or bind a proof to the wrong name. It cannot make a wrong proof pass, because the proven statement is about the graph that was parsed.

Rejected: a `checkQuery` that takes a digest. That would put hashing into the soundness statement for no gain.

- motivated_by:: [[decisions#Elpi finds, Lean checks]] {weight: primary}
- motivated_by:: [[decisions#Own certificate format with a Datalog export]]
- introduced_by:: [[changes#add-certificate-envelope]]

## Digests over RDFC-1.0 canonical N-Quads

`Graph.digest` and `Dataset.digest` are `sha256:` and the lower-case hexadecimal SHA-256 of the RDFC-1.0 canonical N-Quads. A graph is a dataset with only a default graph.

**Context.** Two parties must compute the same identity for the same data, independently and with other tools. Input bytes change with triple order, and canonical N-Triples changes with blank-node labels.

**Decision.** The identity of RDFC-1.0 §4 and of Verifiable Credentials Data Integrity. A future algorithm for RDF 1.2 triple terms would use another prefix, and `sha256:` keeps its meaning.

**Consequences.** Digests ignore triple order and blank-node labels, and other RDFC-1.0 tools reproduce them on data without triple terms. For a graph without blank nodes, the digest is the SHA-256 of its sorted N-Triples lines.

- motivated_by:: [[decisions#Canonical N-Triples output]]
- introduced_by:: [[changes#add-certificate-envelope]]

## RDFC-1.0 written in the core, with an isomorphism theorem

`LeanRDF.Canon` implements RDFC-1.0 in Lean, following the Recommendation's sections. The relabeling is a composition of swaps, so `canonical_iso` proves that the canonical dataset is isomorphic to its input.

**Context.** The core has no dependencies, and no Lean library implements RDFC-1.0. What matters for naming soundness is that canonicalization never merges two blank nodes. Canonicity, equal output for isomorphic input, depends on the hash order.

**Decision.** `canonicalLabels` returns the canonical issue order. The relabeling swaps the `i`-th blank node's current image with `_:c14n<i>`, one by one (`swapsFor`). A composition of swaps is a bijection (`applySwaps_bijective`), so `canonicalLabels_injective` and `canonical_iso` hold for every labeling and need no proof about the hashing. N-degree hashing counts its work, which is calls and permutations, and fails past `10000 + 100·n`. The W3C poison graphs that are computable need 3,348 units; the 10-clique needs far more.

**Consequences.** The proven part covers every input. Canonicity is proven where first-degree hashes are distinct and tested on the W3C suite beyond. Relabeling costs O(n) swaps per blank-node occurrence, which is fine for certificate-sized graphs.

- motivated_by:: [[decisions#Dependency-free core package]] {weight: primary}
- introduced_by:: [[changes#add-certificate-envelope]]
- changed_by:: [[changes#prove-rdfc-canonicity]] {note: "canonicity proven where first-degree hashes are distinct"}

## Rules digest from a canonical rendering

`rulesDigest` is the SHA-256 of one line per rule: name, body patterns, head and guards, in list order. Terms are written in N-Triples syntax and variables as `?name`.

**Context.** An envelope must name the exact rule set a certificate was checked under. Once users can add rules, a regime name alone would be ambiguous.

**Decision.** `Rule.render` and `rulesDigest` in `LeanRDF.Cert.Envelope`. The envelope's `rules.id` is the regime name, and `rules.digest` is checked against the regime's rule list.

**Consequences.** Any change to a rule, or to the order of the rules, changes the digest. A certificate written before such a change is rejected with `envelope: rules digest mismatch`, and `--emit-envelope` re-binds it after a successful check.

- motivated_by:: [[decisions#Regimes as a closed inductive with a soundness theorem]]
- introduced_by:: [[changes#add-certificate-envelope]]

## Version 2 alongside version 1

Certificates are read in versions 1 and 2. Version 2 requires an envelope; version 1 has none and is reported as unbound.

**Context.** Version-1 certificates exist: corpora, examples and other tools' output. They must keep checking.

**Decision.** `Certificate.ofJson` accepts both versions and rejects every other one. `toJson` writes version 2 exactly when there is an envelope. `leanrdf-demo` writes version 2. `leanrdf-check --emit-envelope` upgrades a version-1 certificate after a successful check.

**Consequences.** Version 1 is read forever. A version-1 certificate proves the same theorem as before, but says nothing about which file it was made for.

- motivated_by:: [[decisions#Own certificate format with a Datalog export]]
- introduced_by:: [[changes#add-certificate-envelope]]

## Clash rules are a separate rule kind

`ClashRule` is a name, body patterns and guards with no head. `ClashRule.SoundIn C` says no interpretation of `C` makes every body instance true.

**Context.** OWL 2 RL has rules that conclude `false`, and `Rule` has a triple head. A graph with no model entails everything, so certifying entailments without noticing inconsistency gives vacuous answers.

**Decision.** A separate structure, matched by the existing `matchBody` and `Guard.check`. `Rule`, `Derives`, `Rule.SoundIn` and every soundness proof are unchanged.

**Consequences.** A sentinel head such as `owl:Nothing rdf:type owl:Nothing` was rejected: an ordinary query could ask for it, and soundness would need a condition that makes the triple false. `Rule` with an optional head was also rejected: it would touch every rule proof in four packages.

- motivated_by:: [[decisions#Horn rules matched by the checker]] {weight: primary}
- motivated_by:: [[decisions#Axiom-clean library]]
- introduced_by:: [[changes#add-inconsistency-certificates]]

## Clash certificates extend the envelope, not the node list

A clash certificate is a version-2 certificate with an empty goal list and a `clash` member: the clash rule and its premise node ids. Its envelope binds it to the data, and its query digest is the digest of the empty graph.

**Context.** A clash certificate needs the same proof DAG, digests and rule-set identity as an entailment certificate.

**Decision.** `Certificate.clash : Option ClashRef`. JSON reads `clash` only in version 2, so a version-1 reader rejects it instead of misreading it. `checkClash` checks the DAG with the ordinary node checker, then matches the premises against the clash rule. `checkClash_sound` is general in the class `C`. It is instantiated by `checkClash_sound_owl`, `checkClash_sound_el` and `checkClash_sound_rdfs`, and `checkClash_explodes_owl` states the explosion.

**Consequences.** `leanrdf-check` reads one format. A clash certificate is checked without `--query`, and giving one is an input error.

- motivated_by:: [[decisions#Own certificate format with a Datalog export]]
- motivated_by:: [[decisions#The envelope is untrusted metadata]]
- introduced_by:: [[changes#add-inconsistency-certificates]]

## The OWL conditions for clash rules

`OWLConds` gains ten fields: disjoint classes, complement disjointness, disjoint properties, `owl:differentFrom`, irreflexive and asymmetric properties, two negative property assertions, and cardinality zero.

**Context.** The twelve clash rules are sound only if the semantics states what they contradict.

**Decision.** One field per §5 condition, in the direction the rule needs. Each is a consequence of the full OWL 2 RDF-Based semantics. `complementOf` keeps only the disjointness half of `ICEXT(c) = IR \ ICEXT(d)`. Cardinality zero assumes the literal `"0"^^xsd:nonNegativeInteger` denotes, as cardinality one already did.

**Consequences.** Every existing proof still builds, since fields are used by name. The extended model stays a model.

- motivated_by:: [[constraints#OWL 2 RDF-Based Semantics]] {weight: primary}
- motivated_by:: [[constraints#OWL 2 RL rules]]
- introduced_by:: [[changes#add-inconsistency-certificates]]

## The extended model stays a model

The OWL test model interprets `owl:differentFrom` as inequality and `owl:disjointWith` as "no common element". The other clash vocabulary gets empty extensions, and two example classes are empty.

**Context.** A stronger `OWLConds` could be unsatisfiable, and then every OWL theorem would be vacuous.

**Decision.** `OwlTests/Model.lean` proves the new fields for the model. `owlAxioms` mentions none of the new vocabulary, so no axiom needed a non-empty extension. A model of `{ex:a owl:differentFrom ex:b}` and a countermodel for `{ex:Unicorn owl:disjointWith ex:Dragon} ⊭ {ex:Unicorn owl:sameAs ex:Dragon}` show that the conditions are not trivial.

**Consequences.** Vacuity is ruled out by a kernel-checked model, without `native_decide`.

- motivated_by:: [[decisions#Semantics tested against vacuity]] {weight: primary}
- introduced_by:: [[changes#add-inconsistency-certificates]]

## The datatype clash is about xsd:string only

With three recognized datatypes, the only ill-typed literals are `xsd:string` literals with U+0000, U+FFFE or U+FFFF. `dClashString` with the guard `illTypedString` finds them, and the RDFS clash theorem assumes `IsWellTyped`.

**Context.** RDF 1.2 Semantics §7.1 makes a graph with an ill-typed literal of a recognized datatype unsatisfiable. `DInterp` states `IL` on `xsd:string` only through a total `strVal` in the test models, and making it partial would cascade into the OWL model's proofs.

**Decision.** The design's fallback. `SimpleInterp.WellTypedStrings` and `DInterp.IsWellTyped` state that ill-typed strings denote nothing, and `checkClash_sound_rdfs` assumes it beside `IsRDFS`. `Xsd.isStringLexical` decides the lexical space, and the guard `illTypedString` has a `check_sound` case like every guard.

**Consequences.** The RDFS clash theorem is about RDFS interpretations with well-typed strings, recorded as a simplification. When XSD values enter the semantics (roadmap F8), more clash rules only add to `rdfsClashRules`. Since [[changes#tighten-lexical-checks]], the fallback is no longer used: `DInterp` states §7.1 for `xsd:string` itself, and `checkClash_sound_rdfs` has no extra assumption ([[decisions#Ill-typed strings in every D-interpretation]]).

- motivated_by:: [[constraints#Ill-typed literals have no denotation]] {weight: primary}
- motivated_by:: [[constraints#RDF 1.2 RDF interpretations]]
- introduced_by:: [[changes#add-inconsistency-certificates]]

## Inconsistency is checked before entailment

`leanrdf-demo`, `leanrdf-oxilite` and `leanrdf-classify` look for a clash in the saturated closure before they certify anything. On an accepted clash they report INCONSISTENT, exit 4, and report no entailment.

**Context.** An agent that branches on the exit code would act on a vacuous ENTAILED. That is the failure this change exists to prevent.

**Decision.** The clash search runs after saturation. A rejected clash certificate is exit 2, as for any rejected certificate. No clash found makes no claim of consistency, and the tool goes on to entailment. The search matches clash-rule bodies against the Elpi closure with a backtracking join in Lean (`clashCertificate`), not with generated Elpi clauses. The search is untrusted either way, and the join reuses `matchTPat` and the guards' checkers. The premises then become the goals of the same pruning as for query certificates.

**Consequences.** One saturation serves both checks. oxilite's answers on inconsistent data are never certified. Under the RDFS profile, OWL vocabulary means nothing, so `owl:disjointWith` gives no clash there.

- motivated_by:: [[decisions#Demo never claims non-entailment]] {weight: primary}
- motivated_by:: [[decisions#Elpi finds, Lean checks]]
- introduced_by:: [[changes#add-inconsistency-certificates]]

## W3C inconsistency tests selected by the clash search

The approved W3C OWL 2 inconsistency tests in which the fixed-arity clash rules find a clash are vendored and run. Every other test is listed with the reason it is not run.

**Context.** The OWL 2 test suite is a static RDF/XML manifest whose premises are RDF/XML literals. LeanRDF read no RDF/XML when the tests were selected, and most inconsistency tests need list rules, datatypes or reasoning outside OWL 2 RL.

**Decision.** The premises were converted to N-Triples once, offline, with oxigraph 0.5.7, and the clash search was run over every approved premise. The 27 it decides are vendored in `elpi/BridgeTests/data/owl2-inconsistency/`. `index.tsv` lists all 128 tests, and the bridge tests require an accepted clash certificate for each of the 27.

**Consequences.** The selection is reproducible, and a regression in the search or the checker fails the build. The 78 approved tests without a clash are recorded as not decided, never as consistent. They use 11 of the 12 clash rules; `cls-maxqc2` is exercised by the unit tests only. The core now reads RDF/XML ([[decisions#RDF/XML in the core package on its own XML reader]]); the offline conversion stays until a follow-up reads the suite directly.

- motivated_by:: [[decisions#Inconsistency is checked before entailment]]
- introduced_by:: [[changes#add-inconsistency-certificates]]
- changed_by:: [[changes#add-rdf-xml]] {note: "LeanRDF reads RDF/XML; the conversion stays for now"}

## Countermodels as finite presentations

A countermodel is a `Presentation`: a finite description of an infinite interpretation over the free carrier `CDom := base i | lit l | tt x y z`, with IR, IP and `IEXT` read off tables over sorts.

**Context.** `IT` and the literal value maps are injective, so an interpretation with two resources is infinite, and the RDF and RDFS conditions quantify over every `rdf:_n` and every literal. A no needs a model, and the small-model family of the vacuity tests fixes most classes to "everything".

**Decision.** Every element has a sort:
- `base i` has sort `i`;
- a literal has its override's sort, or its kind's default sort;
- every triple term has the triple sort.

`Presentation.dinterp` sets `IT := tt` and `IL l := lit (normLit l)`, so injectivity holds by construction.

**Consequences.** One finite object covers the infinite vocabularies, and every condition over all elements is discharged by proof. A finite carrier was rejected because it cannot satisfy the injectivity conditions. So was a proven decider for simple entailment only, which gives no route to RDF or RDFS.

- motivated_by:: [[decisions#Small models become free triple-term extensions]] {weight: primary}
- motivated_by:: [[decisions#Elpi finds, Lean checks]] {weight: primary}
- motivated_by:: [[constraints#Simple interpretations]]
- introduced_by:: [[changes#add-countermodels]]

## Sort-level conditions with lifting lemmas

Every condition of `RDFConditions` and `RDFSConditions` has a decidable form over the sorts, and `isRDF_of` and `isRDFS_of` prove that the sort-level forms make the presented interpretation an RDF and an RDFS interpretation.

**Context.** The checker must decide conditions that quantify over an infinite carrier.

**Decision.** There are three shapes.
- Conditions over IR, IP and `IEXT` lift because every relation factors through `sortOf`: the sort-level form is checked for every sort below `n`, inhabited or not.
- The datatype classes lift through kind purity. A sort is in the class `xsd:string` iff its kind is `string`, and `kind_string_iff` proves that the elements of `string` sorts are exactly the string literals. Literals whose tag is not lowercase have the base sort 0, which needs `toLower_toLower`.
- `rdf:_n` conditions are checked on `memberSorts`: the default and every listed IRI starting with `rdf:_` (`isMemberIri_member`).

**Consequences.** Checking all sorts instead of the inhabited ones only rejects more, so no inhabitation proof is needed. Both helper lemmas are proven with `omega`, without `bv_decide`, so the theorems stay axiom-clean.

- motivated_by:: [[constraints#RDF 1.2 RDF interpretations]] {weight: primary}
- motivated_by:: [[constraints#RDF 1.2 RDFS conditions]] {weight: primary}
- motivated_by:: [[constraints#RDFS interpretation conditions]]
- motivated_by:: [[decisions#Layered interpretations with a core]]
- introduced_by:: [[changes#add-countermodels]]

## Exhaustive sort search for the query

The checker enumerates every assignment of resource sorts to the query's blank nodes and requires a false query triple under each. `not_satisfies_q` proves that this covers every assignment into IR.

**Context.** `¬ I.Satisfies q` quantifies over all `A : BlankNode → CDom`.

**Decision.** Truth depends only on `sortOf ∘ A` (`holds_iff`, `sHolds_congr`). The enumeration `assignments` is complete by `mem_assignments`. The number of assignments is bounded by a step budget, and exceeding it is a rejection.

**Consequences.** The only search inside the trusted base is a plain enumeration. A query with `b` blank nodes over `s` resource sorts costs `s^b` assignments.

- motivated_by:: [[constraints#Entailed blank nodes are existential]] {weight: primary}
- introduced_by:: [[changes#add-countermodels]]

## Canonical presentation from the closure

The finder adds representative triples to the data, saturates in Elpi, and makes the canonical presentation of the closure: one sort per term, the closure as `IEXT`.

**Context.** A countermodel must be found by something untrusted, and the Elpi closure is already at hand.

**Decision.** `Canonical.repTriples` adds an unlisted IRI, an `rdf:_n` as a predicate (the container axioms fire for predicates), one literal of each kind, a triple term, and every IRI of the query. `Canonical.build` assigns sorts and flags. Positions inside triple terms set the IR and IP flags too, because a triple term denotes only on `IR × IP × IR`.

**Consequences.** The canonical model is a model only where the rules are complete for the data. Elsewhere the checker names the failed condition and the verdict stays NOT DERIVED. A wrong REFUTED is impossible.

- motivated_by:: [[decisions#Forward-chaining saturation in Elpi]]
- motivated_by:: [[decisions#Small-model family for vacuity]] {note: "checking one canonical model is not a completeness proof"}
- introduced_by:: [[changes#add-countermodels]]

## REFUTED is relative to the recognized datatypes

A REFUTED verdict names the regime and D = {xsd:string, rdf:langString, rdf:dirLangString}, and the JSON verdict carries `datatypes`. REFUTED comes only from a countermodel the verified model checker accepted.

**Context.** Under a larger D, an ill-typed literal can make the data unsatisfiable, and then everything follows.

**Decision.** Every REFUTED says so; since `add-datatype-countermodels`, a REFUTED from `checkCountermodelOver ds` names D₀ and `ds`, and holds for every subset of `ds` and for D₀ (`RDFEntails.over`, `RDFEntailsOver.mono`), not for larger lists. `checkCountermodel_consistent` proves that an accepted RDFS countermodel is an RDFS model of the data, so REFUTED and INCONSISTENT are never both returned for one graph. The demo runs the finder only when no instance is derived and no clash was found.

**Consequences.** The demo's rule that it never claims non-entailment becomes: it claims non-entailment only from a checked countermodel.

- motivated_by:: [[decisions#Three recognized datatypes with abstract values]] {weight: primary}
- amends:: [[decisions#Demo never claims non-entailment]] {note: "non-entailment only from a checked countermodel"}
- introduced_by:: [[changes#add-countermodels]]
- changed_by:: [[changes#add-datatype-countermodels]] {note: "REFUTED names ds"}

## Lean-driven rounds over interned terms

The semi-naive rounds of [[decisions#Forward-chaining saturation in Elpi]] are driven from Lean. Elpi runs only the generated rule clauses, one small `rdf.step K R` query per predicate of the last round.

**Context.** The single `rdf.saturate` query keyed its seen set by `term_to_string` in a `std.set` and re-ran every rule step each round. Saturation was quadratic: 39 s for the 200-instance RDFS bench and 89 s for a 1000-deep triple term.

**Decision.** Every term is interned as an Elpi int, and triple terms are keyed by the ids of their parts. Facts, the triple-term table and the guard tables are Lean builtins over hash indexes by P, S, O, PS, PO and SPO. Codegen puts the delta premise first, then the premise with the most bound positions. The `Closure` is a structure with O(1) `find?` and `idOf?`. Each round's solutions are merge-sorted into the old enumeration order, so closures, rule names, premises and certificate numbering are unchanged; 245 inputs were compared entry by entry against the old driver. Each clause first tests, with an `rdf.has P` builtin, that some fact has each constant predicate of its known premises, so a clause that cannot match fails before its joins (the EL rules on a 100-deep chain took 43 M steps and 22 s without it, 0.5 M and 0.35 s with it). Every round has a step budget, and every solution Elpi yields costs a step too, since a builtin's alternatives cost none. The whole saturation has a budget of 30 M steps, about 25 s at the slowest rate measured (a 50 000-deep `subClassOf` chain, 0.8 µs a step), and may add at most 2²² triples, about 2.5 GB of closure. Each round keeps only the first solution in enumeration order for each plain head, which is the one `addRound` would add. Running out of either is reported as "search budget exhausted", a resource limit and not a verdict: NOT DERIVED with exit 1 in the demo, exit 3 in `leanrdf-classify`. Before, the cap was 10⁹ steps that did not count solutions, so a deep chain ran for hours. Rejected: dedup inside Elpi (no hash tables) and one query spanning all predicates (a choice point across a round was 1.7x slower).

**Consequences.** Saturation is linear, about 20 µs per closure entry. The demo takes 0.10 s at N=200, against 39 s before. Nothing in the trusted base changed: a wrong closure still shows up only as a rejected certificate. The countermodel finder continues the demo's closure with the representative triples as a new round, so atom numbering in `--countermodel` JSON differs from before while sorts, IEXT and the verdict are the same.

- motivated_by:: [[decisions#Elpi finds, Lean checks]] {weight: primary}
- motivated_by:: [[constraints#lean-elpi has no tabling]]
- motivated_by:: [[decisions#Canonical presentation from the closure]] {weight: secondary, note: "the finder continues the closure"}
- introduced_by:: [[changes#perf-10x]] {date: 2026-11-25}

## Fast trusted code proven equal to its specification

Trusted deciders and proven evaluators get indexed implementations only when a theorem proves them equal, as lists in the same order, to the definition they replace. The main theorems keep their statements and their pinned axioms.

**Context.** The trusted checkers scanned lists: `checkQuery` searched the closure linearly per goal, the countermodel checker joined IEXT with nested scans, and the SPARQL, SHACL, statement-graph and RDFC code recomputed sorts, buckets and closures. Changing what the theorems say to gain speed would weaken the guarantee.

**Decision.**
- `Graph` and `Dataset` cache their sorted list in a `Thunk`, with a stored proof that it equals the mergeSort of the hash set.
- `checkQuery` reads conclusions from a hash set and the mapping through `muFast` (`muFast_eq`).
- The countermodel checker decides each condition through `Presentation.index`. `countermodelFailure_eq_spec` proves the indexed checker equal to the old one, which is kept as `countermodelFailureSpec`.
- SPARQL matches BGPs through lazy subject, predicate and object indexes, hashes joins on a variable every right mapping binds, and closes paths semi-naively. Each step is proven equal to the reference (`bgp_eq`, `evalJoin_eq`, `pathOp_eq`, `finishF_eq`).
- SHACL reads value nodes from a `GIdx` built once per validation (`valueNodesX_eq`).
- The statement-graph kernel, deciders and decoder are compiled through `@[csimp]` theorems.
- RDFC uses a SwapMap proven to represent the swap list (`Labeling.renameFast_eq`).

Rejected: `implemented_by` and unchecked `@[extern]` fast paths, because they move trust onto unproven code. No `sorry`, `admit` or axiom was added.

**Consequences.** `leanrdf-check --countermodel` at r1000 takes 0.08 s, against 43.5 s before. SPARQL over 2000 books takes 0.2 s, against 45 s. SHACL over 250 employees takes 0.03 s, against 55 s. Every golden output is byte-identical. The specification definitions stay in the code as the statements' reference.

- motivated_by:: [[decisions#Elpi finds, Lean checks]] {weight: primary}
- motivated_by:: [[decisions#Opaque hash-set graph]]
- motivated_by:: [[decisions#A proven reference evaluator for SPARQL]]
- motivated_by:: [[decisions#SHACL Core with a validator proven against its semantics]]
- motivated_by:: [[decisions#Executable kernel proven against K]]
- motivated_by:: [[decisions#RDFC-1.0 written in the core, with an isomorphism theorem]]
- motivated_by:: [[decisions#Exhaustive sort search for the query]] {note: "assignments are enumerated lazily, same order"}
- introduced_by:: [[changes#perf-10x]] {date: 2026-11-25}

## Property paths searched from a constant endpoint

`p+` and `p*` with a constant endpoint are evaluated by a search from that endpoint, not by filtering the whole transitive closure. `pathOp_eq` still proves the result equal, as a list in the same order, to `Spec.pathOp`.

**Context.** The semi-naive closure of [[decisions#Fast trusted code proven equal to its specification]] built every pair of the closure and then kept those with the constant endpoint. On a 50,000-node chain, `<n0> :p+ ?y` peaked at 7.8 GB, where the answer has 50,000 rows.

**Decision.**
- `Eval.pathEnd` computes `Spec.pathPairs` filtered to a constant first or second node (`pathEnd_eq`). It goes through `^`, `|` and `/`, and evaluates `+` and `*` as searches. Other paths, and paths with two variable ends, are filtered as before.
- Constant subject: the closure filtered by its first node is the closure of the steps out of that node (`filter_It_fst`). The same semi-naive rounds (`closeGo`) run from those steps, so this is a breadth-first search.
- Constant object: a backward search over an index of the steps by their second node (`Eval.closeToGo`). The closure lists round `k` sorted by `I k`, the position of the first step of the pair's least path (`Closure.round_sorted`). Each search round therefore sorts the nodes it finds by that position, and `closureToF_eq` proves the output order equal to the closure's.
- The specification, `evalN_perm` and `runQuery_answer` are unchanged. No `sorry`, `admit` or axiom was added.

**Consequences.** On the 50,000-node chain, constant-subject and constant-object `p+` and `p*` take about 0.3 s and at most 80 MB. `perf/10x` was stopped at 300 s with 8.5 GB (subject) and 12.5 GB (object) resident, and the reference at 120 s. A 50,000-node graph with about 150,000 edges takes 0.8 s and 123 MB. Outputs are byte-identical to `perf/10x` at 3,000 nodes and to the reference at 60 nodes. With both ends variable the closure is still built, because the answer itself is quadratic. `scripts/bench/gen.py paths` and `scripts/bench/paths.sh` reproduce the cases.

- motivated_by:: [[decisions#Fast trusted code proven equal to its specification]] {weight: primary}
- motivated_by:: [[decisions#A proven reference evaluator for SPARQL]]
- introduced_by:: [[changes#perf-10x]] {date: 2026-11-26}

## Bounded input and bounded echo

Valid but adversarial input ends with a clean message: parsers limit triple-term nesting, and tools clip the untrusted text they echo.

**Context.** A 10000-deep triple term ran the demo for more than two minutes, and a 100k-digit number in a certificate took seconds to print because `Nat.repr` is quadratic.

**Decision.** Every parse entry point takes `maxDepth`, by default `NTriples.defaultMaxTermDepth = 1024`, and reports "triple term nested deeper than N" at its position, exit 3. Input that is not UTF-8 gets a positioned message, exit 3. `leanrdf-check` clips echoed words to 200 characters, lists at most 100 goals, and gives numbers of 200 or more digits by their size in bits. The countermodel checker's messages elide data terms nested more than 64 deep and print huge counts as `k^m`, in both the spec and the fast definition. RDFC keeps its work limit, because changing it would change verdicts.

**Consequences.** Messages on normal inputs are byte-identical. Deep-term rendering in `Term.toNTriples` and the RDFC work limit on long symmetric chains are known remaining costs.

- motivated_by:: [[constraints#RDF 1.2 N-Triples grammar]] {weight: secondary}
- motivated_by:: [[decisions#The envelope is untrusted metadata]]
- introduced_by:: [[changes#perf-10x]] {date: 2026-11-25}

## Transitive rules in Lean past a threshold

Past `transThreshold` pairs of a transitive predicate, the saturation stops running the transitive rules as Elpi joins. Under the RDFS rules it leaves their pairs implicit. Under any other rule set it closes them in Lean.

**Context.** Semi-naive joins of `(x P y) (y P z) ⇒ (x P z)` find each pair once for every node between its ends, about n³/6 solutions for a chain of n facts. A 600-deep `subClassOf` chain, a 301-triple `subClassOf` cycle and a 5000-deep `subPropertyOf` chain each used the whole 30 M-step budget in about 25 s and ended NOT DERIVED. f9c67cf ran them past 120 s. Under the RDFS rules a 5000-deep chain has 12.5 M `subPropertyOf` pairs, more than the 2²² triples a saturation may add, so materializing the pairs faster is not enough.

**Decision.**
- Rules of the shape `(x P y) (y P z) ⇒ (x P z)` (rdfs5, rdfs11, `eq-trans`) are recognized by their shape, and `prp-trp` per property declared `owl:TransitiveProperty`.
- Before each round, if the round's new facts have such a predicate and its paths join more than `transThreshold = 8192` pairs, the closure switches mode. From then on Elpi runs a second program without those rules' clauses.
- `implicit` mode applies when every rule is one of `RDFS.rdfsRules` and rdfs5, rdfs7, rdfs9 and rdfs11 are among them. It also needs that `subClassOf` and `subPropertyOf` have no superproperty but themselves. No pair is added. Instead, rdfs9 and rdfs7 follow `subClassOf` and `subPropertyOf` facts node by node, each new type or triple once, from each new fact and each new edge. The other RDFS rules read a pair only through its subject, object or predicate, which a fact on the path has too, so only the pairs are missing.
- `certify` first derives the pairs a query can match, by breadth-first search from a ground subject or to a ground object, and looks for an instance. If there is none and a query triple of a transitive predicate has no ground end, it then derives the pairs that triple can match: from each value its subject can take by the other query triples (their matches among the facts, intersected), else to each value its object can take, else every pair. Then it looks again. Every pair a query can match is then present, so a query has an instance exactly when it had one with all pairs materialized. `findCountermodelFrom` materializes all pairs before building a model.
- The Lean steps after the saturation (the pairs of a query, of a countermodel) count against the saturation's own step budget, `Closure.totalFuel`, so `--total-fuel` bounds them too, and running out there is a budget message, not "no instance".
- If a superproperty of `subClassOf` or `subPropertyOf` appears, the closure switches to `lean` mode.
- `lean` mode, for any other rule set and for that fallback: `closeAll` adds every missing pair once. Each pair is derived from a shorter pair and a fact, breadth-first from each node, and taken whole from nodes already closed. `closeNew` then keeps the closure closed under each later fact `(u, v)` by adding `pred(u) × succ(v)`.
- Every derivation is an instance of the rule it names, with its premises earlier, so certificates go to the unchanged checker. Each Lean step counts against the saturation's step budget, and the size bound applies to Lean steps too.
- `--total-fuel STEPS` sets the budget in `leanrdf-demo` and `leanrdf-classify`.

Rejected:
- Materializing the RDFS pairs. It does not fit the size bound for the 5000-deep chain and costs about 1 GB for a 2000-deep one.
- Switching at a smaller threshold. Below 8192 pairs the Elpi joins take under 0.3 s, and the examples and the benchmark keep their closures and certificates.

**Consequences.** Under RDFS, the 600-deep, 2000-deep and 301- and 1000-cycle `subClassOf` inputs and the 5000-deep `subPropertyOf` chain give ENTAILED in 0.06 to 0.42 s, at 44 to 71 MB peak. `leanrdf-check` accepts their certificates. Under OWL 2 RL the pairs are materialized, as the OWL rules read them. A 600-deep `subClassOf` chain takes 5.7 s and a 600-deep `owl:TransitiveProperty` chain 3.8 s. A 5000-deep `subPropertyOf` chain still stops at the size bound, because its 12.5 M pairs are part of the OWL closure. A 2000-deep chain and a 1000-cycle still stop at the step budget, in 22 s and 35 s against 24 s and 26 s before, because each of their 2 M or 1 M pairs runs through the other OWL rules in Elpi. EL classification of a 600-deep chain completes in 41 s, most of it certifying the 180 300 subsumptions one by one. Long `owl:sameAs` chains are still slow, because `eq-rep-*` re-derive every equality pair through every equal node in Elpi; a 300-deep chain stops at the budget. In implicit mode a closure lacks the pairs, so `Closure.find?` does not see them. A query triple of a transitive predicate with both ends blank is answered as before: a join of such a pair with a ground-object triple at each end on a 127- to 2000-deep chain gives ENTAILED in 0.05 to 0.2 s (c41e68d: 0.5 to 1.7 s up to 200, budget exhausted at 2000), a join on a 300- or 1000-cycle in 0.06 to 0.12 s. With neither end bounded by another query triple and no instance among the facts, every pair is materialized, which for a 5000-deep `subPropertyOf` chain stops at the size bound. The benchmark's OWL input from N=600 on passes the threshold through its transitive property: same verdicts, different certificates of the same size, 1.4 to 1.9 times faster. Every other benchmark output, every example golden and every bridge test is unchanged.

- motivated_by:: [[decisions#Elpi finds, Lean checks]] {weight: primary}
- amends:: [[decisions#Lean-driven rounds over interned terms]] {note: "transitive rules leave Elpi past a threshold"}
- introduced_by:: [[changes#fix-closure]] {date: 2026-11-26}

## The two audited fixes merged unchanged

`perf/fix-paths` and `perf/fix-closure` were merged into `perf/10x` as audited, each by its own `--no-ff` merge, paths first. The merge changes no Lean or Elpi code of either branch.

**Context.** Both branches start from c41e68d. `perf/fix-paths` changes only the SPARQL package (`PathBound.lean`, `Eval`, `PathEval`); `perf/fix-closure` changes only untrusted Elpi search (`Saturate`, `Certify`, `Demo`, `Classify`, `Countermodel`). Neither touches a trusted checker or a main theorem statement.

**Decision.**
- Two merge commits instead of one octopus merge or a squash, so each fix stays a separate, revertible unit with its audit trail.
- The only conflict is `scripts/bench/gen.py`, where both branches add reproducer kinds. Both sets are kept: `paths`, and `scchain`, `sccycle`, `spchain`, `trpchain`, `sachain`, `elchain`. Both added sections of this file and of [[changes]] merged without conflict.
- The merged result is judged against c41e68d, not against each branch alone: verdicts on the 108 generated example combinations, every golden, every test, and both reproducer sets rerun on the merged binaries.

**Consequences.** Every package builds and every `lake test` passes; `scripts/examples.sh` matches every golden. The 108 combinations of `rdfs`, `owl` and `el` inputs from N=5 to N=800 give the same verdicts and exit codes as c41e68d; 106 are byte-identical, and the two others are the OWL inputs at N=600 and N=800, whose certificates differ but have the same size, as [[decisions#Transitive rules in Lean past a threshold]] expects. The benchmark (`bench.py`, all tools, sizes 25 to 800, best of two runs) is within noise of c41e68d for every Elpi tool, and every robust case passes. Property-path outputs are byte-identical to c41e68d at 3,000 and 300 nodes and to the reference f9c67cf at 60 nodes, and the 50,000-node constant-endpoint cases take 0.2 to 0.8 s at most 127 MB. The transitive-closure reproducers give the same verdicts, times and memory as the audited branch.

- motivated_by:: [[decisions#Property paths searched from a constant endpoint]] {weight: primary}
- motivated_by:: [[decisions#Transitive rules in Lean past a threshold]] {weight: primary}
- introduced_by:: [[changes#perf-10x]] {date: 2026-11-26}

## The gate checks and never searches

`admit` takes the certificates, clash certificates and model as input and runs only verified checkers: the SHACL validator, `checkRegime`, `checkRegimeClash` and `checkModel`.

**Context.** An agent framework that assembles "no proof, no entry" from separate tools writes untested glue, and the glue decides what enters memory.

**Decision.** An agent that wants derivations found calls a finder first (`leanrdf-demo --cert`, oxilite through `leanrdf-oxilite`), then the gate. Elpi search inside the gate was rejected: the gate would require lean-elpi, and a bug in the search would sit in the admission path.

**Consequences.** The gate's trusted base is the checkers and the decision function, both small and proven. A write whose derivations nobody found is rejected, never searched for.

- motivated_by:: [[decisions#Elpi finds, Lean checks]] {weight: primary}
- introduced_by:: [[changes#add-write-gate]]

## A gate package above shacl, statements and check

`gate/` (`leanrdf-gate`) requires `leanrdf`, `leanrdf-shacl`, `leanrdf-statements` and `leanrdf-check`, and not lean-elpi.

**Context.** The gate needs the SHACL validator, statement records and the regime checker, which live in three packages.

**Decision.** A new package above them. Putting it in `check/` was rejected: the smallest trusted tool would gain the SHACL validator. Putting it in `shacl/` or `statements/` was rejected: each would depend on the other, against the one-way layering.

**Consequences.** Nothing below the gate learns about it; packages compose by `require`.

- motivated_by:: [[decisions#Layers as packages in one repository]] {weight: primary}
- motivated_by:: [[decisions#Dependency-free core package]]
- introduced_by:: [[changes#add-write-gate]]

## Admission is a pure function with theorems

`admit` computes the asserted post-state `(memory ∪ asserted) \ removed` and returns the records to write exactly when every check passes on it: shapes, derived certificates, clashes and the policy's model.

**Context.** A removal can break a shape or a derivation, so checking the delta alone is not enough.

**Decision.** Validation and certificates run on the post-state. A derived certificate is checked first and its envelope second, so a rejection names the failing node; the envelope must be present and bound to the post-state's digest. A rejection lists every reason found. `admit_conforms` and `reject_sound` come from `validate_conforms` and `validate_sound`, `admit_derived` from `checkRegime_sound`, and `admit_consistent` from `checkModel_sound`.

**Consequences.** A derivation may not use another derived triple of the same delta unless that triple is in its certificate. Finders already write one certificate per goal.

- motivated_by:: [[decisions#SHACL Core with a validator proven against its semantics]]
- motivated_by:: [[decisions#Elpi finds, Lean checks]]
- introduced_by:: [[changes#add-write-gate]]

## Consistency is a policy, not a default

Under `default`, an accepted clash certificate rejects the write with exit 4, and otherwise the verdict says `consistency: unknown`. Under `require-model`, a model of the post-state must be supplied and accepted.

**Context.** Without a finder the gate can refute consistency with a supplied clash, but prove it only with a supplied model, and OWL has no model certificates.

**Decision.** Two policies. The model is a countermodel presentation; `checkModel` runs the countermodel checker's conditions without the query, and `checkModel_sound` gives a model in the simple, RDF or RDFS regime. Always requiring a model was rejected: OWL memories could never be written.

**Consequences.** The JSON verdict carries `consistency` at the top level, and the docs recommend `require-model` for RDFS memories.

- motivated_by:: [[decisions#Demo never claims non-entailment]] {weight: primary}
- introduced_by:: [[changes#add-write-gate]]

## Provenance as statements about statements

For each admitted derived triple with record eid `e`, the gate emits `({"eid": e}, urn:leanrdf:certifiedBy, "sha256:…")` in the same transaction.

The object is the SHA-256 of the certificate's canonical JSON, as an `xsd:string`. Asserted triples get no provenance record.

**Context.** What is written should record why it was admitted.

**Decision.** A record about a record. A new record field was rejected: tiramemsu's model has none. A side file was rejected: it can drift from memory. `urn:leanrdf:certifiedBy` is outside the reserved `stmt:` and `tm:` names, so the records pass `WellFormed`, which the gate checks before emitting.

**Consequences.** The export makes provenance an RDF 1.2 reifier annotation, bitemporal like any record.

- motivated_by:: [[decisions#Bitemporal records with eid references]] {weight: primary}
- motivated_by:: [[constraints#tiramemsu record model]]
- introduced_by:: [[changes#add-write-gate]]

## Removals retract by exact match

A removed triple must be the triple of a store record live now; each such record is emitted with `txRetracted := T`. A removal that matches no live record is an input error (exit 3).

**Context.** Memory rows are never deleted; a removal is a retraction in transaction time.

**Decision.** Exact match on the record's subject, predicate and object, all terms. A record whose subject or object is an eid is a statement about a statement and holds no triple of the memory.

**Consequences.** Retracting statements about statements is left to `add-proof-carrying-memory`, which adds retraction impact.

- motivated_by:: [[decisions#Bitemporal records with eid references]] {weight: primary}
- motivated_by:: [[constraints#tiramemsu record model]]
- introduced_by:: [[changes#add-write-gate]]

## Core, OWL and SHACL libraries are Lean modules

Every file of `LeanRDF`, `LeanRDFOwl` and `LeanRDFShacl` starts with `module`, so a package written with the module system can import them. Definitions are exposed unless they use a private helper.

**Context.** A Lean module cannot import a file that is not a module, so a downstream package that requires the module system could build LeanRDF but not import it.

**Decision.** Imports are `public import` and each file opens one `@[expose] public section`, which keeps what an importer can unfold as it was. A definition whose body names a private declaration is `@[no_expose]`: `Graph` and `Dataset` stay abstract behind their `mem_*` theorems, and the parsers, hashes and regex engine keep their helpers private. The pattern helpers of the RDFS rules and the IRI builders of the vocabularies are public, because the rule sets and vocabulary constants must unfold in soundness proofs of other packages. In `owl/` the rule files are exposed too, with their pattern helpers public in the namespace `LeanRDF.Owl.Build`, so that a package outside LeanRDF can prove that a rule belongs to `owlRules` and build a derivation with it; `OwlTests/Module` checks that a rule of each file unfolds. The intersection helpers `Build.int2` and `Build.int3` take the names of their list nodes, so that two of them in one rule match independent lists. The tests, SPARQL, statement graphs, the checker, the gate and the Elpi bridge are not modules; they import the libraries unchanged.

**Consequences.** A module importer proves facts about graphs through the API theorems, not by unfolding. `Tests/Module`, `OwlTests/Module` and `ShaclTests/Module` are modules that import each library, so the build fails if a file stops being a module.

- motivated_by:: [[constraints#Lake requires per package]]
- motivated_by:: [[decisions#Layers as packages in one repository]]

## RDFC orders of a hash group read one at a time

Hash N-Degree Quads reads the orders of a group of related blank nodes by index, so the work limit stops a large group before its `k!` orders exist.

**Context.** The loop ran over `permutations group`, a strict list, and counted each order against the limit only when it reached it. In two stars with a blank hub and `n` blank leaves, a hub reached from one leaf has the `n - 1` others in one group. With 12 leaves the list took 7.8 GB before the limit of 12,600 was reported, and with 13 leaves it ran out of memory.

**Decision.** The loop runs over indexes and builds each order with `nthPermutationOfLength`, which is `nthPermutation` given the length of the group (`nthPermutationOfLength_eq`). `permutations` stays as the definition of the sequence, and `permutations_eq_map_nthPermutation` proves that reading by index gives the same orders in the same sequence. The number of turns is `factorialMin size (limit + 1)`, the smaller of `size !` and `limit + 1` (`factorialMin_eq`), computed without the factorial: every turn counts one unit of work, so the limit ends the loop before turn `limit + 1`. The limit and what counts as a unit of work do not change.

**Consequences.** The same datasets canonicalize, with the same labels, and the same datasets reach the limit, with the same message. The limit bounds the number of orders examined, not the time of one: building an order of a group of `k` takes up to `k²` steps, as the path of one order already did. Stars of 13 and of 40 leaves are refused in under a second. `Tests/Canon/Scenarios.lean` holds the 13-leaf case.

- motivated_by:: [[decisions#Bounded input and bounded echo]] {weight: primary}
- motivated_by:: [[decisions#Fast trusted code proven equal to its specification]]

## Skolemization by the well-known path

`skolemize base` replaces a blank node `_:l` by the IRI `base/.well-known/genid/l` and `unskolemize base` reverses it, on terms, triples, quads, graphs and datasets.

**Context.** RDF 1.1 Concepts §3.5 lets a system replace blank nodes by fresh IRIs and recommends the well-known path so that such IRIs can be recognized and turned back. A user with data where one node is a blank node in one encoding and an IRI in another needs both directions and a proof that they are inverse.

**Decision.** `skolemize` acts in every position, the predicate and the graph name included, and inside triple terms at any depth, like `renameBNodes`. `unskolemize` acts in the same positions except the predicate: a predicate of RDF is an IRI, so an IRI there never stands for a blank node, and turning it into one would lose a property name. The label is kept as the last segment of the IRI, so no table of minted IRIs is needed and `unskolemize` is a function of the IRI alone. The round trip is proven where no subject, object or graph name already has the prefix and no predicate has a blank node (`SkolemFree`), which for well-formed triples is the first condition alone: an equality on terms, triples and quads, and an equivalence of membership on `Graph` and `Dataset`, which are opaque. Rejected: minting IRIs from a counter (needs state and is not reversible without a table) and escaping labels (the label grammar of N-Triples is already IRI-safe; a label from elsewhere is the caller's concern).

**Consequences.** `ground_skolemize` gives data with no blank node. Nothing checks that `base` is an authority or that the result is a valid IRI. That skolemization preserves entailment (RDF 1.1 Semantics §6) is not stated. `Tests/Datasets/Skolem.lean` holds the scenarios.

- motivated_by:: [[decisions#Opaque hash-set graph]] {weight: secondary}

## Property chains as one rule per length

`prp-spo2` is two rules, `prp-spo2-2` and `prp-spo2-3`, for `owl:propertyChainAxiom` over a list of two and of three properties; `OWLConds.propertyChain` states the condition for a list of any length.

**Context.** A `Rule` has a fixed list of body patterns, and the premise of `prp-spo2` is an `rdf:List` of any length, so it was left out with the other list rules. Ontologies use it with short chains: each of the 13 chain axioms of PROV-O joins two properties, a qualified influence and the property to its other end.

**Decision.** The semantic condition is general: for a non-empty sequence `ps` denoted by the list, the property contains `Chain I ps`, the composition of the extensions. Only the "only if" direction of OWL 2 RDF-Based Semantics §5.11 is kept, as for the other fields. The rules are written per length, as the EL rules are for intersections of two and three classes, and each is proven sound by building `ListOf` from its `rdf:first` and `rdf:rest` premises.

**Consequences.** A chain of four or more properties derives nothing; that stays an incompleteness. The rule names carry the length, so a certificate names which one it used. The test model gives `owl:propertyChainAxiom` an empty extension.

- motivated_by:: [[decisions#OWL 2 RL as sound rules over a subset of the RDF-Based conditions]] {weight: primary}
- motivated_by:: [[constraints#OWL 2 RL rules]]
- changed_by:: [[changes#add-list-rule-expansion]] {note: "superseded by the prp-spo2 template; the two rules stay as its instances"}
- status:: superseded

## Ill-typed strings in every D-interpretation

`DInterp` defines `strVal` exactly on the lexical space of `xsd:string`: `strVal_lex` makes an ill-typed string denote nothing, and `strVal_lex_some` makes every well-typed one denote.

**Context.** RDF 1.2 Semantics §7.1 sets `IL("sss"^^xsd:string) = L2V(I(xsd:string))(sss)`, with `L2V` defined exactly on the lexical space. Before, nothing in `DInterp` said where `strVal` was `none`. `strVal ≡ none` was a `DInterp`, and an ill-typed string could have a value, so `checkClash_sound_rdfs` assumed `IsWellTyped`.

**Decision.** Two fields, one per direction of §7.1. `DInterp.strVal_isSome_iff` follows from both, and `DInterp.isWellTyped` from `strVal_lex` and `IL_str`. `checkClash_sound_rdfs` states `¬ ∃ I : DInterp, I.IsRDFS ∧ I.Satisfies g` and gets `RDFSClashCore` from `DInterp.IsRDFS.toClashCore`. `Xsd.isXmlChar` and `Xsd.isStringLexical` moved to `LeanRDF/Core/Literal.lean`, so the semantics can use them. Rejected alternatives:
- `strVal_lex` alone: it leaves `strVal ≡ none` as a `DInterp`, so the empty graph would not RDF-entail `_:b rdf:type xsd:string`.
- A total `strVal` with an `if` in `IL_str`: ill-typed strings would have values in the class `xsd:string`.

**Consequences.** For `D = {rdf:langString, rdf:dirLangString, xsd:string}`, `DEntails`, `RDFEntails` and `RDFSEntails` now quantify over the D-interpretations of the spec, and their theorems keep their text. Rule soundness is stated over `SimpleInterp` predicates that do not mention `strVal`, so it is unchanged. The RDFS clash theorem is strictly stronger. `leanrdf-check` reports an RDFS inconsistency as "no RDFS model".

- motivated_by:: [[constraints#Ill-typed literals have no denotation]] {weight: primary}
- motivated_by:: [[constraints#RDF 1.2 RDF interpretations]]
- amends:: [[decisions#The datatype clash is about xsd:string only]] {note: "the fallback is no longer used"}
- introduced_by:: [[changes#tighten-lexical-checks]]

## Ill-typed strings get sort 0 in presentations

In a presentation, an ill-typed `xsd:string` literal is not a value: `litNormal` is false for it, so its carrier element has sort 0, and `IL`, `sden` and `strVal` are undefined on it.

**Context.** `Presentation.dinterp` had a total `strVal` and `IL l := some (lit (normLit l))`. That model is not a `DInterp` once `strVal_lex` holds.

**Decision.** `litDenotes` is false exactly on ill-typed strings. `IL l` is `some (lit (normLit l))` when `litDenotes l` holds, and `none` otherwise. `dinterp` sets `strVal s := if isStringLexical s then some (lit (typed s xsd:string)) else none`. `kind_string_iff` now names the well-typed strings. The finder in `Canonical.lean` gives an ill-typed string no sort. The checker then rejects a countermodel for a graph that contains one by naming the triple that does not hold, not by calling the presentation malformed. A new sort kind for ill-typed strings was rejected: nothing may be in it, so sort 0 does the job.

**Consequences.** The lifting lemmas changed in one place, the same one that handles non-lowercase tags. A graph with an ill-typed string has no countermodel, which is correct, since it has no model.

- motivated_by:: [[decisions#Countermodels as finite presentations]] {weight: primary}
- introduced_by:: [[changes#tighten-lexical-checks]]

## The small model and the OWL model follow

The vacuity model of `Tests/Semantics/SmallModel.lean` gives no value to ill-typed strings, and its class `xsd:string` contains only well-typed ones. The OWL test model is built on it and re-proves with no edits.

**Context.** [[decisions#The datatype clash is about xsd:string only]] chose its fallback because these models had a total `strVal`, and reworking the OWL model's proofs looked costly.

**Decision.** `litDen` and `strV` give the small model both new fields. `Ty x xsd:string` requires a lexical string. No OWL condition mentions literals, so `isOWL` and the sample models in `owl/OwlTests/Model.lean` needed no change. No proof uses `native_decide`.

**Consequences.** The stronger `DInterp` is still satisfiable, by kernel proofs, as [[decisions#Semantics tested against vacuity]] requires.

- motivated_by:: [[decisions#Semantics tested against vacuity]] {weight: primary}
- motivated_by:: [[decisions#The extended model stays a model]]
- introduced_by:: [[changes#tighten-lexical-checks]]

## Lexical checks at the syntax boundary

IRIs and language tags are checked where text becomes terms and where terms become text: in the N-Triples, N-Quads, Turtle and TriG parsers and in the canonical serializers. `IRI` and `Literal` stay unvalidated structures.

**Context.** RDF 1.2 Concepts requires RFC 3987 IRIs (§3.2) and BCP 47 well-formed tags (§3.4). The parsers checked the N-Triples `IRIREF` characters and a scheme prefix, and subtag lengths.

**Decision.**
- **Parsers:** each rejects an IRI that `Rfc3987.check` rejects, after relative resolution and prefix expansion in Turtle and TriG. The error names the IRI and the failing part. Each also rejects a tag that `Bcp47.isWellFormed` rejects.
- **Serializers:** `isWritableIRI` and `isLangTag` delegate to the same checks.
- **Speed:** an IRI the parser's interner has seen before is not checked again.

A subtype for `IRI` was rejected: every vocabulary constant, every term producer in seven packages and the Elpi bridge's decoder would carry a proof.

**Consequences.** Terms built in Lean code stay unchecked, recorded in [[simplifications#Lexical checks only at the syntax boundary]]. The W3C N-Triples, N-Quads, Turtle and TriG suites, RDF 1.1 and 1.2, still pass in full. Timings of `leanrdf-io-bench` on 200,000 triples, 5 runs each, on 2026-12-12:
- With about 2,000 distinct IRIs, N-Triples parsing is unchanged at about 430 ms.
- In a worst case, where one triple in three introduces a new IRI with a query and a fragment (71,000 distinct IRIs), N-Triples parsing goes from about 635 ms to 860 ms and Turtle from about 1,370 ms to 1,670 ms.

Checking every occurrence instead of each new IRI cost 2,110 and 2,910 ms on the worst case. Caching checked tags gained nothing measurable, so tags are checked at every occurrence.

- motivated_by:: [[constraints#IRIs are RFC 3987 IRIs]] {weight: primary}
- motivated_by:: [[constraints#Directional language-tagged strings]]
- amends:: [[decisions#Literals are typed or language-tagged]] {note: "IRIs and tags are checked by the parsers and serializers, not by the types"}
- introduced_by:: [[changes#tighten-lexical-checks]]

## BCP 47 proven, RFC 3987 tested

The language-tag decider is proven equal to the BCP 47 §2.1 grammar (`Bcp47.isWellFormed_iff`); the RFC 3987 §2.2 IRI recognizer `Rfc3987.check` is tested on vectors, not proven.

**Context.** A language-tag grammar is small and regular. The RFC 3987 grammar has about forty productions, IPv6 and IPvFuture literals among them.

**Decision.**
- **Tags:** `langtag` and `privateuse` are written as a transition table over lowercased subtags (`Bcp47.trans`), one entry per production, with an inductive `Run`. The 26 grandfathered tags are a list. `runB` tries every transition, so `isWellFormed_iff` is an induction with no disjointness lemma, and its axioms are `propext`, `Classical.choice` and `Quot.sound`.
- **IRIs:** the recognizer names the part that fails (`scheme`, `userinfo`, `host`, `IP literal`, `port`, `path`, `query`, `fragment`). `IPv4address` is not checked on its own, since its strings are `ireg-name` strings.
- **Rejected:** proving the IRI recognizer, which is large for a check that does not affect soundness; and a regular expression, which is not proven either and gives no failing part.

**Consequences.** The tag rule of the parsers is a theorem. IRI conformance rests on the tests in `Tests/Core/Rfc3987.lean` (RFC 3986 §1.1.2 and RFC 3987 §3.1 examples) and on the W3C suites. Only well-formedness is checked; BCP 47 validity (§2.2.9: the registry, duplicate variants) is out of scope, as RDF 1.2 asks for well-formedness only.

- motivated_by:: [[decisions#Recursive-descent N-Triples parser]] {weight: primary}
- motivated_by:: [[constraints#Directional language-tagged strings]]
- introduced_by:: [[changes#tighten-lexical-checks]]

## Triple-term sorts keyed by component sorts

A triple term's sort in a presentation is the table entry for the sorts of its three components, or the default triple sort when the key is not listed.

**Context.** Every triple term had the one sort `tripleSort`, so a countermodel could not put two triple terms in different classes or relations. Three of the four negative tests of the W3C RDF 1.2 semantics suite were reported unknown for this reason.

**Decision.** `Presentation.tripleSorts` maps keys `(s, p, o)` of component sorts to sorts of kind `triple`. `ttSort a b c` is the entry for the key, or `tripleSort`, and `sortOf (.tt x y z) = ttSort (sortOf x) (sortOf y) (sortOf z)` (`sortOf_tt`). `sden` and the indexed `sdenX` compute triple sorts the same way. `IT` stays the free constructor `tt`. Two alternatives were rejected. A sort per triple term would make the query search infinite. A finite quotient carrier would need a proof of `IT_inj` for each presentation.

**Consequences.** Truth still depends only on sorts, so `holds_iff`, the lifting lemmas and every soundness theorem keep their statements. Triple terms whose components have the same sorts still share a sort; the finder gives every closure atom its own sort, so this does not arise for closure terms. All four negative triple-term tests of the suite are refuted.

- motivated_by:: [[constraints#Triple-term denotation]] {weight: primary}
- motivated_by:: [[decisions#Countermodels as finite presentations]]
- amends:: [[decisions#Sort-level conditions with lifting lemmas]]
- introduced_by:: [[changes#add-triple-term-sorts]]

## A default triple sort for unlisted keys

The field `tripleSort` stays, as the sort of every triple term whose key is not in the table, so a countermodel written before the table existed reads and checks as it did.

**Context.** The carrier has infinitely many triple terms, and a table can list only finitely many keys.

**Decision.** Unlisted keys get `tripleSort`. `Canonical.build` never lists the key of the representative triple term `repTriple`, so the default sort carries the facts that every unlisted triple term needs, as the other default sorts do for unlisted IRIs and literals. The JSON form writes `tripleSorts` only when the table is not empty, and reads a missing one as empty. A required entry for every key was rejected: that is `n³` entries for `n` sorts.

**Consequences.** Every recorded countermodel reads with an empty table and keeps its verdict, and renders byte for byte as before.

- motivated_by:: [[decisions#Canonical presentation from the closure]] {weight: primary}
- introduced_by:: [[changes#add-triple-term-sorts]]

## Conditions over triple terms are checked on every triple sort

`TripleOK` and the RDFS proposition condition range over the default and every table triple sort, not only over the sorts that some triple term inhabits.

**Context.** RDF 1.2 Semantics §9 puts every `IT x y z` in the class of `rdfs:Proposition`, and RDF 1.2 Semantics §5 puts it in IR. With one triple sort, one fact covered every triple term.

**Decision.** `TripleOK` requires every sort in `tripleSortList` to have kind `triple` and be a resource. The new `TripleSortsOK` requires every key component below `n` and no key listed twice. `RDFSSorts.proposition` is `∀ k ∈ tripleSortList, E type k Proposition`, and `isRDFS_of` discharges it through `ttSort_mem`. Checking only keys `(a, b, c)` with `IR a`, `IP b` and `IR c` was rejected: it costs `n³` checks, and checking every triple sort only rejects more.

**Consequences.** No inhabitation proof is needed, as for the other sort-level conditions. A table sort that is not typed `rdfs:Proposition` is rejected under `rdfs` with "RDFS: triple terms are rdfs:Proposition".

- motivated_by:: [[constraints#RDF 1.2 RDFS conditions]] {weight: primary}
- motivated_by:: [[decisions#Sort-level conditions with lifting lemmas]]
- introduced_by:: [[changes#add-triple-term-sorts]]

## A decision procedure that only produces checked evidence

`decideEntailment` returns INCONSISTENT, PROVEN, REFUTED or UNKNOWN, and returns evidence only after the trusted checker that stands for it has accepted it.

**Context.** The checkers prove certificates and countermodels sound, but nothing in the library searched for them except the Elpi bridge, whose closure nothing proves complete.

**Decision.** The procedure saturates the data in Lean, tries a clash (rdf and rdfs), then an instance of the query, then the canonical presentation of the closure of the data and the seeds. Each certificate or presentation goes through `checkClash`, `checkQuery` or `checkCountermodel` before it is returned. Otherwise the result is UNKNOWN with the checkers' reasons. The soundness theorems (`decideEntailment_proven`, `_refuted`, `_inconsistent`) are corollaries of the checkers' theorems. A Boolean decider with a proof that it agrees with entailment was rejected: its answers could not be re-checked by `leanrdf-check`.

**Consequences.** The trusted base does not grow. A bug in the search can only give UNKNOWN. RDF inconsistency needed a clash theorem of its own, `checkClash_sound_rdf`.

- motivated_by:: [[decisions#Elpi finds, Lean checks]] {weight: primary}
- motivated_by:: [[decisions#Demo never claims non-entailment]]
- introduced_by:: [[changes#add-rdfs-decision-procedure]]

## Completeness relative to a decidable fragment

The procedure is complete on `Fragment r g q`, eleven decidable conditions D1 to D11, and `fragment?` tells a user before the run whether UNKNOWN is possible.

**Context.** Some entailments have no witness in the closure, such as `_:b rdf:type rdf:langString` from the empty graph, and some inputs have no countermodel the canonical construction can find, such as data with an ill-typed string under simple entailment.

**Decision.** D1 to D10 each name what the completeness proof needs: well-formed queries (simple), no triple terms, lowercase tags, no representative terms, container IRIs used as predicates, literals asserted as objects, query IRIs in the data or the axioms (rdfs), datatype classes holding only their literals, anchored query blank nodes, no ill-typed `xsd:string` in the data (simple), and conservative seeds. D10 was added during implementation, when the procedure returned UNKNOWN on `examples/inconsistency/bad-string.nt` under simple. D11 was added in place of the theorem `seeds_conservative`: it held on every tested input inside D1 to D10, but its proof needs a rule-by-rule account of the representative triples, left to a later change. D8 and D11 read the closure with the seeds. Outside the fragment the procedure still runs and often decides.

**Consequences.** `decideEntailment_complete` and `entails_iff_proven` are stated on the fragment. The 1000-pair generator run and the W3C suite exercise them before they are proven.

- motivated_by:: [[decisions#Small-model family for vacuity]]
- motivated_by:: [[decisions#Exhaustive sort search for the query]]
- motivated_by:: [[decisions#Demo never claims non-entailment]]
- introduced_by:: [[changes#add-rdfs-decision-procedure]]

## Representatives that add no facts to the data's vocabulary

The decision procedure saturates the data with `seeds r q`, which never use `repCmp` as a predicate, instead of `Canonical.repTriples`.

**Context.** `repTriples` emits `⟨repIri, repCmp, repLang⟩`, so with `rdfs:member rdfs:subPropertyOf ex:p` in the data the closure puts an `ex:p` pair in the candidate's `IEXT` that the data does not entail, and the candidate is rejected.

**Decision.** The literal representatives and `repTriple` are objects of `repProp`; every query IRI is the subject of a `repProp` triple; `repCmp` gets only its axioms as triples (`rdf:type rdf:Property` for rdf, and the container membership triples for rdfs). The Elpi finder keeps `repTriples`, so its recorded countermodels do not change.

**Consequences.** The default sorts carry only facts every interpretation forces, plus facts with the fresh `repProp`, which is what `seeds_conservative` needs.

- motivated_by:: [[decisions#Canonical presentation from the closure]] {weight: primary}
- amends:: [[decisions#Canonical presentation from the closure]] {note: "seeds in the decision procedure"}
- introduced_by:: [[changes#add-rdfs-decision-procedure]]

## Saturation in Lean with a universe bound

`saturate rules g` runs naive rounds of the rule list in Lean, with fuel the cube of the term universe plus one, and proves itself sound, closed and at a fixpoint.

**Context.** Completeness needs a closure that is provably closed under every rule instance; the Elpi closure is checked entry by entry but nothing proves it complete, and it would make the procedure require lean-elpi.

**Decision.** Each round joins every rule body against the closure (`joinBody`), keeps the instances whose guards check, and records each new triple with its rule and premises. Every triple is over the universe of the data's subterms and the rules' head constants (`saturate_subset_universe`), and a round before the fixpoint adds a triple, so the fuel suffices (`saturate_fixpoint`). Semi-naive rounds were left for a later, faster version proven equal to this one.

**Consequences.** `saturate_sound`, `saturate_closed` and `saturate_fixpoint` hold with no budget. The RDFS closure of the pet ontology contains every triple of the Elpi closure (218), and a 50-class `rdfs:subClassOf` cycle saturates in well under a second compiled.

- motivated_by:: [[decisions#Elpi finds, Lean checks]]
- motivated_by:: [[decisions#Fast trusted code proven equal to its specification]]
- introduced_by:: [[changes#add-rdfs-decision-procedure]]

## A list-based candidate, with `Canonical.build` as fallback

The procedure first tries `cand C_m`, a list presentation whose sorts are the terms of the closure, and falls back to the unchanged `Canonical.build C_m`.

**Context.** The completeness proof reads the sorts, flags and `IEXT` of the candidate, and `build` is a `do` block over hash maps with per-key triple sorts and value overrides.

**Decision.** `cand C` numbers `sortTerms C`, the seven representatives and then every other term at a position of `C`. Every sort is a resource, a sort is a property when it is a predicate or typed `rdf:Property`, `IEXT` is the image of `C`, and the triple-sort table is empty. `ext_iff` makes `IEXT` membership equal to membership in `C`, so each RDF and RDFS condition is one rule of the closure (`RDFFacts.rdfSorts`, `RDFSFacts.rdfsSorts`). Restating `build` as named pure functions with byte-identical output was rejected as the harder proof. Using `cand` alone was rejected: the W3C negative tests with triple terms, outside the fragment, would become UNKNOWN.

**Consequences.** The model lemmas are about `cand`. A rejected `cand` costs one more check of `build` within the same budget. Recorded countermodels are unchanged.

- motivated_by:: [[decisions#Fast trusted code proven equal to its specification]]
- introduced_by:: [[changes#add-rdfs-decision-procedure]]

## A decision package beside the checker

The procedure and the `leanrdf-decide` tool live in the package `decide/`, which requires `leanrdf` and `leanrdf-check` and has no Elpi.

**Context.** `leanrdf-check` promises it never searches, and the core has no use for a saturation engine.

**Decision.** `decide/` reuses the checker's verdicts, reports and input readers. `leanrdf-decide` reports the verdict, the theorem and whether the input is in the fragment, tells `resource limit` (`--max-triples`, default 2²²; `--max-assignments`, default 10⁶) from `outside the fragment`, and with `--evidence` writes a version-2 certificate or countermodel that `leanrdf-check` checks on its own. CI greps the package's manifest for lean-elpi.

**Consequences.** An agent that only checks evidence installs the checker alone. The pure `decideEntailment` has no limits; `decideWithin` adds them, and a limit can only give UNKNOWN.

- motivated_by:: [[decisions#Layers as packages in one repository]] {weight: primary}
- introduced_by:: [[changes#add-rdfs-decision-procedure]]

## RDF/XML in the core package on its own XML reader

`LeanRDF.Xml` reads XML 1.0 with namespaces, and `LeanRDF.RdfXml.parse src base` builds a graph from it by RDF 1.1 XML Syntax §7, both hand-written in the core package.

**Context.** The W3C SPARQL subqueries and the OWL 2 test suite are RDF/XML, and the core read only N-Triples, N-Quads, Turtle and TriG.

**Decision.** `LeanRDF/Parse/Xml/Reader.lean` reads elements, attributes, character data, CDATA, comments, processing instructions, character references and the internal general entities of a `DOCTYPE`; external entities, external DTD subsets and parameter-entity references are rejected, and entity expansion is bounded. `LeanRDF/Parse/RdfXml/Parser.lean` resolves IRIs with `Turtle.resolve`, builds literals with the Core smart constructors, renames generated blank nodes to `genidN` avoiding document labels, checks `rdf:ID` uniqueness, and writes the XML literal of `parseType="Literal"` by exclusive canonicalization with comments. Rejected: the reader in `leanrdf-sparql` (`leanrdf-owl` does not require it), a `leanrdf-rdfxml` package (one more `require` for a parser like the four in core) and an external XML library.

**Consequences.** All 166 entries of the W3C RDF 1.1 RDF/XML suite and all 31 of the RDF 1.2 suite pass with empty skip lists, so no XML-literal simplification is recorded. `leanrdf-sparql` reads `.rdf` files. Attribute defaults declared in an internal subset are not applied.

- motivated_by:: [[decisions#Dependency-free core package]] {weight: primary}
- motivated_by:: [[decisions#Recursive-descent N-Triples parser]]
- motivated_by:: [[constraints#RDF/XML grammar]]
- motivated_by:: [[constraints#XML 1.0 and Namespaces in XML]]
- introduced_by:: [[changes#add-rdf-xml]]

## The version announcement gates RDF 1.2 in RDF/XML

The in-scope `rdf:version` decides two RDF 1.2 productions: `its:dir` is read from `1.2-basic`, `rdf:parseType="Triple"` from `1.2` or another value. Annotations are read in every document.

**Context.** In RDF/XML, `rdf:parseType="Triple"` already has an RDF 1.1 reading, so reading it always would change RDF 1.1 documents. RDF 1.2 XML Syntax §3.1 asks for an announcement; §6.2.26 lets a parser ignore annotations without one.

**Decision.** Without an announcement, or under `1.1`, `its:dir` and `its:version` are dropped and a `parseType="Triple"` property element is ignored with its content. Under `1.2-basic` or above, `its:dir` must be `ltr`, `rtl` or empty and `its:version` must be `2.0`. The first design also gated annotations and read an ungated `parseType="Triple"` as `Literal`; the W3C RDF 1.2 suite disagrees (`rdf12-xml-an-*` carry no announcement, `rdf12-xml-tt-01` expects the empty graph), and the test won.

**Consequences.** Every RDF 1.1 document of the W3C suite gives its RDF 1.1 graph, and every RDF 1.2 test passes.

- motivated_by:: [[constraints#RDF/XML grammar]] {weight: primary}
- amends:: [[decisions#Version announcements are hints]] {note: "RDF/XML gates its:dir and parseType Triple"}
- introduced_by:: [[changes#add-rdf-xml]]

## The dataset of a query is a pure function

`queryDataset D clauses graphs` builds the dataset of SPARQL 1.1 §13.2 from graphs already loaded, and `executeRows_answer` proves that the evaluator answers over it.

**Context.** `execute` replaced the dataset in a loop over a loader: no definition said which dataset §13.2 asks for, the evaluator theorem `runQuery_answer` held for a dataset nobody named, and a repeated `FROM NAMED` IRI gave a named graph with two renamed copies.

**Decision.** Loading and building are split. `loadGraphs` (IO, untrusted like every parser) reads each distinct clause IRI once. `queryDataset` (pure, `sparql/LeanRDFSparql/Dataset.lean`) keeps `D` when there is no clause; otherwise the default graph merges the distinct `FROM` graphs, the `k`-th renamed with `renameApart k` (label prefix `g{k}_`), and each distinct `FROM NAMED` IRI names its graph, renamed with an index after the `FROM` ones. `executeRows` runs `Eval.runQuery` on it, `executeWith` builds the query form purely, and `execute` is load-then-`executeWith`. Rejected: a theorem over `execute` with an IO loader (Lean cannot state it), and renaming by clause position (a repeated IRI would give two copies, against one graph per name).

**Consequences.** `queryDataset_nil`, `renameApart_injective`, `mem_defaultGraph_queryDataset`, `mem_graphNames_queryDataset`, `mem_namedGraph_queryDataset`, `namedGraph_queryDataset_iso` and `executeRows_answer` use only `propext`, `Classical.choice` and `Quot.sound`. A named graph exists only while it holds a triple, so `mem_graphNames_queryDataset` lists the non-empty `FROM NAMED` graphs. DESCRIBE reads the query dataset's default graph.

- motivated_by:: [[decisions#A proven reference evaluator for SPARQL]] {weight: primary}
- motivated_by:: [[constraints#SPARQL algebra]]
- motivated_by:: [[constraints#SPARQL datasets]] {weight: primary}
- motivated_by:: [[decisions#Axiom-clean library]]
- introduced_by:: [[changes#complete-sparql-datasets]]

## FROM resolves in the store first, then in files

`leanrdf-sparql query` loads a `FROM` or `FROM NAMED` graph from the `--location` dataset's named graph of that IRI, else from a `file:` IRI read by extension; any other IRI is an input error, exit 3.

**Context.** The command line passed no loader, so every query with `FROM` failed with `no loader`, and the differential run skipped the four W3C tests with dataset clauses.

**Decision.** `storeLoader D` is the command line's loader: a named graph of the store first, as oxilite resolves `FROM`; then a `file:` IRI through `loadDataset` (`.nt`, `.ttl`, `.rdf`, the default graph of `.nq` and `.trig`); otherwise an error naming the IRI. Relative IRIs resolve against the query base, `file://` plus the `--location` path, so `FROM <more.ttl>` finds a file beside the data. The differential run loads each clause's file into the oxilite store as a named graph with its IRI, and LeanRDF reads the same store with `storeLoader`. Rejected: dereferencing `http:` IRIs (network access in a reference tool) and files only (oxilite reads its store).

**Consequences.** The tool stays offline and deterministic, and every W3C SPARQL 1.1 evaluation test is compared with oxilite; the report says which tests had their graphs loaded as named graphs.

- motivated_by:: [[decisions#LeanRDF is the proof layer for oxilite]] {weight: primary}
- motivated_by:: [[constraints#SPARQL datasets]]
- motivated_by:: [[constraints#RFC 3986 reference resolution]]
- motivated_by:: [[decisions#The dataset of a query is a pure function]]
- introduced_by:: [[changes#complete-sparql-datasets]]

## SplitMix64 with per-case seeds

Every random choice of `leanrdf-fuzz` comes from SplitMix64, seeded per case from the run's seed, the case number and the format, so a case reruns by itself.

**Context.** A fuzzing failure is useful only if it can be repeated on another machine, alone, without the cases before it.

**Decision.** `LeanRDFFuzz/Rng.lean` implements SplitMix64 on `UInt64` (checked against the reference outputs for seed 0); case `k` starts from `mix(s + k·golden)`, the format salting the seed. The generator version is printed with every failure. Rejected: Lean's `IO.rand` (global state, not specified across versions) and one stream for the run (a case would depend on all before it).

- motivated_by:: [[decisions#LeanRDF is the proof layer for oxilite]] {weight: primary}
- introduced_by:: [[changes#add-differential-testing]]

## Canonical N-Quads as the comparison

The document oracle compares LeanRDF and oxilite by the RDFC-1.0 canonical N-Quads of the two datasets, so blank-node labels never cause a difference.

**Context.** oxilite returns its own blank-node labels, and both sides order quads differently.

**Decision.** Both datasets go through `Canon.canonicalNQuads` and are compared as strings; acceptance is compared first. Rejected: graph isomorphism by search (slower, and the core already proves canonicalization never merges blank nodes).

- motivated_by:: [[decisions#Digests over RDFC-1.0 canonical N-Quads]] {weight: primary}
- introduced_by:: [[changes#add-differential-testing]]

## oxilite through its command line

`leanrdf-fuzz` runs `oxilite load` and `oxilite query` in a fresh temporary store per case and reads the quads back as SPARQL JSON results; it never links oxilite.

**Context.** oxilite is the system LeanRDF is the proof layer for, and its command line is its contract.

**Decision.** Per case: `load --location DB --no-system-graphs --file case.<ext>`, then `query --no-system-graphs --results-format json` with one `UNION` query over the default and named graphs. A load error is a rejection; query errors whose message starts with a parse-error prefix are rejections, other errors are not compared. JSON, not TSV, because TSV writes numbers in Turtle short form. Outcomes can be recorded and replayed (`--record`, `--replay-oxilite`), so the tests need no oxilite. Rejected: a Rust harness over Oxigraph's parsers (a Rust build, and not oxilite).

- motivated_by:: [[decisions#LeanRDF is the proof layer for oxilite]] {weight: primary}
- introduced_by:: [[changes#add-differential-testing]]

## What counts as a failure

Each oracle has a fixed failure: a panic, a slow case or an unpositioned error; a self-consistency difference; an unclassified disagreement with oxilite; a certificate exit code outside its class.

**Context.** Fuzzing finds differences, and a difference with oxilite is not by itself a LeanRDF bug.

**Decision.** The table in `design.md` of the change is the contract. A disagreement with oxilite fails the run unless `fuzz/known-differences.tsv` classifies it (`leanrdf-bug`, `oxilite-difference`, `spec-ambiguity`, as in `sparql/diff-report.md`), keyed by the SHA-256 of the minimized case or by a text of one engine's outcome. A panic fails the run: the tool reruns itself with `LEAN_ABORT_ON_PANIC=1`.

- motivated_by:: [[decisions#Bounded input and bounded echo]] {weight: primary}
- motivated_by:: [[decisions#Recursive-descent N-Triples parser]]
- introduced_by:: [[changes#add-differential-testing]]

## Must-reject mutants by construction

Structural certificate mutants are built so that each must be rejected: a fact not in the graph, a forward premise, an unknown rule, a goal that is not a node, a fresh conclusion, a changed digest.

**Context.** A random byte change may leave a certificate valid, so it cannot demand exit 2.

**Decision.** Six structural mutants of a generated, accepted certificate each break one checked property and must exit 2; byte mutants only must stay within exits 0, 2 and 3, 5 seconds and 64 KiB of output. The goal mutant found that `leanrdf-check` accepted a query certificate whose goal names no node; it is rejected now.

- motivated_by:: [[decisions#Bounded input and bounded echo]] {weight: primary}
- introduced_by:: [[changes#add-differential-testing]]

## A strict JSON parser as the reader's oracle

A byte mutant that `leanrdf-check` accepts must also be accepted by Python's `json.loads` with duplicate keys and non-finite numbers refused, and by the in-process check.

**Context.** The certificate reader must not accept what is not JSON, and a lenient reader is a classic way for two tools to read one file differently.

**Decision.** `python3 -I -c` with an `object_pairs_hook` that refuses duplicate keys and a `parse_constant` that refuses `NaN` and `Infinity` judges each accepted byte mutant; `Certificate.parse` and `checkRegime` run in process on the same bytes. Rejected: a second JSON parser in Lean (it would share the first one's blind spots).

- motivated_by:: [[decisions#Bounded input and bounded echo]] {weight: primary}
- introduced_by:: [[changes#add-differential-testing]]

## oxilite weekly, the rest on every push

The push job runs the corpus replay, 1,000 self-consistency cases per document format and 2,000 certificate cases in at most 15 minutes; the oxilite run is weekly, cached and limited to 60 minutes.

**Context.** Building oxilite needs Rust and takes minutes; push CI must stay fast and deterministic.

**Decision.** The `fuzz` job of `ci.yaml` runs `lake test` in `fuzz/` with seed `0x1EAF`; `fuzz-oxilite.yaml` builds oxilite at `fuzz/OXILITE_REV` (cached), runs `scripts/fuzz.sh` with the week as seed and uploads the report and corpus.

- motivated_by:: [[decisions#Layers as packages in one repository]] {weight: primary}
- introduced_by:: [[changes#add-differential-testing]]

## Minimization

A failing input is minimized by delta debugging over lines, then tokens, then characters, keeping the same oracle and the same kind of message on both sides.

**Context.** Short cases are easier to classify, and the SHA-256 of a minimized case is a stable key.

**Decision.** `LeanRDFFuzz/Minimize.lean` runs ddmin with a budget of 400 checks; a candidate is kept only if the same oracle still fails with the same outcome classes and message kinds (messages without digits and quoted text), so minimization does not wander to another difference.

- motivated_by:: [[decisions#Recursive-descent N-Triples parser]] {weight: primary}
- introduced_by:: [[changes#add-differential-testing]]

## A fuzz package

The fuzzer is its own Lake package, `fuzz/` (`leanrdf-fuzz`), requiring `leanrdf`, `leanrdf-sparql` and `leanrdf-check` by path; no trusted tool carries fuzzing code.

**Context.** The fuzzer needs the parsers, SPARQL and the certificate checker; `check/` must not require SPARQL.

**Decision.** A new package beside the others; the SPARQL answer comparison it shares with `SparqlTests` moved into `sparql/LeanRDFSparql/Compare.lean` so that `sparql/` does not depend on `fuzz/`.

- motivated_by:: [[decisions#Layers as packages in one repository]] {weight: primary}
- introduced_by:: [[changes#add-differential-testing]]

## A list checker for the kernel beside the hash-set checker

`LeanRDF.Cert.Kernel` has `checkK`, `checkQueryK` and `checkClashK`: the checker over `List Triple`, with `Option` and `Bool` results, so that `decide +kernel` can evaluate it.

**Context.** `Graph` is a hash set, and the kernel cannot reduce `String.hash`, so every concrete theorem needed `native_decide`, and with it the compiler as a trusted component.

**Decision.** A second copy of the checker for concrete proofs: membership by `List.contains` under the derived `DecidableEq Triple`, accepted conclusions as a list, the mapping as `Certificate.mu`, no error strings. Rejected: a kernel-reducible `Graph` (every graph proof and indexed checker would change), a structural `Hashable` instance (it changes every hash set), and `Except String` results (the kernel would build every message).

**Consequences.** About 100 lines more checker, used only by proofs about literals. "No kernel-reducible checker in v0.x" no longer holds.

- motivated_by:: [[constraints#String hash is opaque to the kernel]] {weight: primary}
- amends:: [[decisions#Axiom-clean library]] {since: "shrink-trusted-base"}
- introduced_by:: [[changes#shrink-trusted-base]]

## Kernel soundness by refinement

The kernel checker has no soundness proof of its own: `checkK_ok`, `checkQueryK_ok` and `checkClashK_ok` prove it accepts only what the compiled checker accepts on `Graph.ofList`.

**Context.** The soundness theorems an auditor reads are `check_sound`, `checkQuery_sound` and their regime forms. A second proof of the same semantics would double what has to be read and let the two checkers drift.

**Decision.** `checkK_sound`, `checkQueryK_sound` (`_rdf`, `_simple`) and `checkRegimeK_sound` are corollaries of the existing theorems through the refinement lemmas, proven node by node. Under `owl` and `el` the kernel checks with the fixed rule list, not with `Regime.rulesFor` (`add-list-rule-expansion`), whose list detection runs over hash sets; `checkRegimeK_sound` uses `Derives.owl_sound_graph` and `el_sound_graph` there, and a certificate with a list rule is not small. Rejected: a direct proof to `Derives`, and an equivalence; the converse is tested on the corpus instead (`check/CheckTestsMain.lean`).

**Consequences.** The existing theorems keep their statements and axioms; the new ones use only `propext`, `Classical.choice` and `Quot.sound`.

- motivated_by:: [[decisions#Fast trusted code proven equal to its specification]] {weight: primary}
- introduced_by:: [[changes#shrink-trusted-base]]

## Kernel-safe guards only

`Guard.kernelSafe` holds for `stringLiteral`, `langLiteral` and `dirLangLiteral`; the kernel checker rejects a node whose rule has any other guard.

**Context.** `containerMembership` calls `containerIndex?` (`String.drop`, `String.toNat?`) and `illTypedString` calls `Xsd.isStringLexical`; neither reduces in the kernel. The three safe guards only match a term and compare an IRI.

**Decision.** Reject rather than get stuck: a node whose rule has an unsafe guard makes `checkNodeK` return `none`, so `decide +kernel` proves `false` instead of failing to reduce. Guards added later are not kernel-safe until a test shows they reduce.

**Consequences.** Container-rule and datatype-clash certificates (`Tests/Entailment/FullRules.lean`, `Tests/Cert/Clash.lean`) stay on `native_decide` with the reason `guard`.

- motivated_by:: [[constraints#String slicing is opaque to the kernel]] {weight: primary}
- introduced_by:: [[changes#shrink-trusted-base]]

## Small certificates by fixed bounds

`Certificate.isSmallK rules gl ql c`: at most 64 data triples, 8 query triples and 32 nodes, and every rule used kernel-safe. Measured to keep each kernel proof well under 10 seconds.

**Context.** A slow kernel proof slows the whole build, and its failure ("deep recursion", a timeout) says nothing about the certificate. `--emit-lean` needs a rule for when to write a kernel theorem.

**Decision.** Fixed bounds, measured first on Lean 4.37.0-rc1: `rdfs11` chains of 5, 17, 33, 65 and 129 nodes take 0.05, 0.15, 0.4, 1.3 and 4.3 s of kernel time under `rdfsRules` and `owlELRules`; at the bounds, with a `stringLiteral` guard under `owlELRules`, the whole test file takes 1.6 s. The rule list is an argument because kernel safety belongs to the rule a node names.

**Consequences.** A certificate over the bounds keeps `native_decide` with the reason `size`, and `--emit-lean` writes no replay for it.

- motivated_by:: [[constraints#Lean toolchain 4.37]] {weight: primary}
- motivated_by:: [[constraints#String slicing is opaque to the kernel]] {weight: secondary}
- introduced_by:: [[changes#shrink-trusted-base]]

## decide +kernel for concrete proofs

Tests prove facts about literal certificates with `checkQueryK_sound (by decide +kernel)`; every remaining `native_decide` carries a `-- native: <reason>` comment that `scripts/native_decide.py` checks.

**Context.** On Lean 4.37.0-rc1 each `native_decide` adds an axiom `<decl>._native.native_decide.ax_N_M`. Plain `decide` reduces with the elaborator first, which is slower and can fail where the kernel succeeds.

**Decision.** `decide +kernel` asks the kernel to evaluate the Boolean check; the result depends on the three standard axioms only. The reasons for keeping `native_decide` are fixed: `hash-index`, `parsed-data`, `guard`, `string-op`, `size`. No library file may use it.

**Consequences.** `g_entails_q`, the proposition theorems and the kernel-safe OWL theorems, clash theorems included, are axiom-clean; 21 `native_decide` uses remain, each with a reason.

- motivated_by:: [[constraints#Lean toolchain 4.37]] {weight: primary}
- motivated_by:: [[decisions#Axiom-clean library]] {weight: secondary}
- introduced_by:: [[changes#shrink-trusted-base]]

## Kernel replay of recorded certificates

`leanrdf-check --emit-lean OUT.lean` writes an accepted small certificate as Lean literals with a kernel theorem; `check/CheckTests/Kernel/` holds one per small accepted corpus certificate.

**Context.** The parsers are `partial`, so the kernel cannot read `pets.nt`. A kernel theorem can only be about a literal.

**Decision.** The emitter writes the data, the query and the certificate as literals, a theorem by `checkRegimeK_sound (by decide +kernel)`, a `#print axioms` pin, and `#guard`s that the literals have the triples of the files (`include_str`). The kernel never verifies an envelope: its digests are SHA-256 over RDFC-1.0. `scripts/emit-kernel.sh` regenerates the directory; the `check` CI job fails on a diff.

**Consequences.** Every small corpus certificate (nine today) is checked twice, once by the compiled checker and once by the kernel. The `#guard`s run compiled code and are not part of the theorem; the emitter is untrusted, and a wrong emitter yields a theorem about other data, which they catch.

- motivated_by:: [[decisions#Fast trusted code proven equal to its specification]] {weight: secondary}
- motivated_by:: [[constraints#String hash is opaque to the kernel]] {weight: primary}
- introduced_by:: [[changes#shrink-trusted-base]]

## Guards and triple terms as Datalog facts

`toDatalog` exports every rule: guards become atoms over one predicate per guard kind, triple-term patterns become `tt/4` atoms, both backed by facts, and graph triples hang from `graph()`.

**Context.** Datalog has no function terms and CertifyingDatalog has no guards, so the export dropped every guard and the six Grdfs14 rules. Its `-g` validation also accepts any vertex without predecessors (universal database).

**Decision.** One unary predicate per guard kind, with a fact for every term the guard accepts; `tt(c, s, p, o)` for every triple term, a fresh variable for each triple-term pattern over variables, reused in the head. Every graph triple is `triple(s, p, o) :- graph()`, and fact and axiom nodes have the predecessor `graph()`, so a fake fact matches no rule. The facts are computed by exporter code, which is acceptable because the export is not part of the trusted base.

A guard with parameters gets one predicate per parameter (`valueIn_integer/1`, `containsIllTyped_integer/1`, `valueCompare_lt/2`); the facts of a guard kind that only the exported rules use are computed for those rules, over every assignment of the guard's variables to the terms of the graph and the certificate.

**Consequences.** CertifyingDatalog checks the same rules as LeanRDF's checker, Grdfs14 included; no rule of `rdfsRules`, `owlRules` or `owlELRules` is left out.

- motivated_by:: [[decisions#Own certificate format with a Datalog export]] {weight: primary}
- motivated_by:: [[constraints#RDF 1.2 entailment patterns]] {weight: secondary}
- introduced_by:: [[changes#shrink-trusted-base]]

## CertifyingDatalog on its own toolchain in CI

The `datalog` CI job builds CertifyingDatalog at the commit pinned in `crosscheck/datalog/REV`, with Mathlib, and checks every certificate of `check/CheckTests/data/datalog.tsv` against its expected outcome.

**Context.** CertifyingDatalog needs Mathlib and its own Lean toolchain (4.36.0 at `04182ba`). A Lake `require` would pull both into every user's build.

**Decision.** No package requires it. `leanrdf-datalog` (in `check/`, not a default target) writes the exports; `crosscheck/datalog/run.sh` clones, fetches the Mathlib cache and builds; `check-corpus.sh` runs `certifyingDatalog -g` on each `agree` and `reject` row, checks that the list covers the corpus, and prints the certificate, the export and the output on a disagreement. The job is cached and has a 60-minute limit.

**Consequences.** LeanRDF never depends on the second checker. A disagreement fails CI and is a bug in the exporter, in LeanRDF's checker or in CertifyingDatalog; each is investigated, never silenced. CertifyingDatalog checks derivations, not that the conclusions cover the query.

- motivated_by:: [[constraints#CertifyingDatalog needs Mathlib]] {weight: primary}
- motivated_by:: [[decisions#Dependency-free core package]] {weight: secondary}
- introduced_by:: [[changes#shrink-trusted-base]]

## The manifest is generated from the environment

`leanrdf-trust manifest` imports every proven package with its test library and reads each axiom list with `Lean.collectAxioms`, the function `#print axioms` runs; nothing in the manifest is written by hand.

**Context.** The axioms of the main theorems were pinned in 61 `#print axioms` checks across 16 test files, and the `perf/10x` audit listed its 17 theorems by hand, once. The message format of `#print axioms` is not an interface.

**Decision.** `trust/TrustAll.lean` imports every module of the eight proven packages' libraries and test libraries; the generator loads it with `importModules` (`loadExts := true`, so the per-module axiom tables are read) and writes `trust-manifest.json`: theorems with axioms, `native_decide` dependencies, trusted executables with source digests, toolchain, package versions, `lake-manifest.json` digests, the commit and the simplifications. It is checked against `trust/manifest.schema.json`.

**Consequences.** The manifest says what `#print axioms` says. A module missing from `TrustAll` fails the run, so the import list cannot fall behind.

- motivated_by:: [[decisions#Axiom-clean library]] {weight: primary}
- motivated_by:: [[constraints#native_decide adds an axiom per use]] {weight: secondary}
- introduced_by:: [[changes#add-trust-manifest]]

## A declared list of main theorems

`trust/theorems.json` lists the theorems LeanRDF claims, each with its package, a one-line claim and the requirement it implements; the run fails when a name does not resolve to a theorem of its package.

**Context.** Every theorem of the library would bury the claims among thousands of lemmas, and `implements` edges sit on helper lemmas too.

**Decision.** 78 entries: the 17 theorems of the comparator run, every theorem pinned in an `Axioms.lean`, and the clash, countermodel, kernel, gate and decision-procedure theorems. Adding a theorem is one entry. Theorems of changes not yet merged are added with them.

**Consequences.** The list is the project's claim and is reviewed like code. A theorem nobody lists is still covered by the library axiom check.

- motivated_by:: [[decisions#Axiom-clean library]] {weight: primary}
- introduced_by:: [[changes#add-trust-manifest]]

## native_decide found by its axioms

A declaration depends on `native_decide` when one of its axioms has the name components `_native` and `native_decide`, or is `Lean.ofReduceBool`; the manifest lists each such public declaration with its `-- native:` reasons.

**Context.** Text search counts docstrings and comments (`checkQueryB`'s docstring mentions the tactic) and misses indirect uses: `pets_not_tom_dog_rdf` uses `pets_not_tom_dog`.

**Decision.** Every declaration of every project module, library and test, is scanned through its axioms. The reason is read from the comment above the use inside the declaration the axiom is named after, as `scripts/native_decide.py` reads it.

**Consequences.** 19 declarations today, indirect ones included, each with its module, line and reason.

- motivated_by:: [[constraints#native_decide adds an axiom per use]] {weight: primary}
- motivated_by:: [[decisions#decide +kernel for concrete proofs]] {weight: secondary}
- introduced_by:: [[changes#add-trust-manifest]]

## Library code uses the three axioms only

Every declaration of a library module of a proven package may depend only on `propext`, `Classical.choice` and `Quot.sound`; the `trust` job fails on `sorryAx`, a `native_decide` axiom or a user `axiom` and names each.

**Context.** The pins check samples. A helper lemma with `sorry` would be found only if a pinned theorem used it.

**Decision.** The check runs over all library declarations (13 673 project declarations are read in well under a second). Test modules are exempt. The check is a function of the declarations and their axioms, tested on a fixture library with a `sorry` and a `native_decide`.

**Consequences.** The rule of [[decisions#Axiom-clean library]] is checked over the whole library, not over 61 samples.

- motivated_by:: [[decisions#Axiom-clean library]] {weight: primary}
- introduced_by:: [[changes#add-trust-manifest]]

## A lock for the axiom part only

`trust/manifest.lock.json` holds the theorems with their axioms and the `native_decide` declarations with their reasons, sorted; the `trust` job fails on any difference and prints it.

**Context.** Digests, the commit, line numbers and claims change with unrelated edits; a lock of the whole manifest would change with every commit.

**Decision.** The lock keeps name, package, axioms and `clean` per theorem, and name, module, axioms and reasons per `native_decide` declaration. `--update-lock` rewrites it. The generator writes it with sorted keys and two-space indentation; the comparison is by entries.

**Consequences.** A change of trust shows in review as a diff of one small file, for example `~ theorems X: axioms [..] -> [.., sorryAx]`.

- motivated_by:: [[decisions#Axiom-clean library]] {weight: primary}
- introduced_by:: [[changes#add-trust-manifest]]

## Hand pins stay

The `#print axioms` pins under `#guard_msgs` stay in the test files, and the `trust` job checks that each agrees with what `collectAxioms` reports; a pin in an `Axioms.lean` must name a listed theorem.

**Context.** Without pins, only the `trust` job, which builds every package, would see an axiom change; a package's own `lake test` would not.

**Decision.** The generator reads every `info:` docstring of `#guard_msgs` in the test libraries that names `'X' depends on axioms: [..]` and compares it with `collectAxioms X`.

**Consequences.** Pins fail fast in the package that changed; the manifest gives the overview; neither can drift from the other.

- motivated_by:: [[decisions#Axiom-clean library]] {weight: primary}
- introduced_by:: [[changes#add-trust-manifest]]

## Source digests per executable

For each trusted executable (`leanrdf-check`, `-sparql`, `-shacl`, `-sg`, `-gate`) the manifest lists every project source file its root module imports, with its SHA-256, and one digest over their `sha256sum` lines.

**Context.** Binary digests depend on the machine and the C compiler; a digest of the whole repository says nothing about one tool.

**Decision.** The generator follows `import` lines from `CheckMain`, `SparqlMain`, `ShaclMain`, `SgMain` and `GateMain` within the project and hashes with `LeanRDF.Canon.sha256`. Each entry also names the main theorems its verdicts stand for. The `trust` job compares five digests with `sha256sum`.

**Consequences.** An auditor can rebuild from the listed sources and compare; the unproven SHA-256 code is tested against coreutils on every run.

- motivated_by:: [[constraints#SHA-256 (FIPS 180-4)]] {weight: primary}
- motivated_by:: [[decisions#Elpi finds, Lean checks]] {weight: secondary}
- introduced_by:: [[changes#add-trust-manifest]]

## A trust package above the proven packages

The generator is its own Lake package, `trust/` (`leanrdf-trust`), requiring the eight proven packages by path and not `leanrdf-elpi`; nothing requires it.

**Context.** In `check/` it would make the small trusted tool require SPARQL, SHACL, statements and gate.

**Decision.** `trust/` requires `leanrdf`, `-owl`, `-sparql`, `-shacl`, `-statements`, `-check`, `-gate` and `-decide`. Test modules read their data relative to their own package, so `scripts/trust-prebuild.sh` builds each test library in its own directory before `trust/` is built.

**Consequences.** Only users of `leanrdf-trust` build every package; the `trust` CI job does.

- motivated_by:: [[decisions#Layers as packages in one repository]] {weight: primary}
- motivated_by:: [[constraints#Lake requires per package]] {weight: primary}
- introduced_by:: [[changes#add-trust-manifest]]

## Comparator configuration from the list

`leanrdf-trust comparator --out DIR` writes each package's `comparator.json` from `trust/theorems.json`, in the layout of `docs/perf-10x/paranoid/comparator/`; the challenge modules stay hand-written.

**Context.** The paranoid comparator run of `perf/10x` named its 17 theorems in hand-written configurations.

**Decision.** `theorem_names` are the `Challenge` copies (`LeanRDF.Cert.Challenge.checkQuery_sound`) of the listed theorems of the package; `permitted_axioms` are `propext`, `Quot.sound`, `Classical.choice`. The run is on demand, not in CI.

**Consequences.** The comparator run and the manifest claim the same theorems.

- motivated_by:: [[decisions#Axiom-clean library]] {weight: secondary}
- introduced_by:: [[changes#add-trust-manifest]]

## Canonicity proven where first-degree hashes are distinct

`canonicalNQuadsWith_iso` proves that isomorphic datasets get equal canonical N-Quads when distinct blank nodes have distinct first-degree hashes (`FirstDegreeDistinct`).

**Context.** Digests are SHA-256 of the canonical N-Quads, and two parties with isomorphic data must agree on them. Hash N-Degree Quads (§4.8) is a `partial def`, so nothing can be proven about what it returns.

**Decision.** On the fragment every hash group has one blank node, step 4 of §4.4.3 issues every label in hash order and step 5 does nothing (`canonicalLabelsWith_distinct`, for every work limit). An isomorphism keeps first-degree signatures (`firstDegreeSignature_iso`), so the issue order of the copy is the image of the original's, and `swapsFor_apply_get` sends both `i`-th nodes to `c14n i`. `Dataset.digest_iso` and `Graph.digest_iso` follow. A proof for the whole algorithm, and one for an idealized model of it, were rejected: the first needs a total `hashNDegree` and is research-sized, the second leaves the code that computes digests unproven.

**Consequences.** Canonicity is proven for 33 of the 64 W3C evaluation tests and tested beyond. Datasets with a non-trivial automorphism are outside the fragment.

- motivated_by:: [[decisions#RDFC-1.0 written in the core, with an isomorphism theorem]] {weight: primary}
- motivated_by:: [[decisions#Digests over RDFC-1.0 canonical N-Quads]]
- motivated_by:: [[decisions#Fast trusted code proven equal to its specification]]
- introduced_by:: [[changes#prove-rdfc-canonicity]]

## No hash assumption on the fragment; injectivity as a hypothesis of the corollary

`canonicalNQuadsWith_iso` holds for every function `String → String`; only `canonicalNQuadsWith_iso_of_signatures` assumes that the hash tells the input's signatures apart, as a hypothesis.

**Context.** SHA-256 maps an infinite set to a finite one, so no statement that it is injective is true, and `Canon.sha256` is tested against the NIST vectors, not proven.

**Decision.** The fragment is stated by the hashes themselves, so a hash is only used as a function. The corollary states the fragment by distinct first-degree signatures and takes injectivity of the hash on those finitely many strings as a hypothesis. An `axiom` that SHA-256 is injective was rejected as false, and computational collision resistance has no meaning in Lean.

**Consequences.** No pinned axiom list grows. For a concrete dataset `firstDegreeDistinct Canon.sha256 d` is decidable, so the main theorem applies with no hypothesis at all.

- motivated_by:: [[decisions#Canonicity proven where first-degree hashes are distinct]] {weight: primary}
- motivated_by:: [[decisions#Digests over RDFC-1.0 canonical N-Quads]]
- motivated_by:: [[decisions#RDFC-1.0 written in the core, with an isomorphism theorem]]
- motivated_by:: [[decisions#Fast trusted code proven equal to its specification]]
- introduced_by:: [[changes#prove-rdfc-canonicity]]

## Steps 2 to 4 of RDFC as pure functions

Steps 2 to 4 of §4.4.3 are named pure functions (`bnodeQuads`, `firstDegreeHashes`, `hashGroups`, `uniqueByHash`), and step 5 is `issueShared`, with the code unchanged.

**Context.** The canonicity proof reads what steps 2 to 4 compute. Proofs about `for` loops depend on how `do` notation elaborates, which changes between Lean releases.

**Decision.** Each function folds over a list or array into a `Std.HashMap`, and `bnodeQuads_spec`, `firstDegreeHashes_spec` and `hashGroups_spec` state its result through `datasetBNodes`, `firstDegreeSignature` and `firstDegreeHash`. Step 3 takes the outputs of step 2, and step 4 issues with `Issuer.issueFresh`, which skips the lookup that always missed there. Keeping the loops beside a separate specification was rejected as doubled code.

**Consequences.** The W3C suite, the scenario tests, two digests recorded before the change and the certificate corpus are byte-identical.

- motivated_by:: [[decisions#Fast trusted code proven equal to its specification]] {weight: primary}
- motivated_by:: [[decisions#RDFC-1.0 written in the core, with an isomorphism theorem]]
- motivated_by:: [[decisions#Digests over RDFC-1.0 canonical N-Quads]]
- introduced_by:: [[changes#prove-rdfc-canonicity]]

## The fragment as a Boolean the tools can report

`firstDegreeDistinct hash d : Bool` decides `FirstDegreeDistinct hash d` (`firstDegreeDistinct_iff`), and the W3C driver prints how many evaluation tests are in the fragment.

**Context.** A reader needs to know how much of the suite the proof covers, and a test needs to apply the theorem to a concrete dataset.

**Decision.** The Boolean checks that the first-degree hashes of `datasetBNodes d` have no duplicate. The W3C driver compares its count, 33 of 64, with the recorded one. Tests decide it by `native_decide`, never the library. `firstDegreeDistinct_iso` makes the fragment closed under isomorphism. A field in digests or envelopes saying whether canonicity is proven was rejected: it would change the envelope format, and a digest is not more correct for being in the fragment.

**Consequences.** The envelope format is unchanged. The check costs a scan of the quads per blank node, which is fine for test and certificate sizes.

- motivated_by:: [[decisions#Canonicity proven where first-degree hashes are distinct]] {weight: primary}
- motivated_by:: [[decisions#Fast trusted code proven equal to its specification]]
- motivated_by:: [[decisions#RDFC-1.0 written in the core, with an isomorphism theorem]]
- motivated_by:: [[decisions#Digests over RDFC-1.0 canonical N-Quads]]
- introduced_by:: [[changes#prove-rdfc-canonicity]]

## Recursive shapes by the well-founded violation fixpoint

`readSchema` reads recursive shapes graphs, and `Typing` gives each focus node and shape `conforms`, `violates` or `undetermined`: the well-founded fixpoint of the violation operator.

**Context.** SHACL §3.4 leaves recursion to implementations, and agent memories have recursive shapes, such as a `ex:reportsTo` chain of staff. The tree validator rejected them.

**Decision.** `violOp G Σ V W` is the set of pairs that violate a shape when positive references read violations from `V` and negative ones from `W`; it is monotone in `V` and antitone in `W` (`violOp_mono`, `violOp_anti`). `stable W` is its least fixpoint in `V`, `certain` the least fixpoint of `stable ∘ stable` and `possible` is `stable certain`, as in approximation fixpoint theory. Least violations make a positive cycle conform. Each reference occurrence has a polarity, and `stratify?` decides whether no cycle passes a negative or mixed edge. The Kripke–Kleene fixpoint was rejected because it leaves `S sh:node S` undetermined; the stable-model semantics was rejected because a stable model need not exist or be unique. On tree shapes the typing is two-valued and equals `Conforms` (`typing_ofShapes`); on a stratified schema it is total (`typing_total_of_stratified`).

**Consequences.** Every shapes graph gets a report; some focus nodes are undetermined (`S sh:not S`). oxilite (rudof) reports a node that knows only itself as violating, where LeanRDF's typing conforms ([[simplifications#Recursive shapes by a chosen fixpoint semantics#Oxilite on a self-loop]]).

- motivated_by:: [[constraints#SHACL Core]] {weight: primary}
- motivated_by:: [[constraints#Approximation fixpoint theory for recursive SHACL]]
- motivated_by:: [[decisions#SHACL Core with a validator proven against its semantics]]
- amends:: [[decisions#SHACL Core with a validator proven against its semantics]] {since: "add-shacl-recursion", note: "a recursive shape is a read error only for readShapes; readSchema reads it"}
- introduced_by:: [[changes#add-shacl-recursion]]

## Schemas beside trees

Recursive shapes are a second representation, `Schema`, with references as indices, beside the tree `Shape`; `Conforms`, `validate` and their theorems are unchanged.

**Context.** `Shape` holds the shapes it refers to, so it cannot be cyclic, and every theorem of the tree validator, the gate's included, is stated over it.

**Decision.** `RShape` and `RComponent` mirror `Shape` and `Component` with `Nat` references, and `Schema` is an array of them. `Schema.ofShapes` flattens tree shapes post-order, and `schemaConforms_ofShapes` proves `SchemaConforms G (Schema.ofShapes S) ↔ DataConforms G S` by induction on the tree through the relation `Schema.Rep`. Changing `Shape` to hold indices was rejected: every theorem and user of `Shape` would change, and `validate_conforms` would keep its name with another meaning.

**Consequences.** Two validators run on every W3C test and agree; the old guarantees hold on every non-recursive shapes graph through `typing_ofShapes` and `violationR_ofShapes`.

- motivated_by:: [[decisions#SHACL Core with a validator proven against its semantics]] {weight: primary}
- motivated_by:: [[decisions#Axiom-clean library]]
- introduced_by:: [[changes#add-shacl-recursion]]

## A finite domain for the computation

`validateSchema` computes the typing on the pairs the focus pairs reach through the pairs a violation reads, which lie in the terms of the graph and the target nodes crossed with the shape indices.

**Context.** `Typing` quantifies over every term, and a least fixpoint over an infinite set cannot be iterated.

**Decision.** `universeX` closes the focus pairs under `depsX`, each value node with each referenced shape. A value node is the focus node or a term of the graph (`ValueNode.ends`), so the closure stays in a finite set and `closureL` reaches it. On a closed set the operators read only the set (`violOp_local`), so each least fixpoint restricted to it is the restriction of the least fixpoint (`lfp_onU`), and iterating from the empty set until the count stops growing computes it (`lfpB_spec`). The schema's fixpoints are materialized as hash sets of pairs. Iterating over every term and every shape was rejected as slower on `shacl-shacl` without making the proof simpler.

**Consequences.** `typingB_eq` proves the computed typing equal to `Typing` for every pair; `validateSchema` on the self-validating `shacl-shacl` test takes a fraction of a second.

- motivated_by:: [[decisions#Fast trusted code proven equal to its specification]] {weight: primary}
- motivated_by:: [[decisions#Axiom-clean library]]
- introduced_by:: [[changes#add-shacl-recursion]]

## Undetermined is a third outcome, not a violation

A focus node whose typing is undetermined is listed apart from the results, as `lrsh:UndeterminedResult`, and makes the report not conform; the exit code is 1 as for a violation.

**Context.** No component is known to fail at an undetermined node, and no conformance is known either. `LeanRDF.Check.Verdict.exitCode` fixes 4 as `inconsistent` for every tool.

**Decision.** `SchemaReport` has `results` and `undetermined`, and conforms only when the typing conforms at every focus pair (`validateSchema_conforms`); the undetermined list is exact (`validateSchema_undetermined`). The Turtle report writes `lrsh:reason "violation"` or `"undetermined"` on the report node, with `lrsh:` = `https://volland.github.io/rdf-lean/ns/shacl#`. Reporting an undetermined node as a `sh:ValidationResult` was rejected because `validateSchema_sound` would be false; treating it as conforming was rejected because conformance would no longer be a theorem; a new exit code was rejected for the verdict vocabulary.

**Consequences.** Each outcome stays a theorem. Results are reported only at focus nodes that certainly violate, each a `ViolationR` (`validateSchema_sound`).

- motivated_by:: [[decisions#SHACL Core with a validator proven against its semantics]] {weight: primary}
- motivated_by:: [[decisions#One verdict vocabulary for every tool]]
- introduced_by:: [[changes#add-shacl-recursion]]

## The gate rejects undetermined focus nodes

The gate validates the post-state against a `Schema` read with `readSchema`, and an undetermined focus node rejects the write with exit 1, listed among the reasons with its shape.

**Context.** An admitted write stands for a theorem, and the gate's shapes were trees.

**Decision.** `Input.schema : Schema`, `Checks.report` is `validateSchema`'s report, and `Rejection.undetermined` lists the undetermined focus nodes with their shape node. `admit_conforms` proves `SchemaConforms`, `admit_conforms_shapes` gives `DataConforms G S` when the schema is `Schema.ofShapes S`, and `reject_sound` proves every result a `ViolationR`. Admitting with a warning was rejected: the admission would no longer stand for conformance.

**Consequences.** Recursive shapes such as a `ex:reportsTo` chain of staff can gate a memory; the recorded `examples/write-gate/` outputs are unchanged.

- motivated_by:: [[decisions#Admission is a pure function with theorems]] {weight: primary}
- motivated_by:: [[decisions#SHACL Core with a validator proven against its semantics]]
- introduced_by:: [[changes#add-shacl-recursion]]

## Full conditions as a separate structure

`OWLCondsFull` transcribes OWL 2 RDF-Based Semantics §5.1–§5.6 and §5.8–§5.15 beside `OWLConds`, one structure per subsection and one field per table row.

**Context.** `OWLConds` holds only the conditions the rules use, some of them as rule-shaped consequences of an "iff". A reviewer could not compare it with the specification table by table.

**Decision.** Each subsection is a structure (`Full.Universe` … `Full.NPA`) whose fields quote their rows. An "iff" row is one `↔`, a sequence is `ListOf`, and a set `{x | …}` ranges over `IR`. The existence rows of §5.10 and §5.15 are included. The two `owl:onProperties` rows are read for one property, because no element denotes a tuple. `DInterp.IsOWLFull` and `Graph.OWLFullEntails` quantify over it. Strengthening `OWLConds` itself was rejected because every rule proof and model would grow. A flat structure of about 150 fields was rejected because it cannot be reviewed table by table.

**Consequences.** The rule side keeps its small interface, and one theorem joins the two.

- motivated_by:: [[decisions#OWL 2 RL as sound rules over a subset of the RDF-Based conditions]] {weight: primary}
- motivated_by:: [[decisions#Layered interpretations with a core]]
- introduced_by:: [[changes#complete-owl-conditions]]

## The full conditions imply the rule conditions

`OWLCondsFull.toOWLConds` proves every field of `OWLConds` from the full conditions of an RDFS interpretation, so every OWL soundness theorem holds for the full semantics.

**Context.** The claim that each field of `OWLConds` follows from §5 was an argument in a docstring.

**Decision.** One lemma per field, most a projection of a row, the rule-shaped ones (`domain_sub`, `eqProp_of_sub`, `maxCard1`, …) from the extensional rows and `AtMost`. `Graph.OWLEntails.toFull`, `checkRegime_owl_full` and `checkRegimeClash_owl_full` lift the existing theorems without changing a verdict. The proof found one field that did not follow: `OWLConds.avf` put every element satisfying the condition into the restriction, also elements outside `IR`, so it is now stated for `x ∈ IR` and its three rules are re-proven.

**Consequences.** A wrong field of `OWLConds` can no longer hide behind the docstring.

- motivated_by:: [[decisions#Regimes as a closed inductive with a soundness theorem]]
- introduced_by:: [[changes#complete-owl-conditions]]

## Counting through lists of distinct values

`#{y | ⟨x, y⟩ ∈ IEXT(p)} ≤ n` is `AtMost I p x n`: every list of distinct values of `p` at `x` has at most `n` elements; `AtLeast`, `AtMostQ` and `AtLeastQ` are alike.

**Context.** §5.6 counts values for every cardinality, and extensions may be infinite. The core and `leanrdf-owl` require no Mathlib.

**Decision.** Counts are stated with `List.Nodup`, exact for infinite extensions too. The rows quantify over `k : Nat` with `I.IL (nni k) = some n`. A `Finset` count was rejected because of Mathlib and infinite extensions.

**Consequences.** `maxCard1` and `maxCard0` follow in a few lines (`AtMost.one_eq`, `AtMost.zero_none`).

- motivated_by:: [[constraints#OWL 2 RDF-Based Semantics]]
- introduced_by:: [[changes#complete-owl-conditions]]

## Full conditions relative to the recognized datatypes

§5.7 (datatype restrictions and facets) is not transcribed. The datatype side of §5.2–§5.6 is stated over the datatypes `DInterp` recognizes, plus the canonical literals of `numbers`.

**Context.** Definition 4.1 asks for the whole OWL 2 datatype map, which LeanRDF does not interpret.

**Decision.** `OWLFullEntails` is OWL 2 RDF-Based entailment relative to `{xsd:string, rdf:langString, rdf:dirLangString}` and the canonical literals of `xsd:nonNegativeInteger` and `"true"^^xsd:boolean`, without facets. Waiting for `add-d-entailment` was rejected because the object side, which the OWL 2 RL and EL rules use, needs no value spaces.

**Consequences.** The object conditions are a theorem now, and the datatype gap is the one the RDFS regimes already state.

- motivated_by:: [[decisions#Layered interpretations with a core]]
- introduced_by:: [[changes#complete-owl-conditions]]

## Cardinality literals as a hypothesis field

`Full.Numbers` is a field of `OWLCondsFull`: the literals `nni k` and `"true"^^xsd:boolean` denote, pairwise distinctly, and apart from the values of the recognized literals.

**Context.** `IL` is partial, so without it `I.IL (nni 2)` could be undefined, which makes the rows for 2 vacuous, or equal to `I.IL (nni 3)`, which makes two cardinalities one.

**Decision.** The field stands in for the part of Definition 4.1 that puts `xsd:nonNegativeInteger` and `xsd:boolean` in the datatype map, on canonical literals only. A hypothesis on each theorem was rejected because a countermodel checker that forgot it would accept degenerate models. Leaving `IL (nni k)` unconstrained was rejected for the same reason.

**Consequences.** `toOWLConds` does not use it. A model of the full conditions must give every `nni k` its own value, so its carrier contains a copy of `Nat`.

- motivated_by:: [[decisions#Countermodels as finite presentations]]
- introduced_by:: [[changes#complete-owl-conditions]]

## OWL refutations need the full conditions

A later OWL countermodel checker checks presentations against `OWLCondsFull`, never against `OWLConds` alone, and reports refutations as relative to the recognized datatypes.

**Context.** `OWLConds` admits interpretations the specification does not, so a model of it refutes only LeanRDF's subset.

**Decision.** `¬ g.OWLFullEntails q` is the only OWL refutation LeanRDF may state, and it is stated relative to D₀ and the canonical literals, as `datatypesNote` does for RDFS. Countermodels against `OWLConds` were rejected because their "refuted" would not be a non-entailment.

**Consequences.** Positive results are unaffected: a proven `OWLFullEntails` holds in every intended interpretation.

- motivated_by:: [[decisions#Countermodels as finite presentations]]
- motivated_by:: [[decisions#Demo never claims non-entailment]]
- introduced_by:: [[changes#complete-owl-conditions]]

## List rules as templates expanded per occurring length

The OWL 2 RL and EL rules with an `rdf:List` premise are `ListTemplate` values; `listRules g` instantiates each at every list length of `g`, up to the caps.

**Context.** `Rule` has a fixed body, and a list premise has any length. 0.7.0 wrote `prp-spo2` once per length, for two and three properties, and left the other list rules out, so a key, a union or a chain of four derived nothing.

**Decision.** A template is a fixed part, a list part `LIST[?l#1, ?e#1, …, ?e#n]` and items before the head, one or once per member, with a selection kind (`whole`, `each`, `pair`). `instance n s` is an ordinary `Rule` or `ClashRule` named `<name>-n[-i[-j]]`. Fourteen templates cover `prp-spo2`, `prp-key`, `cls-int1`, `cls-int2`, `cls-uni`, `cls-oo`, `scm-int`, `scm-uni`, `el-int-e`, `el-int-i`, `prp-adp`, `cax-adc`, `eq-diff2` and `eq-diff3`. `listLengths g` walks well-formed lists from the seven list-taking properties. The caps are 64, and 16 for pair templates.

**Consequences.** The checker, `Derives` and the Elpi code generator are unchanged: an instance is a rule. Lists over the caps are skipped and reported.

- supersedes:: [[decisions#Property chains as one rule per length]] {since: "add-list-rule-expansion", reason: "a template covers every chain length"}
- motivated_by:: [[constraints#OWL 2 RL rules]] {weight: primary}
- motivated_by:: [[decisions#Horn rules matched by the checker]]
- motivated_by:: [[decisions#Rules generated from Lean]]
- introduced_by:: [[changes#add-list-rule-expansion]]

## Instances are sound for every length

`ListTemplate.instance_sound` proves every instance of every template sound against `OWLCore`, for every length `n ≥ 1` and every selection, so the expansion code is not trusted.

**Context.** A generator proven only on the lengths it happened to produce would be a trusted component.

**Decision.** One soundness lemma per template, by `listPats_listOf` (a matched list part denotes a `ListOf`) and `chainPats_chain` (a matched chain denotes a `Chain`). Length 0 has no instance, since an empty list would make `cls-int1` and `prp-spo2` unsound. `listRules_sound` follows by membership, and `Derives.owlFor_sound_graph`, `Derives.elFor_sound_graph`, `checkClash_sound_owlFor` and `checkClash_sound_elFor` follow from `Derives.satisfies_graph` and `checkClash_unsat`.

**Consequences.** `OWLConds` gains seven fields (`unionOf`, `oneOf`, `hasKey`, `allDisjointClasses`, `allDisjointProperties`, `allDifferent`, `allDifferentDistinct`). Each follows from `OWLCondsFull`, by seven new lemmas of `toOWLConds`; none had to be corrected.

- motivated_by:: [[constraints#OWL 2 RDF-Based Semantics]] {weight: primary}
- motivated_by:: [[decisions#Elpi finds, Lean checks]]
- motivated_by:: [[decisions#The full conditions imply the rule conditions]]
- introduced_by:: [[changes#add-list-rule-expansion]]

## Regime rule lists depend on the data

`Regime.rulesFor r g` is `owlRulesFor g` for `owl`, `owlELRulesFor g` for `el` and `r.rules` otherwise; `checkRegime` and `checkRegimeClash` check against it.

**Context.** The list rules a certificate may use depend on the lists of its data, and the data is known before checking.

**Decision.** The soundness statements of `checkRegime_sound` and `checkRegimeClash_sound` are unchanged; their `owl` and `el` cases now use the `For` theorems, and the theorem names in verdicts are `Derives.owlFor_sound_graph`, `Derives.elFor_sound_graph`, `checkClash_sound_owlFor` and `checkClash_sound_elFor`.

**Consequences.** The Elpi entry points build their programs from the same lists, so Elpi and the checker agree on every instance.

- motivated_by:: [[decisions#Regimes as a closed inductive with a soundness theorem]] {weight: primary}
- motivated_by:: [[decisions#Elpi finds, Lean checks]]
- introduced_by:: [[changes#add-list-rule-expansion]]

## Rules digest of a rule system

`rulesDigestWith rs ts caps` hashes the static rules, one rendering line per template and a caps line; `Regime.digest` binds envelopes to it, and it does not depend on the data.

**Context.** Hashing the instances would make the digest of `owl` depend on the data, so two certificates under the same rules would name different rule sets.

**Decision.** With no template the digest is `rulesDigest rs` (`rulesDigestWith_nil`), so `simple`, `rdf` and `rdfs` digests do not move. `owl` and `el` digests change once, so their 0.7.0 certificates must be re-bound. As before, clash rules are not part of the digest.

**Consequences.** `leanrdf-check`, `leanrdf-gate`, `leanrdf-decide` and the Elpi tools bind with the regime digest (`Owl.owlRulesDigest` is `Regime.digest .owl` by `rfl`).

- amends:: [[decisions#Rules digest from a canonical rendering]] {since: "add-list-rule-expansion", note: "templates and caps are hashed, not instances"}
- motivated_by:: [[decisions#Regimes as a closed inductive with a soundness theorem]]
- introduced_by:: [[changes#add-list-rule-expansion]]

## Static list rules stay

`prp-spo2-2`, `prp-spo2-3` and the ten static EL rules stay in `owlRules` and `elRules`; the static-cover table keeps the expansion from generating a rule of the same name.

**Context.** Downstream code (PROV-O chains) proves membership of `prp-spo2-2` in `owlRules` with `decide`, and certificates name it.

**Decision.** `prpSpo2T_instance_two` and `prpSpo2T_instance_three` prove the static chain rules are the template's instances (by `simp`, since `Nat.repr` does not reduce in a module). `el-int-e` and `el-int-i` at 2 and 3 are covered by the static EL rules and not generated.

**Consequences.** `owlRules` keeps its 127 rules and `owlELRules` its 152; rule names in `owlRulesFor g` are unique.

- motivated_by:: [[decisions#Core, OWL and SHACL libraries are Lean modules]] {weight: primary}
- motivated_by:: [[decisions#EL classification by fixed-length lists and certified subsumptions]]
- introduced_by:: [[changes#add-list-rule-expansion]]

## Recognized datatypes as a parameter of a separate interpretation

`XsdInterp ds` extends `DInterp` with the value conditions of `ds`, and `DEntailsOver`, `RDFEntailsOver` and `RDFSEntailsOver ds` quantify over it; `DInterp` and the base relations do not change.

**Context.** In RDF 1.2 Semantics D is a parameter of the entailment relations, and each W3C test names its own recognized datatypes. The existing theorems are statements at D₀ = `{xsd:string, rdf:langString, rdf:dirLangString}`.

**Decision.** The `Over` relations are new statements beside the base ones. `RDFSEntails.over` (and the D and RDF forms) carry a base entailment to every `ds`, `.mono` carries an `Over` entailment to a larger `ds`, and `RDFEntailsOver.toRDFS` relates the regimes. Rejected: adding the datatypes to `DInterp`, which would change every existing theorem under its old name, and one fixed D₁ with all five types, which would prove a positive test only for a larger D than it states.

**Consequences.** A positive result is stated for exactly the `ds` it needs, and a refutation over all five types refutes over every subset and over D₀. Nothing uses the new relations yet; `add-datatype-rules` adds rules and checking over them.

- motivated_by:: [[constraints#RDF 1.2 RDF interpretations]] {weight: primary}
- motivated_by:: [[decisions#Layered interpretations with a core]]
- amends:: [[decisions#Three recognized datatypes with abstract values]] {note: "the Over relations recognize five more"}
- introduced_by:: [[changes#add-d-entailment]]

## Values only for the five recognized IRIs

`Literal.dvalue?` matches the datatype IRI against the five recognized IRIs first and only then applies a lexical mapping, so `xsd:int` and the other derived integer types have no value, and an ill-typed `xsd:string` has none.

**Context.** `Literal.value?` gives `"1"^^xsd:int` the value `.integer 1` and every `xsd:string` a value, with no lexical check. Through it, `vnorm` would equate `"1"^^xsd:int` with `"1"^^xsd:integer` although no type of `ds` recognizes `xsd:int`, and with `string ∈ ds` no `XsdInterp` would exist.

**Decision.** `dvalue?` calls `DType.lexValue`: `parseInteger`, `parseDecimal`, `parseBoolean`, `DateTime.parse`, the mappings `value?` uses for the same IRIs, and for `xsd:string` the identity on `Xsd.isStringLexical`. It does not call `value?` itself, because `value?` finds the local name with `String.startsWith`, which the kernel of a Lean module cannot unfold, and the kernel proofs of the model need `dvalue?` to reduce. The test `dvalue?_eq_value?` proves the two agree on the five IRIs apart from the string check.

**Consequences.** RDF 1.2 Semantics §7.1 constrains only literals of recognized datatypes, and so does `XsdInterp`.

- motivated_by:: [[constraints#XSD datatypes]] {weight: primary}
- motivated_by:: [[constraints#Ill-typed literals have no denotation]]
- introduced_by:: [[changes#add-d-entailment]]

## Value equality as a relation on literals

`XsdInterp ds` states §7.1 for literals of `ds` as three fields: an ill-typed one denotes nothing, a well-typed one denotes, and two well-typed ones denote the same element exactly when their values are equal.

**Context.** `DValue.num` ranges over all rationals. A value function `xsdVal : DValue → Dom`, as `strVal` is for strings, would need models to give `1/3`, which no decimal literal has, an injective value.

**Decision.** `IL_xsd_none`, `IL_xsd_some` and `IL_xsd_eq` relate literals whose datatypes are in `ds` (`Literal.recognized ds`). The value space of `d` is the set of denotations of such literals whose values are in `d`'s space (`DValue.InSpace`, decided by `inSpace`). `XsdRDFConditions` puts it as `ICEXT(I(d))`, `XsdRDFSConditions` puts `I(d)` in `rdfs:Datatype`, and `XsdCore ds` collects the value and class conditions on a simple interpretation for rule proofs.

**Consequences.** For these five datatypes every value has a lexical form, so the image of the lexical mapping is the value space and no value function is needed. The value space of a datatype does not depend on the rest of `ds` (`valueSpace_restrict`), which gives the `.mono` lemmas.

- motivated_by:: [[constraints#XSD datatypes]] {weight: primary}
- motivated_by:: [[constraints#Ill-typed literals have no denotation]]
- introduced_by:: [[changes#add-d-entailment]]

## Canonical literals as values

`Literal.vcanon ds` maps a well-typed literal of `ds` to the canonical literal of its value, an integer-valued number to `xsd:integer` when `integer ∈ ds`; models interpret such literals as their canonical literals.

**Context.** The small-model family has carrier `Term`, and the OWL model and the countermodel carrier are built on terms. A new carrier constructor for values would rebuild both.

**Decision.** `dvalue?_vcanon` (the value is kept) and `vcanon_eq_iff` (equal canonical literals exactly for equal values, for literals of `ds`) rest on the round trips `parseInteger_canonical`, `parseDecimal_canonical`, `parseBoolean_canonical`, the new `DateTime.parse_canonical` and `parseDecimal_den` (every parsed decimal has a finite expansion). `Graph.vnorm ds` applies `vcanon` inside triple terms, and `XsdInterp.satisfies_vnorm` proves it keeps satisfaction. The small-model family gains the parameter field `ds`, default `[]`, under which it is definitionally the old model.

**Consequences.** `Tests/Semantics/XsdModel.lean` builds an RDFS `XsdInterp` over the five datatypes and refutes `"1"^^xsd:integer ⊨ "2"^^xsd:integer` with kernel proofs. `add-datatype-rules` checks certificates on normalized graphs.

- motivated_by:: [[decisions#Exact XSD values with proven canonical forms]] {weight: primary}
- motivated_by:: [[decisions#Small models become free triple-term extensions]]
- introduced_by:: [[changes#add-d-entailment]]

## The dateTime canonical form keeps the timezone

`DateTime.canonical` writes the fields as they are and the timezone as `Z` or `±hh:mm`, the canonical mapping of XSD 1.1, instead of shifting the value to UTC.

**Context.** `DateTime` values keep their offset, and two values with different offsets are different values even when they are the same instant. The old form shifted to UTC through Hinnant's civil-from-days, so `parse` of it did not give the value back, and its inverse is out of reach of `omega`.

**Decision.** `canonical` is `canonicalChars` on character lists; `parse` is split into `yearPart`, `fracPart`, `tzPart` and `build` with the same behaviour. `DateTime.parse_canonical` proves `parse s = some d → parse d.canonical = some d` from `parse_valid`, the 24:00:00 case included.

**Consequences.** The SPARQL cast to `xsd:dateTime` keeps the offset, as XPath casting does: `"2026-01-01T10:00:00.50+02:00"` becomes `"2026-01-01T10:00:00.5+02:00"`, no longer `"2026-01-01T08:00:00.5Z"`. Comparison is unchanged, on the UTC timeline.

- motivated_by:: [[constraints#XSD datatypes]] {weight: primary}
- amends:: [[decisions#Exact XSD values with proven canonical forms]] {note: "canonical dateTime keeps the offset"}
- introduced_by:: [[changes#add-d-entailment]]

## rdf:JSON stays unrecognized

`rdf:JSON` is not among the recognized datatypes, and neither are `xsd:double` and `xsd:float`; the seven `rdf:JSON` W3C tests stay in the expected-not-run list.

**Context.** `rdf:JSON` values hold numbers as `xsd:double` values. Canonical literals as values need a proven round trip from value to lexical form and back, and for doubles `canonicalDouble` is only tested.

**Decision.** Recognize five datatypes with proven round trips. Rejected: modelling `rdf:JSON` values by their canonical text with the round trip assumed, an unproven step inside the trusted conditions.

**Consequences.** A later change can add `rdf:JSON` with `xsd:double` once double round trips are proven.

- motivated_by:: [[decisions#Axiom-clean library]] {weight: primary}
- introduced_by:: [[changes#add-d-entailment]]

## rdfsRules stays frozen

`rdfsRules` and `rdfRules` do not change: every rule over recognized datatypes, the base-datatype position variants included, is only in `rdfRulesOver ds` and `rdfsRulesOver ds`.

**Context.** `rulesDigest rdfsRules` is bound in the envelope of every recorded `rdfs` certificate, and through `owlRules = rdfsRules ++ owlRLRules` in every `owl` one. The completeness proofs of `add-rdfs-decision-procedure` are about the closure under `rdfsRules`.

**Decision.** New rules go into the `Over` lists only. New `Guard` constructors do not change how the five existing guards render, so `rulesDigest` of `rdfsRules`, `rdfRules` and `owlRules` keep their values, pinned in `Tests/Cert/Envelope.lean`, `Tests/Entailment/Datatypes.lean` and `owl/OwlTests/Rules.lean`. Rejected: adding the position variants to `rdfsRules`, which would reject every recorded envelope with `envelope: rules digest mismatch` and reopen V1's proofs.

**Consequences.** The default `rdf` and `rdfs` regimes keep the position simplification ([[simplifications#Datatype rules see asserted positions only]]). Switching the default to `rdfsRulesOver []` is a separate release step that re-binds the corpus.

- motivated_by:: [[decisions#Rules digest from a canonical rendering]] {weight: primary}
- introduced_by:: [[changes#add-datatype-rules]]

## Over rule lists bind their own regime and digest

A certificate checked with `--datatypes` binds the regime `<regime>+<ds>` (for example `rdfs+xsd:integer,xsd:decimal`) and `rulesDigest` of its `Over` rule list in its envelope.

**Context.** `rdfRulesOver []` is `rdfRules` and `simpleRules` has no rules, so the digest alone cannot tell an `rdf` or `simple` certificate over `ds` from a base one, although they prove different theorems.

**Decision.** The datatypes are written in `DType` order, each once (`DType.canon`), so the order of the names on the command line does not matter; the rule lists are generated over the same order. A base envelope checked with `--datatypes`, or an `Over` envelope checked without it, is rejected with `envelope: regime mismatch`.

**Consequences.** The envelope says what the certificate proves: the `Over` relation and its `ds`.

- motivated_by:: [[decisions#Rules digest from a canonical rendering]] {weight: primary}
- motivated_by:: [[decisions#Own certificate format with a Datalog export]]
- introduced_by:: [[changes#add-datatype-rules]]

## Checking modulo values by normalizing the graphs

`checkQueryOver ds rules g q c` is `checkQuery rules (g.vnorm ds) (q.vnorm ds) c`; `checkQuery`, `Derives`, the certificate format and their proofs are unchanged.

**Context.** Two literals with equal values, such as `"042"^^xsd:integer` and `"42"^^xsd:integer`, denote the same element of every `XsdInterp` recognizing `xsd:integer`, but `Derives` and the fact check are syntactic.

**Decision.** `checkQueryOver_sound`, `checkQueryOver_sound_rdf` and `checkQueryOver_sound_d` follow from the generic soundness over a class (`Derives.satisfies_graph`), the soundness of the `Over` rule lists and `XsdInterp.satisfies_vnorm` on both graphs. Rejected: a value-aware base case of `Derives`, which would change every proof over it, and a "same value" rule, whose head would need a literal not in its body.

**Consequences.** A certificate is about `g.vnorm ds`: its fact nodes may show `"42"` where the data says `"042"`, and it is checked only with `--datatypes`. The Elpi bridge saturates the normalized graph.

- motivated_by:: [[decisions#Horn rules matched by the checker]] {weight: primary}
- motivated_by:: [[decisions#Graph queries with instance mappings]]
- introduced_by:: [[changes#add-datatype-rules]]

## Datatype rules in every position

GrdfD1 for each `d ∈ ds` types a well-typed literal of `d` in object and subject position and, under RDFS, inside a proposition; the three base datatypes get the same position variants in `rdfsRulesOver ds` for every `ds`.

**Context.** RDF 1.2 Semantics applies rdfD1 to every literal that appears in a triple, triple terms included. Under RDFS every denoting triple term is typed `rdfs:Proposition` by the Grdfs14 rules, so rules on propositions reach every depth.

**Decision.** `Guard.valueIn v d` holds for a literal whose datatype is `d` and whose lexical form has a value. The guard pins the datatype because it does not know `ds`: GrdfD1 for `d` is sound only on literals `ds` recognizes, and `"7"^^xsd:integer` is not recognized by `[decimal]`. `GrdfD1-decimal-of-integer` gives an `xsd:integer`-typed literal the type `xsd:decimal` when both are in `ds`. Rules are named `GrdfD1-value-<d>` with `-s`, `-in-s`, `-in-o` for the positions, and `GrdfD1-string-s`, `GrdfD1-langString-in-o`, … for the base datatypes. Soundness is proven against `XsdCore ds` (`rdfRulesOver_sound`, `rdfsRulesOver_sound`), and the base variants against `RDFSCore`.

**Consequences.** Under RDFS over any `ds`, `[]` included, a literal inside a triple term is typed. The RDF regime has no proposition typing, so there it is not. A decimal literal with an integer value, such as `"1.0"^^xsd:decimal`, is not typed `xsd:integer`: an incompleteness, not a soundness issue.

- motivated_by:: [[constraints#RDF 1.2 entailment patterns]] {weight: primary}
- motivated_by:: [[decisions#Rules generated from Lean]]
- introduced_by:: [[changes#add-datatype-rules]]

## New guards in the rendering, in Elpi and in Datalog

`Guard.render` writes `valueIn(?v, <iri>)` and `containsIllTyped(<iri>, …, ?v)`; in Elpi `valueIn` is the lookup `rdf.is-val X K` and `containsIllTyped` is `fail`; in Datalog each is one predicate per datatype.

**Context.** Rules are generated into Elpi from Lean, and guards are table lookups over flags of interned terms. `toDatalog` drops every guard while `shrink-trusted-base` (V2) has not landed.

**Decision.** The rendering stays injective on guards, so `rulesDigest` distinguishes every rule list. The `valueIn` flags of a literal, one bit per recognized datatype, are computed by `Guard.check` when the literal is interned; rule heads reuse body terms, so no new literal appears during saturation. Clash rules are matched in Lean, so `containsIllTyped` is never an Elpi goal. With V2's guard export, `valueIn v d` is a predicate `valueIn_<d>/1` and `containsIllTyped ds v` a predicate `containsIllTyped_<ds>/1`, with facts for the terms `Guard.check` accepts (`Guard.datalogSymbol`).

**Consequences.** The facts are computed by untrusted code; the checker re-decides every guard.

- motivated_by:: [[decisions#Elpi finds, Lean checks]] {weight: primary}
- motivated_by:: [[decisions#Own certificate format with a Datalog export]]
- introduced_by:: [[changes#add-datatype-rules]]

## Ill-typed literals clash at any depth

`containsIllTyped ds v` holds when a literal of a datatype in `ds` with no value occurs in `σ v` at any depth; the clash rules `d-clash-s`, `d-clash-p` and `d-clash-o` form `dClashRulesOver ds`.

**Context.** RDF 1.2 Semantics §7.1 gives an ill-typed literal of a recognized datatype no denotation, and a triple term denotes only when its components do. The W3C test `malformed-literal` has its ill-typed `"c"^^xsd:integer` inside a triple term.

**Decision.** `SimpleInterp.denote_illTyped` proves, by induction on the occurrence, that such a term denotes nothing, so a triple with it is false. `dClashRulesOver_sound` needs only that ill-typed literals of `ds` denote nothing (`IllTypedNone`, implied by `XsdCore ds`). `checkClash_sound_over_d`, `_rdf` and `_rdfs` (the last with `rdfsClashRules ++ dClashRulesOver ds`) give `¬ ∃ I : XsdInterp ds, C I ∧ I.Satisfies g`. Rejected: a clash on the object only, as `dClashString` does, which would not certify `malformed-literal`.

**Consequences.** `leanrdf-check --datatypes` checks clash certificates under `simple` and `rdf` as well as `rdfs`.

- motivated_by:: [[constraints#Ill-typed literals have no denotation]] {weight: primary}
- motivated_by:: [[decisions#Clash rules are a separate rule kind]]
- introduced_by:: [[changes#add-datatype-rules]]

## The suite runner reads the recognized datatypes

The W3C semantics suite runner reads each test's recognized datatypes from the sixth column of `index.txt` and checks over them; only the seven `rdf:JSON` tests stay skipped.

**Context.** `opaque-literal` needs `xsd:integer` to equate `"042"` and `"42"`, and `malformed-literal`, whose result is `false`, needs it to make the graph inconsistent.

**Decision.** A positive test with a non-empty `ds` saturates and certifies the normalized graphs under the regime's rules over `ds` and is decided by `checkQueryOver ds`. A test whose result is `false` passes when a clash certificate found in the saturation is accepted under the regime's clash rules over `ds`. Tests with an empty `ds` run as before.

**Consequences.** The suite runs 17 positive, 4 negative and 1 inconsistency test, and skips the 7 `json-*` tests.

- motivated_by:: [[constraints#RDF 1.2 semantics test suite]] {weight: primary}
- motivated_by:: [[decisions#The W3C semantics suite in the bridge package]]
- introduced_by:: [[changes#add-datatype-rules]]

## Literal kinds depend on the recognized datatypes

`kindOfLitOver ds` and `litNormalOver ds` read a literal's kind from its value when its datatype is in `ds`; for `ds = []` they are `kindOfLit` and `litNormal` by definition.

**Context.** Under D₀, `"042"^^xsd:integer` denotes itself in `Presentation.dinterp` and has kind `otherLit`. Over `[integer]` it denotes the value 42, the same element as `"42"^^xsd:integer`.

**Decision.** `SortKind` gains `integer` (every integer value, of `xsd:integer` or `xsd:decimal`), `decimal`, `boolean` and `dateTime`. For a literal of a datatype in `ds` the kind comes from `Literal.dvalue?`, and it is a value only when it is its own `vcanon ds`; a literal that is not gets sort 0, as a literal whose tag is not lowercase does. `Presentation.WellFormedOver ds` checks kind purity with them, and `WellFormed` is `WellFormedOver []`. The value kinds get default sorts (`intSort`, `decSort`, `boolSort`, `dtSort`), checked only over a `ds` that uses them. Rejected: changing `kindOfLit` and `litNormal` themselves, which would change the meaning of recorded presentations and the statements behind `checkCountermodel_sound_*`.

**Consequences.** Every recorded countermodel reads with `datatypes = []` and keeps its verdict; V1's completeness proof about `checkCountermodel` stands.

- motivated_by:: [[decisions#Countermodels as finite presentations]] {weight: primary}
- motivated_by:: [[decisions#Sort-level conditions with lifting lemmas]]
- introduced_by:: [[changes#add-datatype-countermodels]]

## Countermodels over recognized datatypes

`checkCountermodelOver ds` checks a presentation as a countermodel over the recognized datatypes `ds`, and its acceptance proves `¬ DEntailsOver`, `¬ RDFEntailsOver` or `¬ RDFSEntailsOver ds`.

**Context.** After `add-d-entailment` and `add-datatype-rules`, entailment over `ds` could be proven but not refuted, and a model over D₀ need not identify `"042"` and `"42"`.

**Decision.** `Presentation.dinterpOver ds hw : XsdInterp ds` sets `IL l := some (lit (vcanon ds l))` on well-typed literals of `ds` and `none` on ill-typed ones; its three `IL_xsd_*` fields follow from `dvalue?_vcanon` and `vcanon_eq_iff`. The checker adds two sort-level conditions with lifting lemmas: the class of each `d ∈ ds` is exactly the sorts of the kinds of its value space (`xsd:decimal` covers `integer` and `decimal`), carried to elements by kind purity (`kind_value_iff`), and under RDFS each `d` is an `rdfs:Datatype`. `checkCountermodelOver_sound_simple`, `_rdf`, `_rdfs` and `checkCountermodelOver_consistent` are axiom-clean; `checkCountermodel` and its theorems are unchanged. Rejected: checking over D₀ and reporting over `ds`, which can refute an entailment that holds over `[integer]`.

**Consequences.** `leanrdf-check --datatypes` checks countermodels too, and the REFUTED verdict names `ds`.

- motivated_by:: [[decisions#Sort-level conditions with lifting lemmas]] {weight: primary}
- amends:: [[decisions#REFUTED is relative to the recognized datatypes]] {note: "a REFUTED verdict names the ds it was checked over"}
- introduced_by:: [[changes#add-datatype-countermodels]]

## The finder works on normalized graphs

`findCountermodelOver ds` runs on `g.vnorm ds` and `q.vnorm ds`, under the regime's rules over `ds`, and gives every literal of the normalized query its own sort.

**Context.** Literals with equal values must share one element, and a query literal that falls into a default sort inherits the facts of that sort's representative.

**Decision.** Normalizing first makes literals with equal values one canonical literal with one sort. `Canonical.repTriplesOver ds` adds a representative of each value kind of `ds` and every denoting literal of the normalized query; `Canonical.buildOver ds` assigns sorts with `kindOfLitOver ds`. For `ds = []` both are the base `repTriples` and `build`, so recorded finder output does not change. The finder stays untrusted: a candidate it builds wrongly is rejected, and the verdict is UNKNOWN.

**Consequences.** The W3C suite runner runs every test over its `ds`; `opaque-literal` over `[integer]` is never refuted.

- motivated_by:: [[decisions#Elpi finds, Lean checks]] {weight: primary}
- introduced_by:: [[changes#add-datatype-countermodels]]


## Comparison guards over exact values

`Guard.valueCompare op a b` compares the values of two variables or literals: `DValue.Lt` for the orders, equality of values for `eq` and `ne`, and nothing when a side has no value.

**Context.** Policy decisions need conditions such as "age ≥ 18" or "expires before". `XsdValue.compare?` promotes to floats for `double`, which is not proven, and lexical forms differ for equal values (`"18.0"^^xsd:decimal`, `"18"^^xsd:integer`).

**Decision.** `DValue.Lt` orders numbers as `Rat`, booleans with `false < true`, strings by code point and `dateTime` values by `DateTime.Lt`, a transcription of the XSD 1.1 partial order: before on the timeline for every offset in −14:00 … +14:00 a missing timezone may take. `DValue.compare?` decides it, and `DValue.compare?_spec` and `DateTime.compare?_spec` prove agreement. Two `dateTime` values at the same instant with different timezones are XSD-equal but distinct values; `compare?` gives `none` for them, so `le`, `eq` and `ge` reject them (an incompleteness, never unsound). `Guard.check` uses `compare?`, and `Guard.check_sound` covers it; `Guard.valueCompare_denote` gives the meaning in an interpretation recognizing the compared literals, and `checkQueryOver_sound_with` puts domain rules next to `rdfsRulesOver ds`. Rejected: reusing `XsdValue.compare?`, and comparing lexical forms.

**Consequences.** No rule of `rdfRulesOver` or `rdfsRulesOver` uses the guard; it is for domain rules and policies. The rendering `valueCompare(<op>, <arg>, <arg>)` gives rules with comparisons their own digest; the digests of the base rule lists are unchanged.

- motivated_by:: [[constraints#XSD datatypes]] {weight: primary}
- motivated_by:: [[decisions#Exact XSD values with proven canonical forms]]
- introduced_by:: [[changes#add-value-comparison-guards]]

## Comparison facts precomputed outside Elpi

In Elpi, `valueCompare op` is the lookup `rdf.cmp-<op> X Y`, answered from the values of the interned literals, which the saturation computes only when a rule of the list compares values.

**Context.** lean-elpi's `cmp_term` orders only numbers and strings, so Elpi cannot order rationals or dates. Rule heads reuse body terms, so the literals of a closure are those of the input and of the rules.

**Decision.** When a rule of the list has a comparison guard, the closure keeps the value of every interned literal that has one (`Closure.vals`, linear in the literals), and the builtins `rdf.cmp-<op>` decide a pair with `DValue.compare?` when Elpi asks. This is the relation of the pairwise table the design describes, without its quadratic size, and it covers `ne` across kinds. A literal argument of the guard is a rule constant. Once `shrink-trusted-base` (V2) exports guards, `valueCompare op` becomes a binary Datalog predicate `valueCompare_<op>/2`; until then `toDatalog` drops it with the other guards.

**Consequences.** The facts are untrusted; the checker re-decides every guard.

- motivated_by:: [[constraints#cmp_term orders only numbers and strings]] {weight: primary}
- motivated_by:: [[decisions#Elpi finds, Lean checks]]
- introduced_by:: [[changes#add-value-comparison-guards]]

## Citations live beside the certificate

A memory certificate is a certificate and a list of citations, `(node id, eid)` pairs stored in the version-2 envelope. The core `Node` and checker stay unchanged.

**Context.** A certificate's `fact` nodes are triples of the graph and carry no provenance, so nobody could say which statement records a certified conclusion rests on.

**Decision.** `Citation` and `MemCert` live in `LeanRDFStatements.Memory`, and the envelope's `citations` field holds them on disk. `checkCitation` accepts a citation when its eid names a record live in the view and its node is a `fact` node whose conclusion is the record's base triple. Rejected: a `cites : Option Nat` field on `Node`, which would change the data type every checker theorem and every certificate producer uses.

**Consequences.** Citations are checked by a separate function whose soundness is about the store (`checkMem_cites`), not about derivations. A version-1 certificate is a memory certificate without citations.

- motivated_by:: [[decisions#Own certificate format with a Datalog export]] {weight: primary}
- motivated_by:: [[decisions#Layers as packages in one repository]] {weight: secondary}
- motivated_by:: [[concepts#Citation]] {weight: secondary}
- introduced_by:: [[changes#add-proof-carrying-memory]]

## Memory checks run on the export

`checkMem rules sg v q mc` checks the citations, then runs `checkQuery` on `sg.toRDF v`. An accepted check is entailment by the view's export, with no new semantics of statement graphs.

**Context.** The export is already the RDF meaning of a view, and it is strict RDF 1.2.

**Decision.** `checkMem_sound`, `_rdf` and `_simple` are the core theorems applied to the export graph. `checkMemRDF_sound` carries the result to an exported file: `decode v g = .ok sg` makes `sg.toRDF v` and `g` have the same members (`toRDF_decode`), and entailment depends only on membership (`rdfsEntails_congr`). Rejected: interpreting records directly, which would duplicate the export and need its own soundness proof.

**Consequences.** A certificate is bound to one view: the envelope's `export` digest is the digest of `sg.toRDF v`, so a certificate issued in one view is rejected in another whose export differs, even when `impact` says it holds; the producer reissues it.

- motivated_by:: [[decisions#Assertion is derived from a view]] {weight: primary}
- motivated_by:: [[decisions#Reifier export is primary]] {weight: secondary}
- motivated_by:: [[decisions#Exact decoder and the reserved names]] {weight: secondary}
- introduced_by:: [[changes#add-proof-carrying-memory]]

## Strict citations make impact exact

A certificate is strict when every `fact` node is cited by a live record or is a reifying or clock triple. For strict certificates, `impact v₁ v₂` is exact in both directions.

**Context.** An agent that corrects a record has to revisit the conclusions that rested on it, and only those.

**Decision.** `impact sg v₁ v₂ cs` returns the certificates with a citation whose record is live in `v₁` and not in `v₂`. `unimpacted_checks` proves a strict certificate accepted in `v₁` and not impacted is accepted in `v₂`, through `checkCert_congr` (the checker reads the graph only through `fact` membership) and `mem_toRDF`; `impacted_rejected` proves the converse. Strictness is per node: a node is strict through a citation of its own id. Rejected: re-checking every certificate, which gives no reason, and impact for non-strict certificates, which would be a heuristic.

**Consequences.** Non-strict certificates, such as oxilite's, are still checked and reported as `impact: unknown`. The compiled test driver compares impact with re-checking on every store of at most three records.

- motivated_by:: [[decisions#Assertion is derived from a view]] {weight: primary}
- motivated_by:: [[concepts#Citation]] {weight: secondary}
- introduced_by:: [[changes#add-proof-carrying-memory]]

## Memory in the statements package, its command in check

The memory library is `LeanRDFStatements.Memory` in `leanrdf-statements`, which still requires only the core. The command line is in `leanrdf-check`, which now requires `leanrdf-statements`.

**Context.** Statement graphs should be usable without the OWL rules, and the trusted checking tool should stay one small executable.

**Decision.** `leanrdf-check --statements FILE.jsonl --view VIEW` runs `checkMemRegime` under any regime, and `leanrdf-check impact` reports `impacted`, `holds`, `unknown` or `rejected` per certificate. `leanrdf-elpi` also requires `leanrdf-statements`, for `memCertificate`. Rejected: a new package for one module, and the library in `check/`.

**Consequences.** `leanrdf-check` still has no Elpi. Projects that require `leanrdf-check` or `leanrdf-elpi` by path run `lake update` once.

- motivated_by:: [[decisions#Layers as packages in one repository]] {weight: primary}
- motivated_by:: [[decisions#A separate package with a CLI]] {weight: secondary}
- motivated_by:: [[decisions#Elpi finds, Lean checks]] {weight: secondary}
- introduced_by:: [[changes#add-proof-carrying-memory]]

## Applicability is entailment of a match pattern

A policy rule applies to a request when the decision graph RDFS-entails its match pattern: nine triples with blank nodes for the rule and its four classes.

**Context.** A guard needs "this rule applies" to mean something the existing checkers can prove.

**Decision.** `Applies G K R := G.RDFSEntails (pattern K R)` and `Allowed G R := Applies G .permission R ∧ ¬ Applies G .prohibition R`. Class hierarchies come from `rdfs9` and `rdfs11`. Rejected: a semantics of policies of its own, whose decisions would be about a definition only this project uses.

**Consequences.** The checker, the countermodel checker and their soundness apply unchanged; a certificate's instance mapping names the rule that matched.

- motivated_by:: [[decisions#Graph queries with instance mappings]] {weight: primary}
- motivated_by:: [[constraints#Entailed blank nodes are existential]] {weight: secondary}
- introduced_by:: [[changes#add-policy-decisions]]

## Absence by countermodel, not by query

PERMIT needs a countermodel for the prohibition pattern: a finite RDFS model of the decision graph in which no prohibition matches.

**Context.** "No prohibition was derived" is not "no prohibition applies" without a completeness theorem for the rule set.

**Decision.** `acceptAbsence` runs `checkCountermodel .rdfs`, so a PERMIT gives `¬ Applies G .prohibition R` and, because the model satisfies the graph, `permit_consistent`. Rejected: an empty SPARQL answer over a certified closure, which is "not derived".

**Consequences.** Every PERMIT costs a countermodel check; the pruned query search keeps it fast for policy patterns.

- motivated_by:: [[decisions#Demo never claims non-entailment]] {weight: primary}
- introduced_by:: [[changes#add-policy-decisions]]

## Prohibition overrides permission

`decide` checks a clash first, then a prohibition certificate, and only then a permit. Any other combination of evidence is NOT DECIDED.

**Context.** Agent guards must refuse when in doubt, and RDFS gives no notion of the most specific rule.

**Decision.** `decideOn` is an if-chain: clash → INCONSISTENT, prohibition certificate → DENY, permission certificate and absence countermodel → PERMIT. Rejected: permission overrides, and most-specific-wins.

**Consequences.** The order matters only for inconsistent evidence, since a prohibition certificate and an absence countermodel cannot both be accepted; DENY is then the safe answer.

- motivated_by:: [[decisions#Demo never claims non-entailment]] {weight: secondary}
- introduced_by:: [[changes#add-policy-decisions]]

## Classes, not individuals, in rules

Every rule property names a class; a grant to one agent uses a class with one member.

**Context.** Allowing individuals or classes per property would need sixteen patterns per kind.

**Decision.** One pattern per rule kind, typed with `rdf:type`. The ODRL mapping turns a party into a singleton class. Rejected: individuals and classes both.

**Consequences.** A decision needs one certificate and one countermodel.

- motivated_by:: [[decisions#Graph queries with instance mappings]] {weight: secondary}
- introduced_by:: [[changes#add-policy-decisions]]

## Purpose is the only constraint until datatypes

As first written, the only policy constraint was `pol:purpose`, a class the request's purpose must belong to, with numeric and temporal constraints left for the datatype work.

**Context.** Before O1d there was no proven comparison of literal values.

**Decision.** `pol:AnyPurpose` types every request's purpose, so a rule with it matches any purpose. The purpose is still the only constraint on the request itself.

**Consequences.** Superseded for attribute conditions by value classes once O1d landed.

- introduced_by:: [[changes#add-policy-decisions]]

## Value classes as computed facts

A value class names the subjects whose asserted value on a property compares to a constant; the decision graph adds `x rdf:type C` for each of them.

**Context.** Policies need conditions such as "clearance at least 3" or "valid until after a date", and O1d gives comparison guards over exact values.

**Decision.** `valueFacts` evaluates `Guard.valueCompare op (var v) (lit c)` on every asserted `x p o` of a value class, and `decisionGraph = B ∪ valueFacts B`; `mem_valueFacts` states the meaning. Rules name the class like any other, so patterns and theorems are unchanged. Rejected: domain rules under `checkQueryOver_sound_with`, since PERMIT would need datatype countermodels (O1c) that have not landed; and comparisons in patterns, which RDFS cannot express.

**Consequences.** Value classes read asserted triples only, part of [[simplifications#Policy constraints limited to purpose classes and value classes]].

- motivated_by:: [[decisions#Comparison guards over exact values]] {weight: primary}
- supersedes:: [[decisions#Purpose is the only constraint until datatypes]] {reason: "O1d comparison guards landed"}
- introduced_by:: [[changes#add-policy-decisions]]

## Well-formed policies by SHACL

The policy base is validated with the proven SHACL validator before any decision: one IRI per rule property, a known operator and a literal value per value class.

**Context.** With several values per property the existential pattern would become a disjunction, and a `rdfs:subPropertyOf` axiom could add values by entailment.

**Decision.** `policy/policy-shapes.ttl` with `checkPolicies` (`checkPolicies_conforms`); the shapes also forbid `pol:` properties as subject or object of `rdfs:subPropertyOf`. A value constant without a value is an input error.

**Consequences.** A malformed base is exit 3 with the SHACL report.

- motivated_by:: [[decisions#Layers as packages in one repository]] {weight: secondary}
- introduced_by:: [[changes#add-policy-decisions]]

## Data cannot mention the policy vocabulary

`leanrdf-policy` rejects data that mentions any `pol:` IRI, so data written by an agent cannot grant it a tool call.

**Context.** The data is often written by the agent the guard is for; `ex:mine a pol:Permission` in it would be a self-grant.

**Decision.** `polMentions data` must be empty (exit 3 naming the triple). With the subPropertyOf ban, no data triple can entail a `pol:` triple.

**Consequences.** Rules and value classes come only from the validated policy base.

- motivated_by:: [[decisions#Prohibition overrides permission]] {weight: secondary}
- introduced_by:: [[changes#add-policy-decisions]]

## Decisions within the fragment

`findEvidence` takes its evidence from `leanrdf-decide`'s decision procedure, and `decideAuto` decides on it; in V1's fragment the decision is total.

**Context.** A guard that refuses because its finder was weak is safe but not useful; V1 is complete on a stated fragment.

**Decision.** `decideAuto G R := decideOn G R (findEvidence G R)`, so its soundness is that of `decide`. `decideAuto_total` and `allowed_iff_permit` follow from `decideEntailment_complete` and the soundness theorems. Rejected: a search command in `leanrdf-policy`; the guard runs `leanrdf-decide --evidence` as its finder.

**Consequences.** In the fragment, NOT DECIDED means that no rule applies.

- motivated_by:: [[decisions#Elpi finds, Lean checks]] {weight: primary}
- motivated_by:: [[decisions#Completeness relative to a decidable fragment]] {weight: secondary}
- introduced_by:: [[changes#add-policy-decisions]]

## A pruned query search in the countermodel checker

`countermodelFailure` drops a partial assignment as soon as a query triple whose blank nodes are all assigned is false, proven equal to the full search.

**Context.** The prohibition pattern has five blank nodes; over a 62-sort model the full search took over two minutes for one permit.

**Decision.** `firstAssignmentP` prunes with `queryOK` in the same order; `firstAssignmentP_eq` and `firstAssignmentP_query` make `countermodelFailure_eq_spec` hold unchanged. Rejected: a smaller finder model only, which leaves large data slow.

**Consequences.** The same check runs in 0.06 s; every countermodel theorem and recorded countermodel is unchanged.

- motivated_by:: [[decisions#Exhaustive sort search for the query]] {weight: primary, note: "refines it: the same order, pruned"}
- introduced_by:: [[changes#add-policy-decisions]]

## A policy package

Policy decisions live in a new package, `policy/` (`leanrdf-policy`), requiring `leanrdf`, `leanrdf-shacl`, `leanrdf-check` and `leanrdf-decide`, none with Elpi.

**Context.** Decisions need the SHACL validator, the checker's input handling and V1's decision procedure, but no write gate.

**Decision.** One package with the library, the command `leanrdf-policy decide | patterns | graph` and its tests. Rejected: adding it to `leanrdf-gate`, since a decision is not a write.

**Consequences.** CI builds it and checks that its manifest has no lean-elpi.

- motivated_by:: [[decisions#Layers as packages in one repository]] {weight: primary}
- motivated_by:: [[decisions#A separate package with a CLI]] {weight: secondary}
- introduced_by:: [[changes#add-policy-decisions]]

## An MCP server package without Elpi

The MCP server lives in a new package, `mcp/` (`leanrdf-mcp`), requiring by path the packages whose command lines it serves, and not lean-elpi.

**Context.** The agent surface of F3 serves the command lines of `leanrdf-check`, `leanrdf-decide`, `leanrdf-shacl`, `leanrdf-sparql`, `leanrdf-gate` and `leanrdf-policy`. The search tools of `leanrdf-elpi` need lean-elpi's native code.

**Decision.** One package with the library `LeanRDFMcp` (the tools and the server), the executable `leanrdf-mcp` and its tests, at the release version. Rejected: adding the server to `leanrdf-check`, which would put the other packages into the trusted checker's dependency tree; and serving `leanrdf-classify`, which would bring in lean-elpi.

**Consequences.** An agent installs one program with the checkers and no search engine. CI builds it and checks that its manifest has no lean-elpi. `classify` is not served ([[simplifications#No classify tool]]).

- motivated_by:: [[decisions#Layers as packages in one repository]] {weight: primary}
- motivated_by:: [[decisions#A separate package with a CLI]] {weight: secondary}
- motivated_by:: [[decisions#Elpi finds, Lean checks]] {weight: secondary, note: "the agent's tool runs checkers, not searches"}
- introduced_by:: [[changes#add-mcp-server]]

## The MCP server passes verdicts through

Each tool calls a command line's `run` in-process with `--json` and returns its output unchanged; the server adds no verdict, theorem or claim of its own.

**Context.** Every command line already prints a JSON verdict in one vocabulary, naming the theorem it stands for. An MCP server that rephrased, merged or summarized verdicts would be a new place where a certified answer turns back into an uncertified one.

**Decision.** `tools/call` maps the arguments to flags (`Tool.args`), calls the `run` function of the command line (`LeanRDF.Check.Cli.run`, `runImpact` through it, `Decide.Cli.run`, `Shacl.runCommand`, `Sparql.runCommand`, `Gate.Cli.run`, `Policy.Cli.run`), and returns its output as the text content and, parsed, as `structuredContent`. Rejected: spawning the executables, which needs their paths and a process per call, and gives nothing the in-process call does not; a verdict object of the server's own.

**Consequences.** The server adds nothing to the trusted base beyond the mapping of argument names to flags. A mapping bug can make a tool read the wrong file or fail, never turn a rejection into a proof: the verdict's digests name what was read. `trust/theorems.json` needs no new theorem. The server's tests compare each tool's `structuredContent` with the command line's own output.

- motivated_by:: [[decisions#One verdict vocabulary for every tool]] {weight: primary}
- motivated_by:: [[decisions#Elpi finds, Lean checks]] {weight: secondary, note: "the trusted part stays the checker"}
- introduced_by:: [[changes#add-mcp-server]]

## Only input errors are tool errors

A tool result has `isError` true exactly when the command line exits with 3, `input-error`; every other verdict is a normal result.

**Context.** MCP clients treat a tool error as a failure of the call, often retried or hidden from the model. A refutation, a rejected certificate, an undecided policy or a SHACL violation is an answer the agent must act on.

**Decision.** `isError` is `code == 3`. `proven`, `unknown`, `rejected`, `inconsistent`, `refuted` and the policy decisions permit, deny and not decided are results. Protocol mistakes (an unknown tool, a missing, unknown or ill-typed argument) are JSON-RPC errors -32602, before anything runs.

**Consequences.** `unknown` never surfaces as an error, so it is never read as a refusal of the tool or a no. An agent branches on `structuredContent.verdict`, as it would on the command line's output.

- motivated_by:: [[decisions#One verdict vocabulary for every tool]] {weight: primary}
- motivated_by:: [[decisions#Demo never claims non-entailment]] {weight: secondary}
- introduced_by:: [[changes#add-mcp-server]]

## JSON verdicts for SHACL and SPARQL

`leanrdf-shacl validate` and `leanrdf-sparql query` gain `--json`, a verdict in the shared vocabulary, so that the MCP server can pass their output through like the others.

**Context.** The two oldest command lines print a Turtle report and SPARQL result formats, with no verdict and no theorem.

**Decision.** SHACL: `proven` (exit 0) when the data conforms, by `validateSchema_conforms`; otherwise `rejected` with the exit code 1 the command line already had (as `leanrdf-gate` reports a shape rejection), its results (`validateSchema_sound`) and undetermined focus nodes (`validateSchema_undetermined`). SPARQL: `proven` with `executeRows_answer`, which covers the rows; the parser, the query form and the writers stay untrusted, and the documentation says so. Input errors are `input-error` (exit 3), on standard output with `--json`. Without `--json` both command lines are unchanged; their logic already lived in library functions, `runCommand`, so nothing moved.

**Consequences.** Every tool of the server has one JSON shape to branch on. A SPARQL answer is not an entailment: the description of `query` says that a missing row is not a refutation.

- motivated_by:: [[decisions#One verdict vocabulary for every tool]] {weight: primary}
- motivated_by:: [[decisions#Undetermined is a third outcome, not a violation]] {weight: secondary}
- introduced_by:: [[changes#add-mcp-server]]

## Line-delimited JSON-RPC without a library

The server reads and writes one JSON-RPC 2.0 message per line with `Lean.Json`, and answers `initialize`, `ping`, `tools/list` and `tools/call`.

**Context.** MCP's stdio transport is newline-delimited JSON-RPC. Lean has a JSON parser in core and no MCP library.

**Decision.** `handle`, `handleLine` and `serve` in `LeanRDFMcp/Server.lean`: notifications get no answer; a line that is not JSON is -32700 with `id` null, a batch or a message without a method -32600, an unknown method -32601. `initialize` echoes the client's protocol version when it is `2025-06-18`, `2025-03-26` or `2024-11-05`, and answers `2025-06-18` otherwise. Standard output carries protocol messages only; the one log line goes to standard error. Each tool's input schema is built from the same parameter list as its flag mapping. Rejected: an SDK in another language around the executables, which would add a runtime and a second implementation of the argument mapping.

**Consequences.** No new dependency. The server ignores what it does not serve (resources, prompts, cancellation), which MCP allows for a server that declares only the tools capability.

- motivated_by:: [[constraints#Model Context Protocol 2025-06-18]] {weight: primary}
- motivated_by:: [[decisions#Dependency-free core package]] {weight: secondary, note: "no dependency beyond Lean core"}
- introduced_by:: [[changes#add-mcp-server]]

## Release the checkers, not the Elpi tools

The release tarballs and the image ship the seven command lines with `--json` and `leanrdf-mcp`; the Elpi tools and the maintainers' tools are built from source.

**Context.** F13 asks that no Lean toolchain be needed to *check*. The checkers are `leanrdf-check`, `leanrdf-decide`, `leanrdf-shacl`, `leanrdf-sparql`, `leanrdf-gate`, `leanrdf-policy` and `leanrdf-sg`; `leanrdf-mcp` serves them to agents. `leanrdf-demo`, `leanrdf-oxilite` and `leanrdf-classify` search with lean-elpi, whose native Elpi build would have to be made on every release platform.

**Decision.** `scripts/dist.sh` lists the eight executables by package; `scripts/check_release.py` fails if it names an executable of `elpi/`, `fuzz/` or `trust/`. Rejected: shipping every `lean_exe`, which brings lean-elpi's native build into the release for tools whose answers the shipped checkers check anyway.

**Consequences.** A user who needs certificates from a search builds `leanrdf-elpi`, or uses `leanrdf-decide`, which needs no Elpi, and checks the result with the shipped `leanrdf-check` ([[simplifications#No Elpi tools in the release]]).

- motivated_by:: [[constraints#No Lean toolchain to check]] {weight: primary}
- motivated_by:: [[decisions#Elpi finds, Lean checks]] {weight: secondary, note: "the checker is what must travel"}
- motivated_by:: [[decisions#An MCP server package without Elpi]] {weight: secondary}
- introduced_by:: [[changes#add-distribution]]

## Statically linked executables in a tarball

Each release platform gets one tarball of stripped executables that link only the system's C and C++ libraries, with the licences, a README and `SHA256SUMS`.

**Context.** Lean's `leanc` links the Lean runtime and the compiled libraries statically: on macOS arm64, `otool -L` shows only `/usr/lib/libc++.dylib` and `/usr/lib/libSystem.B.dylib`; on Linux, `ldd` shows only the C library and its companions. An executable is about 120 MB, 86 MB stripped.

**Decision.** `scripts/dist.sh` builds each executable in its package, strips it (on macOS then signs it ad hoc, as arm64 requires a valid signature), fails if a shared library outside the system's is linked, and writes `leanrdf-VERSION-OS-ARCH.tar.gz` and its `.sha256`, VERSION being `LeanRDF.release`. `scripts/dist-smoke.sh` runs the unpacked executables with an empty environment and `PATH=/usr/bin:/bin`. Rejected: shipping the toolchain's shared libraries, which nothing links; a multi-call executable, which would rename every command line; xz or zstd, which not every `tar` reads.

**Consequences.** No Lean toolchain is needed to check; the linkage check keeps it so. The tarballs are large (about 250 MB compressed). Stripping removes symbols only; the code is the code CI tests.

- motivated_by:: [[constraints#No Lean toolchain to check]] {weight: primary}
- introduced_by:: [[changes#add-distribution]]

## Publish only on a tag push

`.github/workflows/release.yaml` builds and tests on every run, and publishes (provenance, release assets, the image) only for a pushed tag `v*` that names the release version.

**Context.** Release assets are what third parties trust without building; an asset from an untagged commit would carry a version it does not have.

**Decision.** Every run builds tarballs on `ubuntu-latest` and `macos-latest` with the pinned toolchain, smoke-tests them, uploads them as workflow artifacts, and builds and runs the image. A tag push (or a dispatch on a tag with `dry_run` false; `dry_run` defaults to true) also checks that the tag is `v` + `LeanRDF.release`, records SLSA build provenance with `actions/attest-build-provenance`, attaches the tarballs and `SHA256SUMS` with `gh release upload`, making a draft release if none exists, and pushes `ghcr.io/volland/rdf-lean:VERSION` and `:latest`. Write permissions are granted to the publishing jobs only. Rejected: publishing from `main`; signing with a long-lived key, which provenance tied to the workflow makes unnecessary.

**Consequences.** `gh attestation verify` ties each tarball to this workflow and the tagged commit. `scripts/check_release.py` checks the triggers, guards, permissions and action majors.

**Amendment (v0.10.0).** The first tag run built both tarballs and was refused by ghcr.io when pushing the image; the attach job needed the image job, so no file reached the release. The tarballs no longer wait for the image, and a dispatch with `dry_run` false and the input `tag` builds the commit of that existing tag and publishes for it, so a release is completed without moving its tag. Its provenance names the workflow run from `main` and the commit it built.

**Amendment (v0.12.0).** Publishing 0.11.0, ghcr.io twice dropped the connection mid-push (`EOF`) after the layers had uploaded; a re-run of the failed job published it. The push now retries each tag up to five times with a growing pause; layers already uploaded are skipped on retry.

- motivated_by:: [[decisions#Dual licence, CI and a tagged release]] {weight: primary}
- motivated_by:: [[decisions#Layers as packages in one repository]] {weight: secondary, note: "one version, one tag, one set of assets"}
- introduced_by:: [[changes#add-distribution]]

## A container image without an entrypoint

The image `ghcr.io/volland/rdf-lean` holds the eight executables on `PATH` in a slim Debian, run as a non-root user in `/work`; the command names the executable.

**Context.** Agents and CI systems that cannot install a tarball run containers; MCP hosts start servers as commands.

**Decision.** A multi-stage `Dockerfile`: the build stage installs elan and the pinned toolchain and runs `scripts/dist.sh`, so the image and the Linux tarball are built the same way; the final stage is `debian:bookworm-slim` with the staged directory, a user with uid 10001, and `CMD ["leanrdf-check", "--help"]`. Rejected: `ENTRYPOINT ["leanrdf-mcp"]`, which would hide the checkers behind `--entrypoint`; an image per executable.

**Consequences.** `docker run IMAGE leanrdf-check …` and `docker run -i IMAGE leanrdf-mcp` both work. The image is linux/amd64 only on the registry.

- motivated_by:: [[constraints#No Lean toolchain to check]] {weight: primary}
- motivated_by:: [[decisions#Statically linked executables in a tarball]] {weight: secondary}
- introduced_by:: [[changes#add-distribution]]

## Wrappers spawn the command lines

The Python and TypeScript wrappers build each command line from the MCP server's parameter lists, run the executable with `--json` and return its verdict; only exit 3 raises.

**Context.** Python and TypeScript agent frameworks call libraries, not processes. LeanRDF's verdicts are already JSON, and `leanrdf-mcp` already fixes argument names and flags for every tool.

**Decision.** `leanrdf` (Python ≥ 3.9, standard library) and `@leanrdf/client` (Node.js ≥ 18, no runtime dependencies) copy the MCP server's tools as data (keys, flags, kinds, order), spawn the executable found in `LEANRDF_BIN` or on `PATH`, and return `verdict`, `exit`, `theorem` and `raw`. Exit 3 raises an input error, as only input errors are tool errors in the MCP server; `unknown`, `rejected`, `inconsistent` and `refuted` are returned. Rejected: an MCP client inside each wrapper, a protocol layer that adds no guarantee; a native binding through Lean's FFI, which needs a Lean toolchain to build.

**Consequences.** The wrappers add nothing to the trusted base and no verdict of their own. Their tests check the MCP server's own argument-mapping expectations and every tool on `examples/`, so a drift from the server's mapping fails them.

- motivated_by:: [[decisions#The MCP server passes verdicts through]] {weight: primary}
- motivated_by:: [[decisions#Only input errors are tool errors]] {weight: primary}
- motivated_by:: [[decisions#One verdict vocabulary for every tool]] {weight: secondary}
- introduced_by:: [[changes#add-distribution]]

## Domain rules are trusted axioms

User rules are axioms of the interpretations: entailment under them is `∀ I, regime I → SatisfiesRules R → I ⊨ g → I ⊨ q`, and every verdict names them as trusted input.

**Context.** Business rules ("a contractor with an active NDA may read design documents") are outside every W3C semantics. Baking them into the data hides what a verdict rests on; proving them is not possible, because they are definitions.

**Decision.** `SatisfiesRule`, `SatisfiesRules` and `SimpleEntailsUnder`, `RDFEntailsUnder`, `RDFSEntailsUnder`, `OWLEntailsUnder`. A rule of `R` is sound in the class "regime and `R`" by definition (`Rule.soundIn_satisfies`), so the existing checkers, run with `regimeRules ++ R`, prove `g ∪ R ⊨ q` (`checkQuery_sound_under` and the others). The envelope carries `axioms` (names and the digest of the canonical rule text) and the digest of the regime extended by `R`; `Envelope.verifyUnder` rejects any mismatch. Text and JSON verdicts list the rules with "trusted input: the verdict rests on these domain rules, which are assumed, not proven". With `R = []` everything is the regime's (`rdfsEntailsUnder_nil`, `checkQuery_under_nil`, `rulesDigestUnder_nil`). Rejected: encoding rules as OWL axioms, which cannot express most of them and would still be trusted; materializing them into the data.

**Consequences.** Trust moves to the rules, and the verdict says so. A certificate cannot be checked under other rules than the ones it was found with. Every existing certificate and digest is unchanged.

- motivated_by:: [[decisions#Axiom-clean library]] {weight: secondary}
- motivated_by:: [[decisions#Rules digest from a canonical rendering]] {weight: primary}
- motivated_by:: [[decisions#One verdict vocabulary for every tool]] {weight: secondary}
- introduced_by:: [[changes#add-domain-rules]]

## N3 subset for domain rules

Domain rules are written as N3 rules, `{ body } => { head } .` with a `# name:` comment, read with the Turtle parser.

**Context.** Users need one syntax for rules over RDF terms: IRIs, prefixed names, literals with datatypes. A rule must have a name for the certificate's nodes and the envelope.

**Decision.** `LeanRDF/Parse/Rules/N3.lean`: `@prefix` and `@base`, `?v` variables (mapped to a reserved IRI namespace so the Turtle parser reads each block), exactly one head triple, and the six `math:` comparisons as `Guard.valueCompare`. Unsafe rules, blank nodes, missing or duplicate names and names of regime rules are refused, with line and column. Input is bounded (10,000 rules, 64 body patterns, the N-Triples term depth). Rejected: a Datalog syntax, which needs its own terms for IRIs and literals; SWRL or SHACL rules, which are heavier and have no small Horn subset that maps one to one to `Rule`.

**Consequences.** Rules files are readable by N3 reasoners (EYE) and by LeanRDF alike; the parser reuses the Turtle term grammar and its errors.

- motivated_by:: [[constraints#Notation3 rules]] {weight: primary}
- motivated_by:: [[constraints#Turtle grammar]] {weight: secondary}
- introduced_by:: [[changes#add-domain-rules]]

## Countermodels check domain rules over sorts

A countermodel under domain rules is accepted when `checkCountermodel` accepts it and every rule holds over its sorts, for every assignment of the rule's variables, with guards ignored.

**Context.** A REFUTED verdict under `R` needs a model of the regime that also satisfies `R`. Presentations interpret terms by sorts; comparisons need literal values, which a sort does not carry.

**Decision.** `checkRulesModel` (`ruleOK_sound`): a rule holds if, for every assignment over the sorts, a body that holds implies a head that holds, with guards dropped. Dropping a guard only weakens the body, so acceptance is sound; a model that satisfies a rule only because a comparison fails is rejected. The rule check has its own budget. `leanrdf-decide` answers UNKNOWN (`incomplete under domain rules`) when no candidate passes. Rejected: evaluating guards over sorts, which needs the value of each literal sort for a small gain.

**Consequences.** REFUTED under domain rules is sound (`checkCountermodelUnder_sound_rdfs`); some non-entailments with comparisons are UNKNOWN.

- motivated_by:: [[decisions#Domain rules are trusted axioms]] {weight: primary}
- introduced_by:: [[changes#add-domain-rules]]

## SPARQL under a regime runs over the decide closure

Under `--regime rdf|rdfs` and `--axioms`, the proven SPARQL evaluator runs unchanged over the saturation of `leanrdf-decide` under the regime's rules and the domain rules.

**Context.** Plain matching misses every row that needs a subclass, subproperty, domain or range step. `leanrdf-decide` already saturates a graph under `rulesUnder r R` with every derived triple certified (`saturate_sound`), and the evaluator is proven against the algebra (`runQuery_answer`).

**Decision.** `closure r R g = (saturate (rulesUnder r R) g).concl`; the query's default graph becomes `regimeGraph r R g`, the closure less its triple-term triples when the data has none (RDFS's two RDF 1.2 axiomatic propositions, which no basic query matches and which break D2 of the fragment). `closure_entails`, `bgp_entailed` and `positive_entailed` say every solution of a basic graph pattern, a join, union or filter of them, is backed by entailed instances; `regimeRows_answer` says the rows are the algebra's answer over that dataset. Named graphs are kept as loaded. Rejected: rewriting the query into property paths, which needs a proof per operator and cannot express domain rules; calling the decision procedure per triple pattern, which duplicates the algebra proofs; keeping the triple-term triples, which would mark every RDFS answer incomplete.

**Consequences.** Every row under a regime is entailed, with the same evaluator and the same algebra theorem; the cost is a saturation per query.

- motivated_by:: [[constraints#SPARQL 1.1 Entailment Regimes]] {weight: primary}
- motivated_by:: [[decisions#A proven reference evaluator for SPARQL]] {weight: primary}
- motivated_by:: [[decisions#Saturation in Lean with a universe bound]] {weight: secondary}
- motivated_by:: [[decisions#Domain rules are trusted axioms]] {weight: secondary}
- introduced_by:: [[changes#add-sparql-entailment]]

## Completeness of a regime query is decided per answer

A regime verdict says `complete: true` only when the V1 completeness theorem covers the query's basic graph patterns, decided per run; otherwise the answer is relative to the closure.

**Context.** `MINUS`, `NOT EXISTS`, `OPTIONAL` and aggregates read absence. Soundness alone makes their answers correct for the closure, not for the regime. V1 proves completeness on `Fragment r g q`, for one query graph, but a pattern's variables range over every term.

**Decision.** `VocabComplete r g`: rdf or rdfs, no triple term in the data, no blank node and no clash in the closure, and D3 to D8 and D11 for the closure's vocabulary, with a probe graph of one triple `⟨i, i, i⟩` per IRI standing in for every query over it; `vocabComplete?` decides it (`vocabComplete?_iff`). Under it, `closure_complete` gives `Entails r g {t} ↔ t ∈ closure` for basic triples over the vocabulary (`fragment_of_vocab`, then V1), and `bgp_complete` turns entailed instances into solutions. The command line adds the query-side conditions: no domain rules, every IRI and literal of the query in the regime graph, no property path, no `GRAPH`. Under simple without rules the answer is plain matching, complete by `executeRows_answer`. Rejected: deciding `Fragment` for the query graph alone, which says nothing about the instances of its variables; claiming completeness under RDFS always, which would make a `MINUS` answer a false claim of absence on graphs outside V1.

**Consequences.** `complete: true` is a theorem-backed claim; `complete: false` names its reason, and the rows are still entailed. Some complete answers are reported as not complete, for example a query naming an IRI the data does not mention.

- motivated_by:: [[decisions#Completeness relative to a decidable fragment]] {weight: primary}
- motivated_by:: [[decisions#The fragment as a Boolean the tools can report]] {weight: secondary}
- motivated_by:: [[constraints#SPARQL 1.1 Entailment Regimes]] {weight: secondary}
- introduced_by:: [[changes#add-sparql-entailment]]

## Regime queries live in a second library of leanrdf-sparql

`leanrdf-sparql` requires `leanrdf-decide`, and the regime modules form a second library, `LeanRDFSparqlEntail`, whose roots are under `LeanRDFSparql.Entail`.

**Context.** The regime command needs the saturation and the V1 theorems of `leanrdf-decide`, and the executable `leanrdf-sparql` is named in `scripts/dist.sh`, the container, CI, the trust manifest and the docs. A `require` applies to a whole package.

**Decision.** `require «leanrdf-decide» from "../decide"` in `sparql/`, with the regime code in `LeanRDFSparql/Entail/` as the library `LeanRDFSparqlEntail`; `SparqlMain` imports it, so the executable keeps its name and its package. `import LeanRDFSparql` imports nothing of `leanrdf-decide`, and Lake compiles only imported modules, so a user of the library builds what it built before; it does resolve `leanrdf-decide` and its requirements, all in this repository. Rejected: a new package with its own executable, which renames or moves `leanrdf-sparql` across the release, CI and the MCP server; putting the glue in `leanrdf-decide`, which would make the decision package require the SPARQL evaluator.

**Consequences.** `fuzz/`, `mcp/` and `trust/` resolve `leanrdf-decide` through `leanrdf-sparql`; the trust manifest finds the new modules under the `LeanRDFSparql` root it already maps to `leanrdf-sparql`.

- motivated_by:: [[constraints#Lake requires per package]] {weight: primary}
- motivated_by:: [[decisions#Layers as packages in one repository]] {weight: secondary}
- introduced_by:: [[changes#add-sparql-entailment]]

## The assurance pack reads what the build already checks

`scripts/assurance.py` packages existing evidence: the generated trust manifest, `tg.md/simplifications.md`, and the W3C counts each runner pins with `#guard_msgs`; it adds no runner and no trusted code.

**Context.** Every W3C runner checks its suite while its test library builds and pins its counts, so a changed count fails the build. SHACL Core prints its counts from its test driver. The trust manifest is generated from the Lean environment. The Elpi suites need `lean-elpi`, which the release does not build.

**Decision.** The W3C report reads the pinned values through a table in the script naming, per suite, the runner, the `#eval` and the meaning of each component, compares the syntax suites' counts with their generated `index.txt`, and runs `lake test` in `shacl/` for SHACL Core. Each suite says where it was checked: in the pack's build, or in a CI job. The simplifications are parsed as `trust/LeanRDFTrust/Simplifications.lean` parses them and compared with the manifest's list. Rejected: a `--report` flag per runner, which needs a second entry point per suite for counts the build already pins; running every suite again in the release, which needs `lean-elpi`; a hand-written table of counts, which drifts.

**Consequences.** A renamed `#eval` or a changed tuple fails the script and its CI step instead of producing a wrong report. The Elpi suites are reported from their pinned counts, checked by CI, not by the release build ([[simplifications#Some W3C counts are checked in CI, not in the pack build]]).

- motivated_by:: [[constraints#Assurance pack contents]] {weight: primary}
- motivated_by:: [[decisions#The manifest is generated from the environment]] {weight: secondary, note: "the same rule: nothing written by hand"}
- introduced_by:: [[changes#add-assurance-pack]]

## The assurance pack travels with the tarballs

The Linux leg of the release workflow's `binaries` job builds the pack after the smoke test into `dist/`, so the unchanged `publish` job lists it in `SHA256SUMS`, attests it and uploads it with the executables.

**Context.** The `publish` job reads every `.tar.gz` and `.tar.gz.sha256` of the `leanrdf-*` artifacts, writes `SHA256SUMS`, attests `out/*.tar.gz` and uploads them; the release contract pins its `needs: [binaries]`. It holds `contents: write` and `id-token: write`.

**Decision.** One step in the Linux leg, after `scripts/dist-smoke.sh` (whose glob `dist/leanrdf-*.tar.gz` must not see the pack): `python3 scripts/assurance.py --dist dist --tarball dist`, with `--version "$TAG"` when publishing. The pack tarball is byte-reproducible: sorted entries, owner 0, the commit time. The job's timeout rises to 180 minutes. On pull requests the `trust` CI job builds a dry-run pack from the manifest it generates. Rejected: a separate job that `publish` needs, which changes the pinned `needs` and builds the proven packages twice; building in `publish`, which runs a long build with write and token permissions.

**Consequences.** `gh attestation verify` and `sha256sum -c SHA256SUMS` work for the pack as for the executables. `scripts/check_release.py` checks the step, its order and the CI dry run.

- motivated_by:: [[decisions#Publish only on a tag push]] {weight: primary}
- motivated_by:: [[constraints#Assurance pack contents]] {weight: secondary}
- introduced_by:: [[changes#add-assurance-pack]]

## The compliance mapping points to evidence only

`compliance-mapping.md` maps EU AI Act Art. 12 and 15 and ISO/IEC 42001 Annex A controls to files and outputs that exist in the release, says "not provided" elsewhere, and calls itself an engineering mapping, not legal advice.

**Context.** Auditors and providers of AI systems ask how a component supports record-keeping and accuracy obligations. LeanRDF is a component; the obligations fall on the provider or organization.

**Decision.** Each row names a piece of evidence: JSON verdicts, envelopes with RDFC-1.0 digests and the write gate's records for record-keeping; theorems, simplifications, the W3C report and fuzzing for accuracy and robustness; digests and provenance for the supply chain. Articles and controls are cited by number with a short paraphrase of their subject, and the reader is told to check them against the official texts. Rejected: quoting the regulation, which must then track amendments and invites reading the page as a legal opinion; a conformity checklist, since a component cannot conform on behalf of a system.

**Consequences.** The mapping changes only when the evidence does. It states no compliance.

- motivated_by:: [[constraints#EU AI Act and ISO/IEC 42001]] {weight: primary}
- motivated_by:: [[constraints#Assurance pack contents]] {weight: secondary}
- introduced_by:: [[changes#add-assurance-pack]]

## Minimization by backward reachability

`Certificate.minimize q c` keeps the nodes the query's instances and the clash reach through premises, renumbered in order; `minimize_accepted` proves acceptance is kept for every rule list.

**Context.** A certificate may hold nodes no answer needs: a shared certificate for many answers, padding, or a finder's by-products. `checkQuery` reads the nodes and the query, not the goals.

**Decision.** The roots are the nodes concluding an instance of a query triple under the mapping, and the clash premises. A backward pass marks the roots and the premises of every marked node; `renumber` keeps the marked nodes and maps ids through a rank table. `minimize_used` states reachability-minimality; `minimize_length_le` and `minimize_node` bound and relate the result. The command line checks the result again before it reports or writes it. Rejected: roots from the goals (`Certificate.prune` of `leanrdf-decide`), since the checker does not read goals and no theorem would hold for every input; a runtime fallback to the input, which makes acceptance trivial; a search for a smallest derivation.

**Consequences.** A certificate for many answers is cut to one answer's derivation (84 → 9 nodes in `examples/explanations/`). The envelope is kept; `--emit-envelope` binds the minimized certificate to the query checked.

- motivated_by:: [[decisions#Axiom-clean library]] {weight: secondary}
- motivated_by:: [[decisions#The envelope is untrusted metadata]] {weight: secondary}
- introduced_by:: [[changes#add-faithful-explanations]]

## Explanations are read off accepted certificates

An explanation is the steps of a certificate the verified checker accepted, minimized: each step is a node with its conclusion, rule and premises; `explain_faithful` proves each is a node of the certificate and derivable.

**Context.** A finder's explanation can be circular or wrong (oxilite's `why`), and a story written beside a proof is checked by nothing.

**Decision.** `explanationOf` maps nodes to steps (fact, rule, or domain rule, marked as assumed) and query triples to the step concluding them. `leanrdf-check --explain` renders it only after the checker accepted the certificate and its minimization; the text tree names a shared step once. A rejected certificate explains nothing. Rejected: explaining by search; explaining the certificate as given, which shows other answers' derivations.

**Consequences.** The MCP tool `explain`, the wrappers' `explain` and `leanrdf-decide --explain` give the same JSON. Domain rules are listed as the explanation's assumptions.

- motivated_by:: [[constraints#oxilite explanations can be circular]] {weight: primary}
- motivated_by:: [[decisions#The MCP server passes verdicts through]] {weight: secondary}
- introduced_by:: [[changes#add-faithful-explanations]]

## Refutations are explained by the model

For an accepted countermodel, `--explain` lists the ground query triples the model makes false, computed with the model checker's own satisfaction function.

**Context.** A countermodel is a finite model of the data where the query fails; the checker evaluates every assignment of the query's blank nodes.

**Decision.** List the ground query triples that are false in the model; say when a query has blank nodes and so no single false triple. Rejected: a failing triple per assignment, exponential in the blank nodes and unreadable.

**Consequences.** The NDA example explains Dave's refusal by `ex:dave ex:mayRead ex:spec42` being false in the model.

- motivated_by:: [[decisions#Explanations are read off accepted certificates]] {weight: primary}
- introduced_by:: [[changes#add-faithful-explanations]]

