---
title: Certificates and the checker
order: 6
summary: The certificate data type and JSON format, what the verified checker accepts and rejects, the soundness theorems, the kernel path for small certificates, and the CertifyingDatalog export.
---
# Certificates and the checker

A certificate is a proof DAG: one node per triple, each a fact of the graph or one rule application whose premises are earlier nodes. The checker in `LeanRDF.Cert` is the only code between an untrusted search and a theorem.

## The data type

```lean
structure Node where
  id : Nat
  conclusion : Triple
  rule : String          -- "fact" for a triple of the graph
  premises : List Nat    -- ids of earlier nodes, in the rule's body order

structure Certificate where
  version : Nat := 1
  nodes : List Node
  goals : List Nat
  mapping : List (BlankNode × Term) := []   -- the instance of a query's blank nodes
  envelope : Option Envelope := none        -- version 2: what the certificate is about

structure Envelope where
  graph : String       -- Graph.digest of the data
  query : String       -- Graph.digest of the query
  rules : RulesRef     -- the rule set's id and rulesDigest
  regime : String
  checker : String     -- the package and version that wrote it
  toolchain : String
  thm : String         -- the theorem an acceptance stands for
```

## JSON

Every term is written in N-Triples syntax, so a certificate is readable on its own and is read back with the N-Triples term parser:

```json
{"version": 1,
 "mapping": [["_:pet", "<http://example.org/rex>"]],
 "goals": [4],
 "nodes": [
   {"id": 0, "conclusion": ["<http://example.org/A>", "<http://www.w3.org/2000/01/rdf-schema#subClassOf>", "<http://example.org/B>"], "rule": "fact", "premises": []},
   {"id": 4, "conclusion": ["<http://example.org/rex>", "<http://www.w3.org/1999/02/22-rdf-syntax-ns#type>", "<http://example.org/B>"], "rule": "rdfs9", "premises": [0, 3]}]}
```

`Certificate.render` writes it and `Certificate.parse` reads it. `mapping` may be omitted. A literal may appear as a subject, because conclusions are generalized triples. Reading JSON is untrusted: a malformed certificate is a parse error, and a wrong one fails the checker.

## Version 2: the envelope

Version 2 adds an `envelope` that says what the certificate is about:

```json
"envelope": {"graph": "sha256:6956dd56…", "query": "sha256:7317c98d…",
             "rules": {"id": "rdfs", "digest": "sha256:3f141744…"}, "regime": "rdfs",
             "checker": "leanrdf-elpi 0.4.0", "toolchain": "leanprover/lean4:v4.35.0",
             "theorem": "checkQuery_sound"}
```

- `graph` and `query` are `Graph.digest`: `sha256:` and the SHA-256 of the graph's RDFC-1.0 canonical N-Quads. They do not depend on triple order or blank-node labels, and other RDFC-1.0 tools compute the same value.
- `rules.digest` is `rulesDigest`: the SHA-256 of one line per rule (name, body patterns, head, guards), in list order. Any change to a rule changes it.

The envelope is untrusted metadata. `checkQuery` never reads it, and no soundness theorem mentions it. A checker verifies it beside the proof by recomputing the digests from what it read (`Envelope.verify`). A wrong envelope can make a check fail, never pass. Both versions are read: version 1 has no envelope, and any other version is an error. `leanrdf-demo` writes version 2.

## What the checker accepts

`checkNode` accepts node `n`, given the conclusions accepted so far, exactly when:

1. `n.id` equals the number of nodes before it, so ids are `0, 1, 2, …` in order and premises can only point backwards (the DAG is acyclic by construction);
2. for `"fact"`: there are no premises and the conclusion is in the graph;
3. otherwise: the rule name is in the rule list, every premise id is an accepted node, the premise triples match the rule's body patterns *in order* under one substitution, every guard holds, and the head instantiated by that substitution is the conclusion.

`check rules g c` checks every node and returns the conclusion of the first goal. `checkQuery rules g q c` checks every node and then that every triple of the query, with its blank nodes replaced by the mapping, is an accepted conclusion.

## The theorems

| Theorem | Statement |
|---|---|
| `check_sound` | `check rules g c = .ok t → Derives rules g t`, for any rule list |
| `checkQuery_derives` | `checkQuery rules g q c = .ok () →` every query triple, instantiated, is derivable |
| `checkQuery_sound` | `checkQuery RDFS.rdfsRules g q c = .ok () → g.RDFSEntails q` |
| `checkB_sound`, `checkQueryB_sound` | the same for the Boolean versions, which `native_decide` can evaluate |

`native_decide` runs the compiled checker, so a theorem proved this way also trusts the Lean compiler: each use adds an axiom `<decl>._native.native_decide.ax_N_M`. The library's own theorems never use it. For small certificates there is a kernel path that does not need it.

## The kernel path

The compiled checker runs over `Graph`, a hash set, and the kernel cannot evaluate `String.hash`. `LeanRDF.Cert.Kernel` has a copy of the checker over `List Triple`, with `Option` and `Bool` results, that `decide +kernel` can evaluate:

| Function or theorem | Statement |
|---|---|
| `checkK rules gl c t`, `checkQueryK rules gl ql c`, `checkClashK` | the checker over lists of triples |
| `checkK_ok`, `checkQueryK_ok`, `checkClashK_ok` | an accepted kernel check is accepted by the compiled checker, on `Graph.ofList gl` |
| `checkK_sound` | `checkK rules gl c t = true → Derives rules (Graph.ofList gl) t` |
| `checkQueryK_sound` (`_rdf`, `_simple`) | `checkQueryK RDFS.rdfsRules gl ql c = true → (Graph.ofList gl).RDFSEntails (Graph.ofList ql)`, and the RDF and simple regimes |
| `checkRegimeK_sound` (in `leanrdf-check`) | `checkRegimeK r gl ql c = true → r.Entails (Graph.ofList gl) (Graph.ofList ql)` |

The kernel checker has no soundness proof of its own: it is proven to accept only what the compiled checker accepts, so `check_sound` and `checkQuery_sound` stay the only statements about semantics. A theorem about literal data then depends only on `propext`, `Classical.choice` and `Quot.sound`:

```lean
private def gl : List Triple := [T (ex "A") sc (ex "B"), T (ex "B") sc (ex "C"), T (ex "x") ty (ex "A")]
private def g : Graph := Graph.ofList gl

theorem x_type_C : Derives rdfsRules g (T (ex "x") ty (ex "C")) :=
  checkK_sound (gl := gl) (c := cert) (by decide +kernel)

theorem g_entails_q : g.RDFSEntails q := checkQueryK_sound (gl := gl) (ql := ql) (c := qcert) (by decide +kernel)
```

The kernel checker accepts only rules whose guards are *kernel-safe* (`Guard.kernelSafe`): `stringLiteral`, `langLiteral` and `dirLangLiteral`. `containerMembership` and `illTypedString` need `String.drop`, `String.toNat?` and `Xsd.isStringLexical`, which the kernel does not reduce, so certificates that use them stay on `native_decide`. A certificate is *small* (`Certificate.isSmallK rules gl ql c`) when the data has at most 64 triples, the query at most 8, the certificate at most 32 nodes, and every rule it uses is kernel-safe. Measured on Lean 4.37.0-rc1, an `rdfs11` chain of 31 nodes over 64 data triples checks in the kernel in under 2 seconds; 129 nodes take about 4 seconds.

The theorem is about the literal `gl`, not about a file: the parsers are `partial`, so the kernel cannot read `pets.nt`. `leanrdf-check --emit-lean OUT.lean` writes an accepted small certificate, its data and its query as Lean literals, with a theorem proven by `checkRegimeK_sound (by decide +kernel)` and `#guard`s that the literals have the triples of the files. The `#guard`s run compiled code and are not part of the theorem. `check/CheckTests/Kernel/` holds one such replay per small accepted query certificate of the recorded corpus, regenerated by `scripts/emit-kernel.sh`. The kernel never verifies an envelope: its digests are SHA-256 over RDFC-1.0, which the kernel does not reduce.

## Clash certificates

A clash certificate says the data has **no model**. It is a version-2 certificate with no goals and a `clash` member: a clash rule, a rule with conclusion `false`, and the ids of the premise nodes in body order.

```json
{"version": 2, "goals": [],
 "clash": {"rule": "cax-dw", "premises": [0, 4, 2]},
 "nodes": [ … the DAG, checked as any certificate … ],
 "envelope": { … "theorem": "checkClash_sound_owlFor" … }}
```

`checkClash rules clashes g c` checks every node, finds the clash rule, and matches the premises against its body in order, with every guard true. `checkClash_sound` is general in the class of interpretations, and it is instantiated three times:

| Theorem | Rules and clash rules | Statement |
|---|---|---|
| `checkClash_sound_owl` | `owlRules`, `owlClashRules` | `¬ ∃ I : DInterp, I.IsOWL ∧ I.Satisfies g` |
| `checkClash_sound_owlFor` | `owlRulesFor g`, `owlClashRulesFor g` | the same |
| `checkClash_sound_el` | `owlELRules`, `owlClashRules` | the same |
| `checkClash_sound_elFor` | `owlELRulesFor g`, `owlClashRulesFor g` | the same |
| `checkClash_sound_rdfs` | `rdfsRules`, `[dClashString]` | `¬ ∃ I : DInterp, I.IsRDFS ∧ I.Satisfies g` |

`checkClash_explodes_owl` derives `g.OWLEntails q` for every `q`. The RDFS clash is the one ill-typed literal over the recognized datatypes: an `xsd:string` containing U+0000, U+FFFE or U+FFFF. Its theorem needs no extra assumption. `DInterp` defines `strVal` exactly on the lexical space of `xsd:string` (`strVal_lex`, `strVal_lex_some`), as RDF 1.2 Semantics §7.1 does, so no D-interpretation gives such a string a value (`DInterp.isWellTyped`). Only version 2 can carry a clash, so an older reader rejects it instead of misreading it.

## Checking a certificate from the command line

`leanrdf-check --data DATA --query QUERY --cert CERT.json --rules REGIME` reads a certificate written by any tool. It verifies the envelope of a version-2 certificate, then runs the checker under one of five regimes (`simple`, `rdf`, `rdfs`, `owl`, `el`). `checkRegime_sound` gives the regime's entailment from an acceptance. See [the command-line tools](/docs/cli/#leanrdf-check).

## CertifyingDatalog export

`toDatalog rules g c` writes the certificate, its rules and its graph as a `GraphProblemInput` of [CertifyingDatalog](https://github.com/knowsys/CertifyingDatalog), the verified Datalog proof checker from TU Dresden. A second checker, developed independently, can then accept the same derivation. `leanrdf-demo --datalog OUT.json` and `leanrdf-datalog` (in `check/`) write one.

Every rule of every rule list is exported:

- a triple is the atom `triple(s, p, o)` over N-Triples constants;
- a guard is a body atom over one predicate per guard kind (`stringLiteral/1`, `langLiteral/1`, `dirLangLiteral/1`, `containerMembership/1`, `illTypedString/1`), backed by a fact for every term of the graph and of the conclusions that the guard accepts;
- a triple-term pattern over variables, as in the six Grdfs14 rules, is a fresh variable with a body atom `tt(?T, s, p, o)`, backed by a fact `tt(c, s, p, o)` for every triple term `c`; a head triple term reuses the variable of the identical body pattern;
- CertifyingDatalog's graph validation accepts any vertex without predecessors, so every graph triple is the rule `triple(s, p, o) :- graph()`, and a fact or axiom node has the predecessor `graph()`. A fake fact then matches no rule.

The CI job `datalog` builds CertifyingDatalog at the commit pinned in `crosscheck/datalog/REV`, on its own toolchain with Mathlib, and checks every certificate of `check/CheckTests/data/datalog.tsv` against its expected outcome (`agree`, `reject` or `not-exportable: <reason>`). LeanRDF never depends on it.
