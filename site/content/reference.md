---
title: Reference
summary: The modules of every LeanRDF package, and their main definitions and theorems.
---
# Reference

Five Lake packages share one repository. `leanrdf` (the root) has no dependencies; `leanrdf-sparql`, `leanrdf-owl` and `leanrdf-shacl` require only `leanrdf`; `leanrdf-elpi` (`elpi/`) requires `leanrdf`, `leanrdf-owl` and lean-elpi v0.3.3. All use Lean 4.37.0-rc1. [Packages and installation](/docs/packages/) explains how to depend on each, and the [documentation](/docs/) has a guide per package.

```lean
-- lakefile.lean of a project using the model and the checker
require leanrdf from git "https://github.com/Volland/rdf-lean" @ "main"
-- or a sub-package, by its directory
require «leanrdf-shacl» from git "https://github.com/Volland/rdf-lean" @ "main" / "shacl"
```

## leanrdf

| Module | Main contents |
|---|---|
| `LeanRDF.Core.Term` | `IRI`, `BlankNode`, `Direction`, `Literal` (`typed`, `lang`, `dirLang`), `Term` (`iri`, `bnode`, `lit`, `triple`), `Term.Basic` |
| `LeanRDF.Core.Literal` | `Literal.datatype`, `mk?`, `lang'`, `dirLang'`, `direction?`, `str`, `WellFormed` |
| `LeanRDF.Core.Triple` | `Triple`, `WellFormed` (strict RDF 1.2), `mk?`, `renameBNodes`, `toTerm`, `Basic`, `Term.asTriple?` |
| `LeanRDF.Core.Graph` | `Graph`, `empty`, `insert`, `union`, `singleton`, `ofList`, `toList`, `size`, `mem_*`, `Basic`, `Basic_union` |
| `LeanRDF.Core.Iso` | `Graph.Iso`, `Iso.refl` |
| `LeanRDF.Core.Vocab` | `rdf.*`, `rdfs.*`, `xsd.string`, `rdf.member n` |
| `LeanRDF.Parse.NTriples.*` | `NTriples.parse`, `parseTriples`, `parseTerm`, `ParseError`, `Graph.toNTriples`, `Term.toNTriples` |
| `LeanRDF.Parse.Turtle.*` | `Turtle.parse src base`, `parseTriples`, `parseTriG`, `resolve` |
| `LeanRDF.Core.Dataset` | `Quad`, `Dataset`, `defaultGraph`, `namedGraph`, `graphNames`, `unionGraph`, `ofGraph`, `mem_*` |
| `LeanRDF.Parse.NQuads.*` | `NQuads.parse`, `NTriples.parseQuads`, `Dataset.toNQuads` |
| `LeanRDF.Parse.TriG.Parser` | `TriG.parse src base` |
| `LeanRDF.Xsd.*` | `Literal.value?`, `XsdValue`, `XsdValue.compare?`, `canonicalInteger`, `canonicalDecimal?`, `canonicalDouble`, `DateTime` |
| `LeanRDF.Semantics.Interpretation` | `SimpleInterp`, `denote`, `Holds`, `Satisfies`, `InClass`, `DInterp` |
| `LeanRDF.Semantics.RDFS` | `RDFConditions`, `RDFSConditions`, `IsRDF`, `IsRDFS`, `RDFSCore`, `IsRDFS.toCore` |
| `LeanRDF.Semantics.Entails` | `Graph.SimpleEntails`, `DEntails`, `RDFEntails`, `RDFSEntails` |
| `LeanRDF.Entailment.Rule` | `Pat`, `TPat`, `Guard`, `Rule`, `RangeRestricted`, `UniqueNames` |
| `LeanRDF.Entailment.Rules` | `rdfs2` … `rdfs13`, `rdfD2`, `grdfD1String`, `grdfD1Lang`, `axiomRules`, `rdfsRules` |
| `LeanRDF.Entailment.Derivation` | `Derives`, `Triple.instantiate` |
| `LeanRDF.Entailment.Soundness` | `Rule.Sound`, `rdfsRules_sound`, `Derives.sound`, `Derives.sound_graph` |
| `LeanRDF.Cert.Check` | `Node`, `Certificate`, `check`, `checkQuery`, `check_sound`, `checkQuery_sound`, `checkB_sound`, `checkQueryB_sound` |
| `LeanRDF.Cert.Json` | `Certificate.render`, `Certificate.parse`, `Certificate.toJson`, `Certificate.ofJson` |
| `LeanRDF.Cert.Datalog` | `toDatalog` (CertifyingDatalog `GraphProblemInput`) |

## leanrdf-elpi

| Module | Main contents |
|---|---|
| `LeanRDFElpi.Encode` | `encodeTerm`, `decodeTerm`, `encodeTriple`, `decodeTriple` |
| `LeanRDFElpi.Codegen` | `stepClauses` (rules to Elpi clauses) |
| `LeanRDFElpi.Saturate` | `program`, `saturate`, `Entry`, `Closure` |
| `LeanRDFElpi.Certify` | `certify`, `entailmentCertificate` (any rule list: `saturate rules g` then `certify`) |
| `LeanRDFElpi.Demo` | `run`, `verdict`; executable `leanrdf-demo` |
| `LeanRDFElpi.Classify` | `classify`, `Edge`, `render`; executable `leanrdf-classify` |
| `LeanRDFElpi.Oxilite.*` | `parseResults`, `patternQuery`, `instantiate`, `WhyNode`, `certificateOfWhy`, `certifyByElpi`, `certifyByWhy`, `Profile`, `run`, `runMaterialized`; `lake exe leanrdf-oxilite` |

## leanrdf-sparql

`leanrdf-sparql` (`sparql/`) requires `leanrdf`.

| Module | Main definitions |
|---|---|
| `LeanRDFSparql.Mapping` | `Mapping`, `find?`, `insert`, `merge`, `restrict`, `compatible`, `ext` |
| `LeanRDFSparql.Algebra` | `TermPat`, `TriplePattern`, `Expr`, `Pattern`, `Query`, `subst`, `size` |
| `LeanRDFSparql.Expr` | `Expr.eval`, `ebv`, `termEq`, `termCmp`, `callBuiltin`, `castTo` |
| `LeanRDFSparql.Semantics` | `Spec.bgp`, `Spec.join`, `Spec.leftJoin`, `Spec.minus`, `Spec.evalN`, `Spec.eval` |
| `LeanRDFSparql.Eval` | `Eval.matchTP`, `Eval.bgp`, `Eval.evalN`, `Eval.eval` |
| `LeanRDFSparql.BgpCorrect`, `Correct`, `Query` | `bgp_perm`, `evalN_perm`, `eval_perm_spec`, `orderBy_sorted`, `Spec.Answer`, `Eval.runQuery`, `runQuery_answer` |
| `LeanRDFSparql.Syntax`, `Parser` | `SQuery`, `GElem`, `parseQuery`, `validateQuery`, `translateQuery`, `SQuery.toAlgebra` |
| `LeanRDFSparql.Results`, `Run` | `Answer`, `toJson`, `toXml`, `toCsv`, `toTsv`, `ofJson`, `ofXml`, `ofTsv`, `execute`, `runCommand`; `lake exe leanrdf-sparql` |
| `LeanRDFSparql.Hash` | `md5`, `sha1`, `sha256`, `sha384`, `sha512` |
| `LeanRDF.Text.Regex` (core) | `compile`, `isMatch`, `replace` |

## leanrdf-owl

`leanrdf-owl` (`owl/`) requires `leanrdf`; `leanrdf-elpi` requires it for the OWL profile.

| Module | Main definitions |
|---|---|
| `LeanRDFOwl.Vocab` | the OWL IRIs (`Owl.sameAs`, `Owl.inverseOf`, …), `owlAxioms` |
| `LeanRDFOwl.Semantics` | `OWLConds`, `OWLCore`, `DInterp.IsOWL`, `Graph.OWLEntails`, `sameAs_iff` |
| `LeanRDFOwl.Rules` | the 51 OWL 2 RL rules, `owlRLDerivationRules`, `owlRLRules`, `owlRules` |
| `LeanRDFOwl.Soundness` | one `*_sound` per rule, `owlRules_sound`, `Derives.owl_sound`, `Derives.owl_sound_graph` |
| `LeanRDFOwl.Templates` | the fourteen list templates, `listLengths`, `listRules`, `owlRulesFor`, `owlELRulesFor`, `owlClashRulesFor`, the caps |
| `LeanRDFOwl.TemplateSoundness` | one `*_sound` per template, `ListTemplate.instance_sound`, `listRules_sound`, `Derives.owlFor_sound_graph`, `checkClash_sound_owlFor` |
| `LeanRDFOwl.Lists`, `EL`, `ELSoundness` | `ListOf`, `intersection_two`, `intersection_three`, the EL rules, `elRules`, `owlELRules`, `elRules_sound`, `Derives.el_sound` |

## leanrdf-shacl

`leanrdf-shacl` (`shacl/`) requires `leanrdf`.

| Module | Main definitions |
|---|---|
| `LeanRDFShacl.Path` | `Path`, `ValueNode`, `valueNodes`, `valueNodes_iff`, `closure` |
| `LeanRDFShacl.Shapes` | `Shape`, `Component`, `TermTest`, `Target`, `TermTest.ok`, `Component.iri` |
| `LeanRDFShacl.Semantics` | `VN`, `InstanceOf`, `Conforms`, `CompHolds`, `IsFocus`, `DataConforms` |
| `LeanRDFShacl.Validate`, `Correct` | `results`, `validate`, `Report`, `results_nil`, `validate_conforms`, `validate_sound` |
| `LeanRDFShacl.Read`, `Report`, `Run` | `readShapes`, `Report.toTurtle`, `runCommand`; `lake exe leanrdf-shacl validate` |

## Key theorems

```lean
theorem Derives.sound {g : Graph} {t : Triple} (h : Derives rdfsRules g t) :
    g.RDFSEntails (Graph.singleton t)

theorem Derives.sound_graph {g q : Graph} (μ : BlankNode → Term)
    (h : ∀ t ∈ q, Derives rdfsRules g (t.instantiate μ)) : g.RDFSEntails q

theorem check_sound (h : check rules g c = .ok t) : Derives rules g t

theorem checkQuery_sound (h : checkQuery RDFS.rdfsRules g q c = .ok ()) : g.RDFSEntails q

-- XSD values: canonical forms read back, comparison is the order of Int and Rat
theorem Xsd.parseInteger_canonical (n : Int) : parseInteger (canonicalInteger n) = some n
theorem Xsd.parseDecimal_canonical (q : Rat) (s : String) (h : canonicalDecimal? q = some s) :
    parseDecimal s = some q
-- SPARQL: the evaluator computes the semantics
theorem evalN_perm (n : Nat) (D : Dataset) (G : Graph) (P : Pattern) :
    Eval.evalN n D G P ~ Spec.evalN n D G P
theorem runQuery_answer (D : Dataset) (q : Query) : Spec.Answer D q (Eval.runQuery D q)
-- SHACL: the report conforms exactly when the data conforms, and every result is real
theorem validate_conforms (G : Graph) (S : List Shape) :
    (validate G S).conforms = true ↔ DataConforms G S
theorem validate_sound (G : Graph) (S : List Shape) {r : Result} (h : r ∈ (validate G S).results) :
    Violation G r
-- OWL 2 RL: every rule is sound for the OWL conditions
theorem owlRules_sound : ∀ r ∈ owlRules, r.SoundIn OWLCore
theorem Derives.owl_sound {g : Graph} {t : Triple} (h : Derives owlRules g t) :
    g.OWLEntails (Graph.singleton t)
theorem Derives.el_sound {g : Graph} {t : Triple} (h : Derives owlELRules g t) :
    g.OWLEntails (Graph.singleton t)

theorem Xsd.compare_integer_iff (a b : Int) :
    ((XsdValue.integer a).compare? (.integer b) = some .lt ↔ a < b) ∧
    ((XsdValue.integer a).compare? (.integer b) = some .eq ↔ a = b)
```

## Design and requirements

The design is a typed graph in `tg.md/` (decisions, constraints, simplifications), and the requirements and scenarios are OpenSpec capabilities in `openspec/specs/`. In a checkout:

```bash
tg search "certificate checker"
tg trace --gaps
```
