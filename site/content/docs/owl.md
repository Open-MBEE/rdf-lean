---
title: OWL 2 RL and EL
order: 9
summary: The OWL conditions, the OWL 2 RL and EL rule lists, the soundness theorems, certificates under OWL, and classification.
---
# OWL 2 RL and EL

`leanrdf-owl` extends the RDFS machinery to OWL with rules, not with a new engine. It adds conditions on interpretations taken from the OWL 2 RDF-Based Semantics, rules proven sound under them, and nothing else. Certificates, the checker and Elpi work unchanged. Book chapter [13](/book/owl/) has the details.

## The semantics

| Definition | Meaning |
|---|---|
| `Owl.OWLConds I` | the OWL 2 RDF-Based conditions the rules need (§5): `owl:sameAs` is identity, characteristics of properties, inverses, equivalences, restrictions, `owl:intersectionOf`, and the axiomatic triples |
| `Owl.OWLCore I` | `RDFSCore I ∧ OWLConds I`, the class the rule proofs use |
| `DInterp.IsOWL I` | an RDFS interpretation with the OWL conditions |
| `Graph.OWLEntails g h` | every OWL interpretation that satisfies `g` satisfies `h` |
| `Owl.ListOf I l cs` | `l` denotes an RDF list with members `cs` |
| `Owl.sameAs_iff` | `x owl:sameAs y` holds exactly when `x = y` |

The conditions are a recorded subset of the specification, and a few are kept only in the direction the rules use. The rules stay sound for full OWL 2 RDF-Based entailment, because full entailment has more conditions, so it holds in fewer interpretations. `owl/OwlTests/Model.lean` builds an interpretation that satisfies all the conditions, which shows they are consistent and the theorems are not vacuous. It also has two countermodels: inverse properties need not be equivalent, and sharing a class does not make two things the same.

## Rule lists

| List | Size | Contents |
|---|---|---|
| `Owl.owlRLDerivationRules` | 51 | eq-ref, eq-sym, eq-trans, eq-rep-s/p/o; prp-fp, prp-ifp, prp-symp, prp-trp, prp-spo2 (chains of two and three), prp-eqp1/2, prp-inv1/2; cls-svf1/2, cls-avf, cls-hv1/2, cls-maxc2, cls-maxqc3/4; cax-eqc1/2; the scm-* schema rules |
| `Owl.owlRLRules` | 62 | the derivation rules and 11 axiom rules (prp-ap, cls-thing, cls-nothing1) |
| `Owl.owlRules` | 142 | `RDFS.rdfsRules ++ owlRLRules` |
| `Owl.elRules` | 10 | el-int-e1, el-int-e2, el-int-e1-3, el-int-e2-3, el-int-e3, el-int-i2, el-int-i3, el-ex, el-ex-sub, el-ex-bot |
| `Owl.owlELRules` | 152 | `owlRules ++ elRules` |

The rules whose premises run over an `rdf:List` are templates, expanded per list length of the data:

| List | Templates |
|---|---|
| `Owl.owlListTemplates` | prp-spo2, prp-key, cls-int1, cls-int2, cls-uni, cls-oo, scm-int, scm-uni |
| `Owl.elListTemplates` | el-int-e, el-int-i |
| `Owl.owlListClashTemplates` | prp-adp, cax-adc, eq-diff2, eq-diff3 |

`listLengths g` reads the lengths of the well-formed lists of `g` under the seven list-taking properties, and `owlRulesFor g = owlRules ++ listRules g`, `owlELRulesFor g` and `owlClashRulesFor g` add the instances at those lengths. An instance is an ordinary rule named by its length and selection: `cls-int2-4-3` is `cls-int2` for a list of four, concluding membership in the third class. Lists over 64 members (16 for the pair templates) get no rule and are reported. `prp-spo2-2`, `prp-spo2-3` and the static EL rules stay, and are not generated again.

## Soundness

```lean
theorem owlRules_sound : ∀ r ∈ owlRules, r.SoundIn OWLCore
theorem Derives.owl_sound {g : Graph} {t : Triple} (h : Derives owlRules g t) :
    g.OWLEntails (Graph.singleton t)
theorem Derives.owl_sound_graph {g q : Graph} (μ : BlankNode → Term)
    (h : ∀ t ∈ q, Derives owlRules g (t.instantiate μ)) : g.OWLEntails q
theorem elRules_sound : ∀ r ∈ elRules, r.SoundIn OWLCore
theorem Derives.el_sound {g : Graph} {t : Triple} (h : Derives owlELRules g t) :
    g.OWLEntails (Graph.singleton t)
theorem ListTemplate.instance_sound : ∀ t ∈ owlListTemplates ++ elListTemplates, ∀ n s,
    s ∈ t.selections n → (t.instance n s).SoundIn OWLCore
theorem Derives.owlFor_sound_graph {g q : Graph} (μ : BlankNode → Term)
    (h : ∀ t ∈ q, Derives (owlRulesFor g) g (t.instantiate μ)) : g.OWLEntails q
```

Every instance of every template is sound, for every length and selection, so the code that picks the lengths is not trusted.

## A certificate under OWL

From `owl/OwlTests/Rules.lean`: `ex:hasChild owl:inverseOf ex:hasParent` and `ex:a ex:hasChild ex:b` give `ex:b ex:hasParent ex:a` by prp-inv1.

```lean
private def invCert : Certificate :=
  { nodes := [ ⟨0, T (ex "hasChild") (.iri inverseOf) (ex "hasParent"), "fact", []⟩,
               ⟨1, T (ex "a") (ex "hasChild") (ex "b"), "fact", []⟩,
               ⟨2, T (ex "b") (ex "hasParent") (ex "a"), "prp-inv1", [0, 1]⟩ ]
    goals := [2] }

#guard (check owlRules family invCert).toOption == some (T (ex "b") (ex "hasParent") (ex "a"))
#guard (check RDFS.rdfsRules family invCert).toOption.isNone

theorem family_entails : family.OWLEntails (Graph.singleton (T (ex "b") (ex "hasParent") (ex "a"))) :=
  Derives.owl_sound (checkB_sound (c := invCert) (by native_decide))
```

To let Elpi find OWL certificates, saturate with `Owl.owlRules` (see [The Elpi search](/docs/elpi/)). `leanrdf-oxilite --profile owl` does exactly that.

## Clash rules and inconsistency

A graph with no OWL model entails every query, so a certified entailment from it says nothing. `LeanRDFOwl.Clash` has the twelve fixed-arity OWL 2 RL rules whose conclusion is `false`, as `ClashRule` values: a body and guards, no head.

| Rule | Body |
|---|---|
| `eq-diff1` | `?x owl:sameAs ?y`, `?x owl:differentFrom ?y` |
| `prp-irp` | `?p a owl:IrreflexiveProperty`, `?x ?p ?x` |
| `prp-asyp` | `?p a owl:AsymmetricProperty`, `?x ?p ?y`, `?y ?p ?x` |
| `prp-pdw` | `?p1 owl:propertyDisjointWith ?p2`, `?x ?p1 ?y`, `?x ?p2 ?y` |
| `prp-npa1`, `prp-npa2` | a negative property assertion and the asserted pair |
| `cls-nothing2` | `?x a owl:Nothing` |
| `cls-com` | `?c1 owl:complementOf ?c2`, `?x a ?c1`, `?x a ?c2` |
| `cls-maxc1`, `cls-maxqc1`, `cls-maxqc2` | a cardinality-zero restriction and a member with a value |
| `cax-dw` | `?c1 owl:disjointWith ?c2`, `?x a ?c1`, `?x a ?c2` |

Each is proven sound against `OWLCore`, which gained the conditions they need: disjoint classes and properties, complements, `owl:differentFrom`, irreflexive and asymmetric properties, negative property assertions, and cardinality zero. The test model still satisfies every condition.

```lean
theorem owlClashRules_sound : ∀ r ∈ owlClashRules, r.SoundIn OWLCore
theorem checkClash_sound_owl (h : checkClash owlRules owlClashRules g c = .ok ()) :
    ¬ ∃ I : DInterp, I.IsOWL ∧ I.Satisfies g
theorem checkClash_explodes_owl (h : checkClash owlRules owlClashRules g c = .ok ()) (q : Graph) :
    g.OWLEntails q
```

A clash certificate is an ordinary proof DAG plus `"clash": {"rule": "cax-dw", "premises": [0, 4, 2]}` ([format](/docs/certificates/#clash-certificates)). The tools look for a clash before anything else and report INCONSISTENT with exit 4. 27 of the W3C OWL 2 inconsistency tests are decided this way; the others need datatypes or reasoning outside OWL 2 RL, and are listed as not decided. The clash rules over lists (`eq-diff2`, `eq-diff3`, `prp-adp`, `cax-adc`) come from `owlClashRulesFor g`, with `checkClash_sound_owlFor`; `dt-not-type` is not implemented.

## Classification

`leanrdf-classify ONTOLOGY` saturates under `owlELRulesFor g` and certifies every derived subsumption between named classes. In Lean, `LeanRDF.Classify.classify g` returns the list of `Edge`s (`sub`, `sup`, `status`), and `render` prints them. The EL patterns it understands:

- `A rdfs:subClassOf B` and `owl:equivalentClass` between named classes;
- existential restrictions: `[ owl:onProperty p ; owl:someValuesFrom C ]` on either side, with `rdfs:subPropertyOf` between properties;
- intersections of two or three classes or restrictions, through `owl:intersectionOf`;
- `owl:Nothing`, for unsatisfiable classes.

Each printed subsumption is backed by a certificate the checker accepted, so `Derives.el_sound` makes it an OWL entailment. A subsumption that is entailed but not derived by these rules is not printed.
