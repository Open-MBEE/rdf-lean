---
title: Domain rules
order: 12
summary: Domain rules as declared axioms: Horn rules in an N3 subset, entailment under them (g ∪ R ⊨ q), the checkers and their theorems, the axioms of an envelope, the --axioms option of every tool, and where the trust moves.
---
# Domain rules

A domain rule is a business rule no W3C semantics covers: "a contractor who signed an active NDA may read design documents". LeanRDF takes such rules as **declared axioms**. Every tool that checks or decides takes `--axioms RULES.n3`, and its verdict is then a theorem about `g ∪ R`, the data and the rules: `g ∪ R ⊨ q`. The rules themselves are not proven. They are trusted input, and every verdict that rests on them says so.

## The rule syntax

A rules file is a subset of N3:

```n3
@prefix ex:   <http://example.org/> .
@prefix math: <http://www.w3.org/2000/10/swap/math#> .

# name: nda-holder
{ ?x a ex:Contractor . ?x ex:signed ?n . ?n ex:status ex:Active . } => { ?x a ex:NDAHolder . } .

# name: senior
{ ?x ex:age ?a . ?a math:notLessThan 60 . } => { ?x a ex:Senior . } .
```

- `@prefix` and `@base` directives, and the terms of Turtle (IRIs, prefixed names, `a`, literals with datatypes and language tags), read by the Turtle parser.
- Each rule is `{ body } => { head } .`, preceded by a `# name: NAME` comment. Names are unique, and none may be `fact` or the name of a rule of the regime in use.
- `?v` is a variable. The body is a list of triple patterns (at most 64). The head is exactly one triple pattern.
- A body triple whose predicate is `math:lessThan`, `math:notGreaterThan`, `math:equalTo`, `math:notEqualTo`, `math:notLessThan` or `math:greaterThan` is a value comparison (the guard `Guard.valueCompare`), which compares values, not lexical forms.
- A rule is **safe**: every variable of the head and of a comparison occurs in a body pattern. An unsafe rule is an input error: `unsafe rule NAME: the head variable ?d does not occur in a body pattern`.
- Blank nodes are not allowed in rules (in the head they would invent individuals).
- Errors give the line and column in the file. A file has at most 10,000 rules, and terms are nested no deeper than in N-Triples.

N3 was chosen over a Datalog syntax because the rules are about RDF terms: an N3 rule reuses the prefixes, IRIs and literals of the data, the Turtle parser reads it, and N3 reasoners (EYE, cwm) read the same file.

## The semantics

A rule `r` holds in an interpretation `I` (`SatisfiesRule I r`) when, for every assignment of its variables, if its guards hold and its body holds in `I`, its head holds too. A rule set `R` holds when each of its rules does. Entailment under `R` keeps the regime's interpretations and adds `R`:

```
g.RDFSEntailsUnder R q  :=  ∀ I, I.IsRDFS → I.SatisfiesRules R → I ⊨ g → I ⊨ q
```

with `SimpleEntailsUnder`, `RDFEntailsUnder` and `OWLEntailsUnder` alike. With no rules it is the regime's entailment (`rdfsEntailsUnder_nil` and the others).

## The theorems

The checker is the same: the regime's rules followed by `R` are one rule list, so a certificate node may name a domain rule, and `checkQuery` checks it like any other.

| What | Theorem | Statement |
|---|---|---|
| query certificate | `checkQuery_sound_under` | accepted under `rdfsRules ++ R` → `g.RDFSEntailsUnder R q` |
| | `checkQuery_sound_simple_under`, `checkQuery_sound_rdf_under` | the same for simple (a well-formed query) and RDF |
| | `Derives.owlFor_sound_graph_under`, `Derives.elFor_sound_graph_under` | the same for `owl` and `el` |
| clash certificate | `checkClash_sound_rdfs_under` | no RDFS interpretation that satisfies `R` satisfies `g` |
| countermodel | `checkCountermodelUnder_sound_rdfs` (`_simple`, `_rdf`) | the model is accepted by `checkCountermodel`, and every rule of `R` holds in it → `¬ g.RDFSEntailsUnder R q` |
| | `checkCountermodelUnder_consistent` | an accepted countermodel is an RDFS model of `g` that satisfies `R` |
| no rules | `checkQuery_under_nil`, `checkRegimeUnder_nil` | with `R = []`, the checks are the regime's |
| decision | `decideUnderWithin_proven`, `_refuted`, `_inconsistent` | `leanrdf-decide --axioms` |
| policy | `decide_permit_sound_under`, `decide_deny_sound_under`, `permit_consistent_under`, `decide_inconsistent_sound_under` | `leanrdf-policy decide --axioms` |

All of them use only `propext`, `Classical.choice` and `Quot.sound`, pinned with `#print axioms`.

The countermodel check (`checkRulesModel`) evaluates each rule over the sorts of the model and ignores its comparisons. Ignoring a comparison only makes the body easier to satisfy, so an accepted model satisfies the rule; but a model that satisfies the rule only because a comparison fails is rejected. `leanrdf-decide` then answers UNKNOWN, never a wrong REFUTED.

## The envelope

A certificate found under domain rules carries them in its envelope:

```json
"envelope": { "rules": {"id": "rdfs", "digest": "sha256:…"}, …,
              "axioms": {"rules": ["nda-holder", "nda-holder-reads-design-docs"], "digest": "sha256:932f…"} }
```

`axioms.digest` is the digest of the canonical rule text (each rule rendered on a line, as the regime's rules are), and `rules.digest` is that of the regime extended by `R` (`rulesDigestUnder`). The checker recomputes both from the rules it was given: a certificate with axioms checked without `--axioms`, or under other rules, is rejected (`envelope: the certificate rests on domain rules; supply them with --axioms`, `envelope: axioms digest mismatch`). A certificate with no axioms, version 1 or 2, is checked as before, and its digests do not change.

## The tools

| Tool | Option | Theorem named |
|---|---|---|
| `leanrdf-check` | `--axioms RULES.n3` | `checkQuery_sound_under` and the others above |
| `leanrdf-decide` | `--axioms RULES.n3` | the `_under` theorems; the evidence it writes binds the rules |
| `leanrdf-policy decide` | `--axioms RULES.n3` | `decide_permit_sound_under`, … |
| `leanrdf-datalog` | `--axioms RULES.n3` | the export includes the domain rules, for CertifyingDatalog |
| MCP `check`, `check_countermodel`, `entail`, `policy_decide` | `axioms` | as the command line |
| Python and TypeScript clients | `axioms` | as the command line |

The verdict lists the rules: the text verdict on an `Axioms:` line, the JSON in `axioms` (`rules`, `count`, `digest` and `trust`, which reads "trusted input: the verdict rests on these domain rules, which are assumed, not proven").

```json
{"verdict":"proven","exit":0,"regime":"rdfs","theorem":"checkQuery_sound_under","axioms":{"rules":["nda-holder","nda-holder-reads-design-docs"],"count":2,"digest":"sha256:932f…","trust":"trusted input: …"},…}
```

`--axioms` is not available with `--datatypes`, with `--statements` (memory certificates) or with `--emit-lean`; each is an input error.

## Where the trust moves

Without domain rules, a PROVEN verdict depends on the checker, which is proven, and on the W3C semantics, which is the specification. With domain rules it also depends on the rules: if a rule is wrong ("every contractor may read everything"), the verdict is a correct theorem about a wrong premise. LeanRDF does not judge the rules; it makes them visible. They are named in the verdict, bound to the certificate by their digest, and cannot be swapped without the certificate being rejected.

## Example

[`examples/domain-rules/`](https://github.com/Volland/rdf-lean/tree/main/examples/domain-rules) has the NDA rules, data where Alice holds an active NDA and Dave's has expired, and a policy that lets NDA holders read design documents:

```sh
leanrdf-decide --data data.nt --query alice-reads.nt --axioms rules.n3 --evidence alice-reads.json   # PROVEN
leanrdf-check  --data data.nt --query alice-reads.nt --cert alice-reads.json --axioms rules.n3       # PROVEN
leanrdf-check  --data data.nt --query alice-reads.nt --cert alice-reads.json                        # REJECTED
examples/domain-rules/guard.sh ex:alice ex:read ex:spec42 ex:review -- cat spec42.pdf              # PERMIT
```

Run them with `scripts/examples.sh domain-rules`.
