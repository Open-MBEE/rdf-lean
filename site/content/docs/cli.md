---
title: Command-line tools
order: 3
summary: Every executable, its arguments, input formats, output and exit codes.
---
# Command-line tools

Seven executables ship with LeanRDF. Run them with `lake exe NAME` in their package directory, or call the binary in `.lake/build/bin/` after `lake build`. Prebuilt executables of the checkers and `leanrdf-mcp`, which need no Lean toolchain, are in each release ([Install without Lean](/docs/install/)). They share one convention for exit codes:

| Code | Meaning |
|---|---|
| `0` | everything the tool reports was proven, or the query ran |
| `1` | something was not derived, or the data does not conform |
| `2` | a certificate was rejected by the verified checker: a bug on the untrusted side |
| `3` | a usage, input, parse or process error: no verdict |

A `1` is never a claim that something is false. LeanRDF proves that certified things hold, but its rules are not proven complete, so "not derived" only reports that the search found nothing.

Input formats are chosen by file extension: `.nt` is N-Triples, `.nq` N-Quads, `.trig` TriG, `.rdf` RDF/XML (in `leanrdf-sparql`), and anything else is read as Turtle with the file's `file://` path as base IRI. The demo reads N-Triples only; `leanrdf-check` reads Turtle for `.ttl` and N-Triples otherwise.

## leanrdf-demo

```
leanrdf-demo DATA.nt QUERY.nt [--profile rdfs|owl] [--cert OUT.json] [--datalog OUT.json] [--countermodel OUT.json]
```

Is the query graph RDFS-entailed by the data? Blank nodes in the query are existential, so `_:x rdf:type ex:Animal` asks whether something is an animal. The demo saturates the data in Elpi under the 80 RDFS rules, finds an instance of the query in the closure, cuts out a certificate, checks it with the compiled verified checker and prints:

- the number of data and query triples, and the size of the closure;
- the instance found, one `Query instance: _:b ↦ term` line per blank node;
- the certificate, one node per line, with its rule and premises;
- the verdict: `ENTAILED`, `REFUTED`, `NOT DERIVED`, `REJECTED` or `INCONSISTENT`.

When no instance is derived under the RDFS profile, the demo builds a candidate [countermodel](/docs/countermodels/) from the closure. `REFUTED` (exit 5) is printed only when the verified model checker accepts it, with the regime and D = {xsd:string, rdf:langString, rdf:dirLangString}. Otherwise the verdict stays `NOT DERIVED`, with the condition the candidate failed.

Before any entailment, the demo looks for a clash in the closure. When the verified checker accepts a clash certificate, the data has no model and every query follows from it. The demo then prints the clash and its certificate, says `INCONSISTENT`, reports no entailment and exits 4. No clash found is not a claim of consistency.

| Option | Effect |
|---|---|
| `--profile owl` | reason with the 142 RDFS and OWL 2 RL rules and the OWL clash rules instead of the 80 RDFS rules |
| `--cert OUT.json` | write the certificate as JSON ([format](/docs/certificates/)), or the clash certificate when the data is inconsistent |
| `--countermodel OUT.json` | write the accepted countermodel with its envelope ([format](/docs/countermodels/#json)) |
| `--datalog OUT.json` | write it as a CertifyingDatalog `GraphProblemInput`, for an independent check |

Exit codes: `0` entailed and checked, `1` not derived, `2` certificate rejected or search failed, `3` input error, `4` inconsistent, `5` refuted.

```bash
cd elpi
lake exe leanrdf-demo examples/pets.nt examples/query-mammal-owner.nt --cert cert.json
lake exe leanrdf-demo ../examples/rdfs-university/university.nt \
  ../examples/rdfs-university/query-staff-teaches.nt
```

## leanrdf-oxilite

```
leanrdf-oxilite DATA PATTERN [--oxilite PATH] [--profile rdfs|owl] [--mode elpi|why|both]
                [--results FILE] [--why-dir DIR] [--record DIR]
leanrdf-oxilite DATA --materialized [--oxilite PATH] [--inferred FILE] [--record DIR]
```

**Answers.** The first form loads `DATA` into a fresh oxilite store in a temporary directory, asks oxilite for the solutions of `PATTERN` (a graph whose blank nodes are the variables), and certifies each answer. For every solution it prints the bindings, the result of each route and a verdict:

```
[1] ?unit = <http://example.org/org#compilers>
    elpi: certified
    why:  untranslated (oxilite gave no rule: explained above)
    verdict: CERTIFIED
```

| Option | Default | Effect |
|---|---|---|
| `--oxilite PATH` | `oxilite` | the oxilite binary |
| `--profile rdfs` | yes | oxilite reasons with RDFS at query time; certificates are checked against the 80 RDFS rules |
| `--profile owl` | | oxilite materializes its OWL 2 RL closure; certificates are checked against `owlRules` (142 rules) |
| `--mode elpi` | | certify by Elpi search only |
| `--mode why` | | certify from oxilite's `why` trees only |
| `--mode both` | yes | both routes; an answer is certified when either certificate is accepted |
| `--record DIR` | | save oxilite's `results.json` and `why-N.json` in `DIR` |
| `--results FILE` | | replay recorded results instead of running oxilite |
| `--why-dir DIR` | | replay recorded `why-N.json` trees |

A route reports `certified`, `not derived`, `untranslated` (the tree could not be turned into a certificate, with the reason) or `REJECTED`. Exit codes: `0` every answer certified, `1` some answer not certified and none rejected, `2` a certificate rejected, `3` an input or process error, `4` the data is inconsistent (a checked clash, found before any answer is certified; no answer is certified then).

**Materialized closure.** The second form runs oxilite's OWL 2 RL materialization and certifies every inferred triple it stored, each as its own query. It prints the totals (`oxilite inferences: 31, certified: 16`) and, per triple, the rule oxilite names and the result. `--inferred FILE` replays a recorded closure: one line per inference, the rule, a tab, and the triple in N-Triples.

See [oxilite](/docs/oxilite/) for the whole workflow.

## leanrdf-classify

```
leanrdf-classify ONTOLOGY
```

The certified class hierarchy of an OWL 2 EL ontology (Turtle or N-Triples). It saturates the ontology in Elpi under `owlELRules` (RDFS, OWL 2 RL and the EL rules), then certifies every derived `A rdfs:subClassOf B` between named classes as its own query. It prints only certified subsumptions, with names shortened to the part after `#` or the last `/`:

```
certified subsumptions: 36, unsatisfiable classes: 2
:Endocarditis ⊑ :Carditis
...
:PhantomPain ⊑ owl:Nothing (unsatisfiable)
```

A named class is an IRI outside the RDF, RDFS, OWL and XSD namespaces. Subsumption by `owl:Nothing` is printed as unsatisfiability. Exit codes: `0` every derived subsumption certified, `1` some not, `2` a certificate rejected, `3` an input or search error, `4` the ontology is inconsistent (a clash certificate accepted under `checkClash_sound_elFor`; no hierarchy is printed then).

## leanrdf-sparql

```
leanrdf-sparql query --location FILE --query QUERY [--results-format FORMAT] [--regime simple|rdf|rdfs] [--axioms RULES.n3] [--json]
```

Runs a SPARQL 1.1 query with the evaluator that is proven to compute the SPARQL semantics. `FORMAT` is `json` (the default), `xml`, `csv` or `tsv`. The flags follow oxilite's and Oxigraph's. `FILE` may be N-Triples, N-Quads, Turtle, TriG or RDF/XML (`.rdf`). `QUERY` is the query text, not a file name, so use `--query "$(cat q.rq)"`.

| Query form | Output |
|---|---|
| `SELECT` | solutions in the chosen format, JSON by default |
| `ASK` | `true` or `false` in the chosen format |
| `CONSTRUCT`, `DESCRIBE` | N-Triples, whatever the format option |

A query with `FROM` or `FROM NAMED` is an error: the command line loads no graphs other than `FILE`. Exit codes: `0` the query ran, `3` an input, parse or evaluation error.

`--regime rdf` or `--regime rdfs` runs the query over the certified closure of the default graph, and `--axioms RULES.n3` adds [domain rules](/docs/domain-rules/) to it: every row is entailed (`regimeRows_answer`, `bgp_entailed`). The JSON verdict adds `regime`, `closureTriples`, `complete` (with `completeness` or the `incomplete` reason) and `axioms`. `complete: true` means a missing row is a real absence under the regime, so `MINUS`, `NOT EXISTS` and aggregates are correct for it; `false` means the answer is relative to the closure. Without the two flags the output is unchanged. See [SPARQL under entailment regimes](/docs/sparql-entailment/).

`--json` prints one object in the verdict vocabulary instead: `verdict` `proven`, `exit` 0, `theorem` `executeRows_answer` (the rows are the answer of the algebra over the query dataset; the parser, the query form and the writers are untrusted), `form` (`solutions`, `boolean` or `graph`), and `results` (SPARQL Query Results JSON) or `graph` (N-Triples) with `triples`. An error is `{"verdict": "input-error", "exit": 3, "reason": …}` on standard output.

The evaluator is a reference for test-sized data. It is not meant for production.

## leanrdf-shacl

```
leanrdf-shacl validate --data DATA --shapes SHAPES [--json]
```

Validates the data graph against the SHACL Core shapes and prints a validation report in Turtle (`sh:ValidationReport` with `sh:conforms` and one `sh:result` per result). The blank nodes of the shapes graph are renamed apart from the data's. A file may serve as both, with `--data g.ttl --shapes g.ttl`. Shapes that refer to themselves, directly or through other shapes, are rejected with an error, because SHACL leaves their meaning undefined.

Exit codes: `0` the data conforms, `1` it does not, `3` an input error or ill-formed shapes.

`--json` prints one object in the verdict vocabulary instead, with the same exit codes: `verdict` `proven` (conforms, `validateSchema_conforms`) or `rejected` (with `reason` `violation` or `undetermined`), `conforms`, `results` (focus, path, value, source shape, component, severity, messages; each a violation by `validateSchema_sound`), `undetermined` (focus and shape, by `validateSchema_undetermined`) and `theorems`. An input error is `{"verdict": "input-error", "exit": 3, "reason": …}`.

## leanrdf-mcp

```
leanrdf-mcp
```

Package `mcp/`. A Model Context Protocol server on standard input and output (JSON-RPC 2.0, one message per line) whose tools are the command lines of this page: `check`, `check_countermodel`, `impact`, `entail`, `validate`, `query`, `gate`, `policy_decide` and `explain`. Each result is the command line's `--json` output, unchanged. See [MCP server](/docs/mcp/).

## leanrdf-sg

```
leanrdf-sg check FILE.jsonl
leanrdf-sg export FILE.jsonl [--now | --as-of T | --history] [--valid-at MS]
leanrdf-sg decode FILE.nt [--now | --as-of T | --history] [--valid-at MS]
leanrdf-sg kernel FILE.jsonl
leanrdf-sg quote FILE.jsonl
```

Works on statement records, one JSON object per line (see [Statement graphs](/docs/statements/)). `check` lists well-formedness violations as `eid N: NAME`, where `NAME` is `subject-position`, `object-position`, `self-reference`, `tx-interval`, `valid-interval`, `reserved-iri` or `reserved-predicate`, and adds dangling references and reference cycles as warnings. `export` writes the RDF 1.2 export in the view as canonical N-Triples; the default view is `--now` with no valid-time filter. `decode` reads such an export back and writes the records as JSON lines, or names the first triple that does not fit. `kernel` writes the export kernel and the reason each other record was removed. `quote` writes each kernel record as a nested triple term.

Exit codes: `0` success, and for `check` well formed, possibly with warnings; `1` `check` or `export` found violations; `2` `decode` rejected its input; `3` an unreadable file or a usage error.

## leanrdf-check

```
leanrdf-check --data DATA [--query QUERY] (--cert CERT.json | --countermodel MODEL.json) [--rules simple|rdf|rdfs|owl|el] [--datatypes LIST] [--axioms RULES.n3] [--json] [--emit-envelope OUT.json] [--minimize [--out FILE]] [--explain]
leanrdf-check --statements FILE.jsonl [--view now|asof:T|history] [--valid-at MS] --query QUERY --cert CERT.json [--rules R] [--json] [--emit-envelope OUT.json]
leanrdf-check impact --statements FILE.jsonl --from VIEW --to VIEW [--rules R] [--json] CERT.json…
```

Package `check/`. Checks a certificate that someone else wrote, with the verified checker and nothing else: the package does not depend on lean-elpi, and the tool never searches. `--rules` picks the regime (`rdfs` by default), and with it the rule list and the theorem an acceptance stands for:

| Regime | Rules | Theorem | Entailment |
|---|---|---|---|
| `simple` | none (facts only; the query must be well-formed) | `checkQuery_sound_simple` | `SimpleEntails` |
| `rdf` | `rdfRules` | `checkQuery_sound_rdf` | `RDFEntails` |
| `rdfs` | `rdfsRules` | `checkQuery_sound` | `RDFSEntails` |
| `owl` | `owlRulesFor g` | `Derives.owlFor_sound_graph` | `OWLEntails` |
| `el` | `owlELRulesFor g` | `Derives.elFor_sound_graph` | `OWLEntails` |

Under `owl` and `el` the rule list depends on the data `g`: the static rules and the list rules expanded for the lists of `g` (`Regime.rulesFor`). Lists over the caps (64 members, 16 for the pair rules) get no rule; the text verdict reports them on a `List rules:` line and the JSON in `"skipped"`.

All five are combined in one theorem, `LeanRDF.Check.checkRegime_sound`. Exit codes: `0` proven, `2` rejected (with the checker's reason), `3` input error, `4` inconsistent, `5` refuted. There is no `1`: a certificate or a countermodel is either accepted or not.

A **countermodel** (`--countermodel FILE`) is checked with the data and the query under `simple`, `rdf` or `rdfs`; `owl` and `el` are input errors. When `checkCountermodel` accepts it, the verdict is `refuted` with exit 5, naming `checkCountermodel_sound_simple`, `_rdf` or `_rdfs` and the datatypes. A rejected countermodel is exit 2, with the failed condition or the assignment under which the query holds. With `--datatypes LIST`, `checkCountermodelOver` checks it over the list, and the verdict names `checkCountermodelOver_sound_simple`, `_rdf` or `_rdfs` and says the refutation is relative to D₀ and the list (it then also holds for every subset of the list and for D₀). A countermodel whose JSON names its `datatypes` is checked over exactly those: without `--datatypes`, or with another list, it is an input error.

A **clash certificate** is checked without `--query`; giving one is an input error. Under `rdfs`, `owl` or `el`, `checkRegimeClash_sound` turns its acceptance into the theorem that the data has no model of the regime: `checkClash_sound_rdfs`, `checkClash_sound_owlFor` or `checkClash_sound_elFor`, with the clash rules expanded for the data under `owl` and `el`. The verdict is `inconsistent` with exit 4, and the JSON names the clash rule:

```json
{"verdict":"inconsistent","exit":4,"regime":"owl","theorem":"checkClash_sound_owlFor","clash":"cax-dw","nodes":5,"goals":[],"dataTriples":5,"graph":"sha256:c3aa3570…","bound":true}
```

**Recognized datatypes.** `--datatypes xsd:integer,xsd:decimal` checks under `simple`, `rdf` or `rdfs` over a comma-separated list of `xsd:string`, `xsd:integer`, `xsd:decimal`, `xsd:boolean` and `xsd:dateTime` (see [recognized datatypes](/docs/entailment/#recognized-datatypes)). A certificate is checked modulo values with the regime's `Over` rule list, and a clash certificate with the clash rules of ill-typed literals over the list, also under `simple` and `rdf`:

| Regime | Rules | Theorem | Clash theorem |
|---|---|---|---|
| `simple` | none | `checkQueryOver_sound_d` (`DEntailsOver`) | `checkClash_sound_over_d` |
| `rdf` | `rdfRulesOver ds` | `checkQueryOver_sound_rdf` (`RDFEntailsOver`) | `checkClash_sound_over_rdf` |
| `rdfs` | `rdfsRulesOver ds` | `checkQueryOver_sound` (`RDFSEntailsOver`) | `checkClash_sound_over_rdfs` |

The envelope binds the regime `<regime>+<ds>`, with the datatypes in a fixed order (`rdfs+xsd:integer,xsd:decimal`), and the digest of the `Over` rule list; the order of the names on the command line does not matter. A base envelope checked with `--datatypes`, or an `Over` envelope checked without it, is rejected with `envelope: regime mismatch`. The verdict names the `Over` theorem, and the JSON gives the datatypes in `datatypes`. An unknown datatype and `--datatypes` under `owl` or `el` are input errors (exit 3). A countermodel with `--datatypes` is checked with `checkCountermodelOver` (see above). Without the option nothing changes: the default regimes and their digests are those of every recorded certificate.

```json
{"verdict":"proven","exit":0,"regime":"simple","theorem":"checkQueryOver_sound_d","datatypes":"D = {xsd:string, rdf:langString, rdf:dirLangString, xsd:integer}","nodes":1,"goals":[0],"dataTriples":1,"queryTriples":1,"graph":"sha256:b4913b4c…","query":"sha256:b4c8dc34…","bound":false}
```

**Domain rules.** `--axioms RULES.n3` checks under the regime's rules followed by the user's domain rules `R` (see [Domain rules](/docs/domain-rules/)): the verdict is `g ∪ R ⊨ q`, by `checkQuery_sound_under` (`_simple_under`, `_rdf_under`, `Derives.owlFor_sound_graph_under`, `Derives.elFor_sound_graph_under`), a clash by `checkClash_sound_rdfs_under` (or the `owlFor`/`elFor` ones), and a countermodel by `checkCountermodelUnder_sound_simple`, `_rdf` or `_rdfs`, which also checks that the model satisfies every rule. The envelope must carry the same rules (`axioms`: their names and digest); a certificate with axioms checked without `--axioms`, or under other rules, is rejected (`envelope: axioms digest mismatch`). The rules are trusted input: the text and JSON verdicts list them (`axioms`: `rules`, `count`, `digest`, `trust`). `--axioms` with `--datatypes`, `--statements` or `--emit-lean` is an input error, and so is an unsafe rule or a rule named like a regime rule. Without the option nothing changes.

Before the proof is checked, the envelope of a version-2 certificate is verified. The tool recomputes the digests of the data and the query it read and of the regime's rule system (`Regime.digest`: the static rules, the list templates and the caps, not their instances, so it does not depend on the data), and requires the envelope's regime to be the one in use. A mismatch is a rejection that names the field: `envelope: graph digest mismatch`, `envelope: query digest mismatch`, `envelope: rules digest mismatch` or `envelope: regime mismatch`. A version-1 certificate is checked as before, and the verdict says it is unbound. `--emit-envelope OUT.json` writes the accepted certificate as version 2, with the envelope filled from the check.

`--json` writes one object with these fields:
- `verdict`: `proven`, `rejected` or `input-error`. The vocabulary also reserves `unknown`, `inconsistent` and `refuted` for tools that search.
- `exit`, `regime`, `theorem`, `nodes`, `goals`, `mapping` and `reason`.
- `datatypes`: the recognized datatypes, for a check with `--datatypes` and for a countermodel.
- `graph` and `query`: the digests.
- `bound`: `true` when the envelope was verified, `false` for version 1.

```json
{"verdict":"proven","exit":0,"regime":"rdfs","theorem":"checkQuery_sound","nodes":7,"goals":[6],"dataTriples":12,"queryTriples":1,"graph":"sha256:b69d5884…","query":"sha256:402b7bd8…","bound":true}
```

See [`examples/certificate-check/`](https://github.com/Volland/rdf-lean/tree/main/examples/certificate-check).

**Minimize and explain.** `--minimize` cuts an accepted certificate down to the nodes the query's instances (or the clash) reach through premises, checks it again (`minimize_accepted` proves it passes) and reports `Minimized: B → A nodes` (`minimized` in JSON); `--out FILE` writes it, and `--emit-envelope` writes it with a fresh envelope. `--explain` minimizes the same way and prints the steps of the result as a tree per goal: facts of the data, rules with their premises, and domain rules marked as assumed (`explanation` in JSON; `explain_faithful`). For an accepted countermodel it lists the ground query triples false in the model; for a rejected certificate it explains nothing. `--out` without `--minimize`, `--minimize` with a countermodel, `--explain` with a `--datatypes` countermodel and either option with `--statements` are input errors. See [Explanations](/docs/explanations/) and [`examples/explanations/`](https://github.com/Volland/rdf-lean/tree/main/examples/explanations).

**Memory certificates.** With `--statements FILE.jsonl` in place of `--data`, the data is the export of tiramemsu statement records in a view: `--view now` (the default), `asof:T` or `history`, then `@MS` or `--valid-at MS` for a valid-time point. The certificate's envelope may carry `view`, `export` (the digest of the export) and `citations` (`[nodeId, eid]` pairs). The tool recomputes the export digest and rejects a mismatch (`envelope: export digest mismatch`), checks each citation (the record exists, is live in the view, and its base triple is the cited `fact` node), then the certificate over the export. An acceptance stands for `checkMem_sound` (`rdfs`), `checkMem_sound_rdf`, `checkMem_sound_simple` or `checkMemRegime_sound` (`owl`, `el`). The verdict adds `view`, `records`, `citations` and `strict`, and a `warning` in a `history` view, where retracted records are live too.

`impact` says, for each memory certificate, what a change of view from `--from` to `--to` does to it: `impacted` (a cited record is live in the first view and not in the second; the certificate is rejected there, `impacted_rejected`), `holds` (it is strict and accepted in the second view, `unimpacted_checks`), `unknown` (it is not strict: a fact is neither cited nor a reifying or clock triple, so impact would be a guess), or `rejected` (it is not accepted in the first view; exit 2). See [`examples/certified-memory/`](https://github.com/Volland/rdf-lean/tree/main/examples/certified-memory).

## leanrdf-gate

```
leanrdf-gate admit --store S.jsonl --add A.nt [--remove R.nt] --shapes SH.ttl [--manifest M.json] --tx T --first-eid E [--policy default|require-model] [--clash C.json]... [--clash-rules rdfs|owl|el] [--model M.json] [--out FILE] [--json]
```

Package `gate/`. Admits an agent's write to a statement-graph memory only when the post-state conforms to the shapes, every derived triple listed in the manifest has a certificate the verified checker accepts against the post-state, and no supplied clash certificate is accepted; under `require-model`, a model of the post-state is also required. On admission it prints the records to write (added triples, retractions, provenance records citing the certificate digests), or writes them to `--out`. Exit codes: `0` admitted, `1` rejected, `2` a certificate or model rejected, `3` input error, `4` inconsistent. It never searches. See [Write gate](/docs/gate/) and [`examples/write-gate/`](https://github.com/Volland/rdf-lean/tree/main/examples/write-gate).

## leanrdf-policy

```
leanrdf-policy decide --policies P.ttl --data D.nt --agent A --action X --target T --purpose U [--axioms RULES.n3] [--permit C.json] [--absence M.json] [--deny C.json] [--clash C.json] [--prefix p=IRI]... [--json]
leanrdf-policy patterns --agent A --action X --target T --purpose U [--prefix p=IRI]... [--out DIR]
leanrdf-policy graph --policies P.ttl --data D.nt --agent A --action X --target T --purpose U [--prefix p=IRI]... [--out FILE]
```

Package `policy/`. `decide` validates the policy base against the policy shapes, rejects data that mentions the policy vocabulary, and decides the request on the decision graph with the evidence given: PERMIT needs a certificate for the permission pattern and a countermodel for the prohibition pattern (`decide_permit_sound`), DENY a certificate for the prohibition pattern (`decide_deny_sound`), INCONSISTENT a clash certificate (`decide_inconsistent_sound`). Exit codes: `0` permit, `1` not decided, `2` evidence rejected, `3` input error, `4` inconsistent, `5` deny. `--json` prints `decision`, `verdict`, `exit`, `theorem` and `reasons`. `patterns` and `graph` write the two patterns and the decision graph as N-Triples for a finder. With `--axioms RULES.n3` the decision is made over the decision graph and the domain rules, by `decide_permit_sound_under`, `decide_deny_sound_under` and `decide_inconsistent_sound_under`; the evidence must have been found with the same rules (`leanrdf-decide --axioms`). It never searches. See [Policy decisions](/docs/policy/) and [`examples/policy-guard/`](https://github.com/Volland/rdf-lean/tree/main/examples/policy-guard).

## Scripts

| Script | Purpose |
|---|---|
| `scripts/examples.sh [--update] [GROUP]` | run the examples and compare their outputs with `expected/`; `GROUP` is `all` (the default), `sparql`, `shacl`, `elpi`, `statements`, `check`, `gate`, `policy` or `mcp`; `--update` records them |
| `scripts/examples-record.sh OXILITE` | record oxilite's outputs for the oxilite examples |
| `scripts/statements-tm-record.sh TIRAMEMSU` | record tiramemsu's `tm export --format sg-nt12` outputs for the statement-graph tests |
| `scripts/oxilite-fixtures.sh OXILITE` | record oxilite's outputs for the bridge tests |
| `scripts/shacl-oxilite-fixtures.sh OXILITE` | record oxilite's SHACL reports for the SHACL tests |
| `scripts/sparql-diff.sh OXILITE` | run the W3C SPARQL suite on oxilite too and write `sparql/diff-report.md` |
| `scripts/check_release.py [--online]` | check the release contract: licences, metadata, CI workflow |
| `python3 site/build.py` | build this website into `_site/` |
