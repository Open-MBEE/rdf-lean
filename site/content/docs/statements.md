---
title: Statement graphs
order: 12
summary: The leanrdf-statements package: records, views, the RDF 1.2 export and its decoder, the kernel, quoting, and the leanrdf-sg command.
---
# Statement graphs

`leanrdf-statements` (directory `statements/`, `import LeanRDFStatements`, namespace `LeanRDF.Statements`) models tiramemsu's bitemporal statement records. The [book chapter](/book/statements/) explains the ideas. The example below is compiled with the tests, as `statements/StatementsTests/Guide.lean`.

## From Lean

```lean
import LeanRDFStatements

open LeanRDF LeanRDF.Statements

def ex (n : String) : IRI := ⟨"http://example.org/" ++ n⟩
def e1 : Record := { eid := 1, s := .term (.iri (ex "FRA")), p := ex "route",
                     o := .term (.iri (ex "LHR")), txAdded := 1 }
def e2 : Record := { eid := 2, s := .eid 1, p := ex "distance",
                     o := .term (.lit (.typed "655" xsdInteger)), txAdded := 2 }

def sg : StatementGraph := (StatementGraph.ofList? [e1, e2]).toOption.getD .empty

#guard sg.check == []                               -- well formed
#guard (sg.toRDF {}).size == 6                      -- the view `now`: 2 reifiers, 2 clocks, 2 base triples
#guard sg.kernel == [1, 2]
#guard (sg.quote 2).toOption.map (·.toNTriples) == some
  "<<( <<( <http://example.org/FRA> <http://example.org/route> <http://example.org/LHR> )>> <http://example.org/distance> \"655\"^^<http://www.w3.org/2001/XMLSchema#integer> )>>"
#guard decode {} (sg.toRDF {}) matches .ok _
```

## The API

| Name | What it is |
|---|---|
| `Record`, `Node`, `StatementGraph` | records, a term or an eid, a sorted list of records with distinct eids (`ofList?`) |
| `WellFormed`, `check`, `violations` | decidable well-formedness; `check` lists `(eid, violation)` pairs |
| `View`, `TxSel`, `ValidSel`, `Record.live` | `now`, `asOf t`, `history`, plus `unfiltered` or `at ms` |
| `StatementGraph.toRDF v` | the reifier export; `mem_toRDF`, `toRDF_wellFormed` |
| `decode v g` | `Except String StatementGraph`; `decode_toRDF`, `toRDF_decode` |
| `kernel`, `isClosed`, `isAcyclic` | the export kernel and its deciders; `mem_kernel_iff`, `kernel_greatest`, `isClosed_iff`, `isAcyclic_iff` |
| `criterion`, `criterion_unique` | the paper's `direct_export_iff` on LeanRDF types |
| `history_closed`, `history_cycle`, `history_kernel` | history closure under tiramemsu's write rules |
| `quote` | the quoting view on the kernel; `quote_sound`, `quotes_injective'`, `bgp_view'` |
| `readRecords`, `Record.toJsonLine` | JSON lines in and out |
| `Citation`, `MemCert`, `checkMem rules sg v q mc` | memory certificates: citations checked against the records, the certificate against `sg.toRDF v`; `checkMem_ok`, `checkMem_sound` (`_rdf`, `_simple`), `checkMem_cites`, `checkMemRDF_sound` |
| `isStrict`, `impact`, `unimpacted_checks`, `impacted_rejected` | strict citations and exact retraction impact |
| `MemCert.parse`, `MemCert.render`, `exportDigest` | the memory fields of the envelope: `view`, `export`, `citations` |

The vendored abstract development is in `LeanRDFStatements.Abstract` (namespace `StatementExport`).

## Records as JSON lines

One record per line. Terms use N-Triples 1.2 syntax, and a reference is `{"eid": n}`. Times are integers: transaction numbers, and valid time in epoch milliseconds.

```json
{"eid": 1, "s": "<http://example.org/FRA>", "p": "<http://example.org/route>", "o": "<http://example.org/LHR>", "txAdded": 1}
{"eid": 2, "s": {"eid": 1}, "p": "<http://example.org/distance>", "o": "\"655\"^^<http://www.w3.org/2001/XMLSchema#integer>", "txAdded": 2, "txRetracted": 4}
```

## The export format

For each record `e`, with every reference to eid `n` written as `<urn:tiramemsu:stmt:n>`:

| Triple | When |
|---|---|
| `stmt:e rdf:reifies <<( s p o )>>` | always |
| `stmt:e tm:txAdded N` | always |
| `stmt:e tm:txRetracted N`, `tm:validFromMs N`, `tm:validToMs N` | when the record has them |
| `s p o` | when the record is live in the view |

`tm:` is `urn:tiramemsu:tm:`, and every clock is an `xsd:integer`. The output is canonical RDF 1.2 N-Triples. Valid time uses `tm:validFromMs` and `tm:validToMs` because tiramemsu's own `tm:validFrom` and `tm:validTo` are `xsd:dateTime` virtual predicates; v0.3.0 used those names, and v0.3.1 renamed them.

## Checking tiramemsu's export

tiramemsu writes this format itself:

```bash
tm export memory.db --format sg-nt12 --history > memory.nt
cd statements && lake exe leanrdf-sg decode ../memory.nt --history
```

`decode` accepts a file only if it is exactly the export of a well-formed statement graph (`toRDF_decode`). `statements/StatementsTests/data/tm/` holds exports recorded from tiramemsu's tests. `lake test` checks that each one decodes in its view and exports back byte for byte, and `scripts/statements-tm-record.sh TIRAMEMSU` records them again.

## Certified memory

A certificate can *cite* the records its facts come from: a citation is a pair `(node id, eid)`, kept in the version-2 envelope beside the certificate. `checkMem rules sg v q mc` accepts when every citation names a record of `sg` that is live in the view `v` and whose base triple is the cited `fact` node, and when the core checker accepts the certificate over the export `sg.toRDF v`. So an accepted check is a theorem about that view:

```lean
checkMem_sound : checkMem rdfsRules sg v q mc = .ok () → (sg.toRDF v).RDFSEntails q
checkMemRDF_sound : decode v g = .ok sg → checkMem rdfsRules sg v q mc = .ok () → g.RDFSEntails q
```

The second one is about an exported file itself, such as `tm export --format sg-nt12` output: the decoder makes the file and the export have the same members, and entailment depends only on members.

A certificate is *strict* in `v` when each `fact` node is cited by a record live in `v`, or is the reifying or a clock triple of a record, which every view exports. When the view moves (a new transaction, a correction, another valid time), `impact sg v₁ v₂ cs` returns the certificates with a citation whose record is live in `v₁` and not in `v₂`. For a strict certificate accepted in `v₁` this is exact: if it is not impacted it is accepted in `v₂` (`unimpacted_checks`), and if it is impacted it is rejected there (`impacted_rejected`). `lake test` checks this on every store of at most three records, every pair of six views and every strict certificate of at most four nodes.

On the command line the check is `leanrdf-check --statements memory.jsonl --view asof:5 --query Q --cert C`, and the impact `leanrdf-check impact --statements memory.jsonl --from asof:5 --to now C…`, which prints `impacted`, `holds`, `unknown` (not strict) or `rejected` per certificate. A view is `now`, `asof:T` or `history`, then `@MS` for a valid-time point. The envelope's `export` digest binds a certificate to the export of its view, so a certificate issued in one view is rejected in another whose export differs. In `history` every record is live, retracted ones included, and the tool warns. [`examples/certified-memory/`](https://github.com/Volland/rdf-lean/tree/main/examples/certified-memory) corrects a distance from 665 to 655 km and shows the impact.

## Limits

- The linear-time bound of the paper's kernel algorithm is not mechanized; `kernel` is proven correct, not fast.
- Arbitrary RDF 1.2 is not imported as records: `decode` accepts exactly the exports.
- Memory checks cover query certificates; clash certificates do not cite records yet. Valid time selects records, it is not reasoned about.
