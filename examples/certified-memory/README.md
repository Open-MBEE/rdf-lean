# Certified memory

An agent's memory is a set of tiramemsu statement records (`store.jsonl`), never deleted, only retracted or corrected. A memory certificate cites the records its facts come from, and `leanrdf-check` checks it in a view of the store: the citations against the records, the proof against the view's RDF 1.2 export. When the view moves, `leanrdf-check impact` says which certificates lost their support.

The store, by transaction:

| eid | record | tx |
|---|---|---|
| 1 | `ex:memberOf rdfs:domain ex:Person` | 1 |
| 2 | `ex:FRA ex:route ex:LHR` | 2 |
| 3 | `ex:ada ex:memberOf ex:staff` | 3 |
| 4 | `ex:dist ex:km 665` | 4, retracted in 6 |
| 5 | `ex:bob ex:memberOf ex:staff` | 5 |
| 6 | `stmt:7 ex:source ex:airlineDB` | 6 |
| 7 | `ex:dist ex:km 655`, the correction | 6 |

The three certificates were issued as of transaction 5; each envelope records the view (`asOf 5`), the export digest and the citations:

- `ada-person.json`: `ex:ada rdf:type ex:Person` by rdfs2, citing record 3 (node 0) and record 1 (node 1);
- `dist-665.json`: the distance was 665 km, citing record 4;
- `claim-665.json`: that 665 km was *claimed*, record 4's reifying and `tm:txAdded` triples, which every view exports; it cites nothing and is still strict.

```bash
leanrdf-check --statements store.jsonl --view asof:5 --query query-ada-person.nt --cert ada-person.json
leanrdf-check impact --statements store.jsonl --from asof:5 --to now ada-person.json dist-665.json claim-665.json
```

- `check-asof-5`: proven. By `checkMem_sound`, the export of the view `asof:5` RDFS-entails the query, and by `checkMem_cites` both cited records are live in it. Exit 0.
- `check-now`: the same certificate in the view `now` is rejected: its envelope binds it to the export of `asof:5`, and the correction changed the export. Exit 2.
- `impact`, `impact-json`: the correction of transaction 6 impacts `dist-665.json` only. The other two hold in `now`, by `unimpacted_checks`: they are strict, and no record they cite was retracted. Exit 0.

A view is `now`, `asof:T` or `history`, then `@MS` for a valid-time point (or `--valid-at MS`). In `history` every record is live, retracted ones included, and the tool warns.
