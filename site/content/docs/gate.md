---
title: Write gate
order: 12
summary: Admission control for agent writes with leanrdf-gate: the delta and manifest formats, the admission decision and its four theorems, the consistency policies, record emission with provenance, and the command line.
---
# Write gate

`leanrdf-gate` (package `gate/`) answers one question with one verdict: may this write enter memory? It requires `leanrdf`, `leanrdf-shacl`, `leanrdf-statements` and `leanrdf-check`, and not lean-elpi. The gate runs only verified checkers and never searches. Finders (`leanrdf-demo --cert`, oxilite through `leanrdf-oxilite`, another agent) supply the certificates.

## The delta

A write is a **delta**: triples to add (`--add A.nt`) and triples to remove (`--remove R.nt`), in RDF 1.2 N-Triples, or Turtle when a name ends in `.ttl`. A JSON manifest (`--manifest M.json`) marks the added triples that are *derived*, each with its certificate and rule set:

```json
{"derived": [{"triple": "<http://example.org/ada> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/Staff> .",
              "rules": "rdfs", "cert": "ada-staff.json"}]}
```

A derived triple must also be added; one that is not is an input error. The other added triples are *asserted*. Certificate paths are relative to the manifest.

## The decision

The memory is a file of tiramemsu statement records (`--store S.jsonl`). Its triples are those of the records live now whose subject and object are terms. `admit` computes the asserted post-state, `(memory ∪ asserted) \ removed`, and admits the delta exactly when:

1. the post-state with the derived triples conforms to the shapes (`--shapes SH.ttl`, read as a schema, recursive shapes included), by the proven schema validator `validateSchema`, with no undetermined focus node;
2. every derived triple has a certificate that `checkRegime` accepts against the asserted post-state under its rule set, and a version-2 envelope whose graph digest is the post-state's;
3. no clash certificate (`--clash C.json`, checked under `--clash-rules`, `owl` by default) is accepted on the post-state with the derived triples;
4. under `--policy require-model`, the model `--model M.json` is accepted for the post-state with the derived triples.

Validation and certificates run on the post-state, not on the delta, because a removal can break a shape or a derivation.

```lean
theorem admit_conforms   (h : admit i = .ok rs) : SchemaConforms i.full i.schema
theorem admit_conforms_shapes (h : admit i = .ok rs) (hs : i.schema = Schema.ofShapes S) :
    DataConforms i.full S
theorem admit_derived    (h : admit i = .ok rs) : ∀ d ∈ i.delta.derived, d.regime.Entails i.post d.query
theorem admit_consistent (h : admit i = .ok rs) (hp : i.policy = .requireModel) :
    ∃ m, i.model = some m ∧ Consistent m.regime i.full
theorem reject_sound     (h : admit i = .error rej) : ∀ r ∈ rej.shacl, ViolationR i.full i.schema r
```

`i.post` is the asserted post-state and `i.full` adds the derived triples. An undetermined focus node (a shape that depends negatively on itself) rejects the write with exit 1 and is listed among the reasons, in `--json` under `undetermined`. These theorems use only `propext`, `Classical.choice` and `Quot.sound`.

## Consistency is a policy

Without a finder, the gate cannot prove a post-state consistent. It can refute consistency with a supplied clash, and prove it with a supplied model:

- `default`: exit 4 when a supplied clash certificate is accepted; otherwise the verdict says `consistency: unknown`.
- `require-model`: also requires a model, in the countermodel JSON format of [Countermodels](/docs/countermodels/), under `simple`, `rdf` or `rdfs`. `checkModel` runs the model checker's conditions without the query, and `checkModel_sound` gives a model of the post-state. Without one, the write is rejected with exit 1 and the reason `no model`. With an accepted one, the verdict says `consistency: proven`.

`leanrdf-demo DATA.nt QUERY.nt --countermodel M.json` finds a model of `DATA.nt` when it refutes any query. Use `require-model` for RDFS memories.

## Records

On admission the gate emits tiramemsu JSON-lines records, all in transaction `--tx T`:
- one record per added triple, with fresh eids from `--first-eid E`, in the order of the addition;
- each record of the store live now that holds a removed triple, with `txRetracted: T`;
- for each derived triple with record eid `e`, a provenance record `({"eid": e}, urn:leanrdf:certifiedBy, "sha256:…")`, whose object is the SHA-256 of the certificate's canonical JSON.

The store updated by the records must pass the statement-graph `WellFormed` check, the one `leanrdf-sg check` runs. A removal that no live record holds, an eid already in the store, or a record that breaks well-formedness is an input error. The gate emits records and does not write to tiramemsu: the agent framework commits them.

## Command line

```
leanrdf-gate admit --store S.jsonl --add A.nt [--remove R.nt] --shapes SH.ttl [--manifest M.json]
  --tx T --first-eid E [--policy default|require-model] [--clash C.json]... [--clash-rules rdfs|owl|el]
  [--model M.json] [--out FILE] [--json]
```

Exit codes: `0` admitted, `1` rejected by the shapes or for a missing model, `2` a certificate or model rejected, `3` input error, `4` inconsistent. A rejection lists every reason found: each SHACL result, each derived triple whose certificate was not accepted with the checker's error, each accepted clash, and the model. With `--json`:

```json
{"verdict":"proven","exit":0,"consistency":"unknown","records":[…],"theorems":["admit_conforms","admit_derived"]}
```

`verdict` is `proven`, `rejected`, `inconsistent` or `input-error`; a rejection has `reasons` with `shacl`, `certificates`, `clashes`, `model` and `records`. See [`examples/write-gate/`](https://github.com/Volland/rdf-lean/tree/main/examples/write-gate).
