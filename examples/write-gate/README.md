# Gating an agent's write

`leanrdf-gate` decides whether a write may enter an agent's memory. The memory is a set of tiramemsu statement records (`memory.jsonl`), and its shapes (`shapes.ttl`) say that every age is an integer of at least 16 and that every member of staff has a name. A write is admitted only when the post-state conforms to the shapes, every triple the agent marks as derived comes with a certificate the verified checker accepts against the post-state, and no supplied clash certificate is accepted. The gate never searches: `leanrdf-demo` found the certificates, from the files in `finder/`.

```bash
leanrdf-demo finder/post-ada.nt finder/query-ada-staff.nt --cert ada-staff.json        # untrusted: finds
leanrdf-gate admit --store memory.jsonl --shapes shapes.ttl --tx 9 --first-eid 40 \
  --add ada-add.nt --manifest ada-manifest.json                                         # trusted: decides
```

- `admitted`: Ada joins as a lecturer. That she is staff is derived (a role is a type, and lecturers are staff), and `ada-manifest.json` points at the certificate. The gate prints four records in transaction 9: the three added triples (eids 40 to 42) and a provenance record 43, `({"eid": 42}, urn:leanrdf:certifiedBy, "sha256:…")`. Exit 0, by `admit_conforms` and `admit_derived`.
- `shape-violation`: a twelve-year-old is rejected with the SHACL result as the repair target: focus `ex:kid`, path `ex:age`, value `12`, component `sh:MinInclusiveConstraintComponent`. Exit 1.
- `forged-derivation`: the same write, but it also removes `ex:Lecturer rdfs:subClassOf ex:Staff`. The certificate now cites a fact that is not in the post-state, and is rejected. Exit 2.
- `inconsistent`: Tom, a dog, is said to be a cat, although cats and dogs are disjoint. The clash certificate Elpi found (`tom-clash.json`) is accepted on the post-state, so the write is rejected. Exit 4.

`ada-model.json` is a model of Ada's post-state, found by `leanrdf-demo --countermodel` on `finder/full-ada.nt`; with `--policy require-model --model ada-model.json` the gate also proves the post-state consistent (`admit_consistent`). Add `--json` for an agent-readable verdict, and `--out FILE` to write the records to a file.
