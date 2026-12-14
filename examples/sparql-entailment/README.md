# SPARQL under entailment regimes

The proven SPARQL evaluator run plain and over the certified RDFS closure of the data
(`leanrdf-sparql query --regime rdfs`). Every row under a regime is entailed (`regimeRows_answer`,
`bgp_entailed`); `complete: true` means a missing row is a real absence under the regime
(`bgp_complete`), so `MINUS`, `NOT EXISTS` and aggregates are correct for it.

- `campus.ttl`: professors are staff, staff and students are people; `ex:leads` is a
  subproperty of `ex:teaches`, whose domain is `ex:Staff` and range `ex:Course`. Kurt is a
  professor, Marie leads `ex:logic101`, Emmy is a student. No one is asserted to be a person.
- `1-people.rq`: every person. Plain: none. RDFS: Emmy, Kurt and Marie, complete. Under
  `--regime rdf` (`1-people-rdf`): none, complete, as RDF entailment has no subclass rule.
- `2-teaches.rq`: who teaches what; Marie, through `ex:leads`.
- `3-not-staff.rq`: people `MINUS` staff. RDFS: Emmy alone, complete.
- `4-teaches-nothing.rq`: people with `FILTER NOT EXISTS` a course they teach. RDFS: Emmy and
  Kurt, complete.
- `5-count-people.rq`: `COUNT` of the people. Plain 0, RDFS 3.
- `6-unknown-iri.rq`: `ASK { ex:nobody a rdfs:Resource }`. False, and not complete: `ex:nobody`
  is not in the vocabulary of the closure, so the answer claims no absence.
- `may-read.rq`, `not-cleared.rq`: over `../domain-rules/data.nt`, plain and with
  `--axioms ../domain-rules/rules.n3`. With the rules Alice may read `ex:spec42`, and Dave is
  the contractor without an NDA-holder type; both answers are marked not complete, since there is no
  completeness theorem under domain rules. `unsafe-rules` and `bad-regime` are input errors.

`expected/` holds each run's output (`N-plain` as TSV, `N-rdfs` as the JSON verdict). Run them
with `scripts/examples.sh sparql-entailment`.
