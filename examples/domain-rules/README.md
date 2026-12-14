# Domain rules

Business rules no W3C semantics covers, declared as named axioms (`--axioms`): a contractor with an
active NDA may read design documents. Every verdict below is a theorem about `g ∪ R`, the data and
the rules of `rules.n3`; the rules themselves are trusted input, not proven.

- `rules.n3`: `nda-holder` (a contractor who signed an NDA whose status is `ex:Active` is an
  `ex:NDAHolder`) and `nda-holder-reads-design-docs` (an NDA holder `ex:mayRead` every
  `ex:DesignDoc`).
- `data.nt`: Alice is a contractor with the active NDA `ex:nda7`; Dave signed `ex:nda9`, which
  expired; `ex:spec42` is a blueprint, and blueprints are design documents.
- `policies.ttl`: NDA holders may read design documents; contractors may never read the payroll.
- `alice-reads.json`, `dave-reads.json`: the certificate and the countermodel written by
  `leanrdf-decide --axioms rules.n3 --evidence`; their envelopes bind the rules.
- `alice-permit.json`, `alice-absence.json`: the policy evidence for Alice's read of `ex:spec42`, found with `--axioms rules.n3` on the decision graph (used by the tests of `policy/`, `mcp/` and the wrappers).
- `rules-any-nda.n3`: the same rule names with a weaker `nda-holder`; `unsafe.n3`: a rule whose
  head variable no body pattern binds.
- `guard.sh`: the guard of `examples/policy-guard/`, with `--axioms rules.n3` for the finder and
  the decision.

| Run | What | Outcome |
|---|---|---|
| `check-proven` | Alice may read `ex:spec42`, checked under the rules | PROVEN (exit 0), by `checkQuery_sound_under` |
| `check-json` | the same, as JSON | the verdict lists the axioms, their digest and that they are trusted |
| `check-no-axioms` | the same certificate without `--axioms` | REJECTED (exit 2): it rests on domain rules |
| `check-other-rules` | the same certificate under `rules-any-nda.n3` | REJECTED (exit 2): axioms digest mismatch |
| `check-refuted` | Dave may read `ex:spec42`, with the countermodel | REFUTED (exit 5): the countermodel satisfies both rules |
| `decide-proven`, `decide-refuted` | `leanrdf-decide --axioms` on both queries | PROVEN and REFUTED |
| `unsafe` | `--axioms unsafe.n3` | input error (exit 3), with the position of the rule |
| `guard-permit` | the guard: Alice reads `ex:spec42` | PERMIT (exit 0), by `decide_permit_sound_under` |
| `guard-expired` | the guard: Dave reads `ex:spec42` | NOT DECIDED (exit 1): his NDA is not active |

Run them with `scripts/examples.sh domain-rules`.
