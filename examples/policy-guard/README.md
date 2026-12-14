# Policy guard

A tool-call guard: an agent's call runs only when `leanrdf-policy` proves that it is permitted.

- `vocab.ttl`: the policy vocabulary (a copy of `policy/vocab.ttl`).
- `policies.ttl`: staff may read design documents; staff may never read the payroll; cleared agents may read audit reports for an audit; `ex:Cleared` is the value class of agents with `ex:clearance` at least 3.
- `data.nt`: Ada is a lecturer (lecturers are staff) with clearance 2; Bob is staff with clearance 4; the actions, documents and purposes.
- `guard.sh AGENT ACTION TARGET PURPOSE -- TOOL ARGS...`: writes the request's patterns and decision graph (`leanrdf-policy patterns` and `graph`), runs the untrusted finder `leanrdf-decide --evidence` on them, calls `leanrdf-policy decide` with what it found, and runs the tool only on exit 0. Set `LEANRDF_POLICY` and `LEANRDF_DECIDE` to the executables.
- `payroll-deny.json`, `spec42-permit.json`, `spec42-absence.json`: evidence written by `leanrdf-decide`, used by the JSON run and the tests.

| Run | Request | Decision |
|---|---|---|
| `permit` | Ada reads `ex:spec42` for a review | PERMIT (exit 0): she is staff through `ex:Lecturer`, and no prohibition applies |
| `deny` | Ada reads `ex:payroll` | DENY (exit 5): the payroll prohibition applies |
| `not-decided` | Ada writes `ex:spec42` | NOT DECIDED (exit 1): no rule applies, so the guard refuses |
| `value-class` | Bob reads `ex:q3` for an audit | PERMIT (exit 0): his clearance 4 makes him `ex:Cleared` |
| `value-class-refused` | Ada reads `ex:q3` for an audit | NOT DECIDED (exit 1): her clearance 2 does not |
| `deny-json` | Ada reads `ex:payroll`, with recorded evidence | `{"decision":"deny", …, "theorem":"decide_deny_sound"}` |

Run them with `scripts/examples.sh policy`.
