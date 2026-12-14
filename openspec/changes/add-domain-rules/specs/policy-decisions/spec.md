## MODIFIED Requirements

### Requirement: Policy command line
`leanrdf-policy decide` (`--policies`, `--data`, the request, and the evidence `--permit`, `--absence`, `--deny`, `--clash`; `--axioms`) SHALL validate the policy base, check the data, run `decide`, print the decision with its theorem, and exit 0 permit, 1 not decided, 2 evidence rejected, 3 input error, 4 inconsistent or 5 deny. `--json` SHALL write `{decision, verdict, exit, theorem, reasons}`; `verdict` is `proven`, `refuted`, `unknown`, `inconsistent`, `rejected` or `input-error`.

#### Scenario: JSON decision for a deny
- **WHEN** the prohibition example is decided with `--json`
- **THEN** the output has `"decision": "deny"`, `"verdict": "refuted"`, `"exit": 5` and `"theorem": "decide_deny_sound"`

#### Scenario: A decision under domain rules
- **WHEN** a request is decided with `--axioms rules.n3` and evidence found under them
- **THEN** the decision names `decide_permit_sound_under`, `decide_deny_sound_under` or `decide_inconsistent_sound_under`, and the JSON lists the axioms
