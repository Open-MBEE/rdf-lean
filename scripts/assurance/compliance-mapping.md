# Compliance mapping of LeanRDF {{VERSION}}

**An engineering mapping, not legal advice.** This page points from obligations that are often asked about to the evidence LeanRDF produces. It does not say that LeanRDF, or a system that uses it, complies with anything. The obligations are paraphrased by article or control number only; read the official texts, and ask a qualified person whether and how they apply to you.

## Who the obligations fall on

LeanRDF is a component: a library and command-line checkers for RDF, RDFS, OWL 2 RL, SHACL and SPARQL. It is not an AI system and has no intended purpose of its own. The EU AI Act (Regulation (EU) 2024/1689) places Articles 12 and 15 on providers of high-risk AI systems. ISO/IEC 42001:2023 is a management-system standard for organizations. In both cases the obligation sits with the organization that builds or operates the system. What a component can offer is evidence that such an organization can cite: records its system can keep, and measured, stated properties of the component. That is the scope of this mapping.

Only evidence that exists in this release is listed. Where a row says "not provided", LeanRDF offers nothing for it.

## EU AI Act, Article 12 (record-keeping)

Article 12 concerns the automatic recording of events (logs) over a high-risk system's lifetime, so that its functioning can be traced. LeanRDF does not keep logs. Each check it runs produces a self-describing record that a system can store in its own logs:

| Aspect | Evidence in LeanRDF | Where |
|---|---|---|
| What was decided, and on what grounds | The JSON verdict of every command line (`--json`): `proven`, `unknown`, `rejected`, `input-error`, `inconsistent` or `refuted`, with exit codes 0 to 5 and the name of the theorem a `proven` stands for | `site/content/docs/cli.md`, `leanrdf-check`, `leanrdf-decide`, `leanrdf-policy`, `leanrdf-gate`, `leanrdf-shacl`, `leanrdf-sparql` |
| Which inputs a decision was about | The version-2 certificate envelope: `sha256:` digests of the data and query graphs over RDFC-1.0 canonical N-Quads, the rule set with its digest, the regime, the domain rules (axioms), the checker version and the Lean toolchain. A checker recomputes every digest and rejects a mismatch | `site/content/docs/certificates.md` ("Version 2: the envelope") |
| Changes to a knowledge base | The write gate emits statement records for each admitted change, in one transaction, with a provenance record naming the SHA-256 of the certificate behind each derived triple | `site/content/docs/gate.md` ("Records") |
| Decisions on an agent's tool calls | `leanrdf-policy decide` returns PERMIT, DENY, INCONSISTENT or NOT DECIDED with the evidence and theorem behind it | `site/content/docs/policy.md` |
| Which software produced a record | The release version in every envelope, `SHA256SUMS` and the build provenance of the executables | `provenance.md` |
| Retention, timestamps, access control of logs | Not provided: a matter for the system that stores the records | |

## EU AI Act, Article 15 (accuracy, robustness and cybersecurity)

Article 15 concerns an appropriate level of accuracy, robustness and cybersecurity, and declaring accuracy levels and metrics in the instructions for use. For a checker, "accuracy" can be stated exactly: what an accepted answer means, and where the implementation departs from its specification.

| Aspect | Evidence in LeanRDF | Where |
|---|---|---|
| What a `proven` verdict means | {{THEOREMS}} main theorems, machine-checked by Lean, each with its axioms read from the Lean environment; a verdict names the theorem it stands for | `trust-manifest.json`, `trust-manifest.md` |
| What the proofs rest on | The permitted axioms (`propext`, `Classical.choice`, `Quot.sound`), every `native_decide` with its reason, and the trusted executables with the SHA-256 of each source file | `trust-manifest.json` |
| Declared limits | Every knowing departure from the W3C texts, classed as soundness-neutral, incompleteness, scope, interoperability or assurance | `simplifications.json`, `simplifications.md` |
| Conformance metrics | Passed, failed and skipped tests per W3C suite, each skip with its reason | `w3c-report.json`, `w3c-report.md` |
| Behaviour on what it cannot decide | Four-valued verdicts: `unknown` never means `refuted`, and a failed or incomplete search is `unknown`, not a wrong answer | `site/content/docs/cli.md` |
| Robustness to faulty input | Tampered certificates are rejected (mutation tests); generated documents and certificates are checked against oracles with a fixed seed (`leanrdf-fuzz`); the parsers are compared with a second implementation (oxilite) | `site/content/docs/testing.md` |
| Cybersecurity of the supply chain | `SHA256SUMS`, SLSA build provenance tied to the release workflow, source digests in the trust manifest, statically linked executables with only system libraries | `provenance.md`, `reproducibility.md` |
| Accuracy of a whole AI system | Not provided: LeanRDF checks what it is given; the accuracy of the model or data that produced it is outside its scope | |

## ISO/IEC 42001:2023, Annex A

Annex A lists reference controls an organization selects for its AI management system. The rows below name controls by number with a short paraphrase of their subject; check the numbers and titles against your copy of the standard.

| Control (subject) | Evidence LeanRDF contributes |
|---|---|
| A.6.2.4 (verification and validation of an AI system) | The W3C report, the main theorems and their axioms, the fuzzing and mutation tests |
| A.6.2.7 (technical documentation of an AI system) | This pack: trust manifest, simplifications, W3C report; the manual at volland.github.io/rdf-lean |
| A.6.2.8 (recording of event logs) | The JSON verdicts, certificate envelopes and gate records described under Article 12 |
| A.7.5 (data provenance) | RDFC-1.0 digests of the data and query graphs in every envelope; provenance records of the write gate |
| A.10.3 (suppliers) | For an organization that takes LeanRDF as a supplied component: the provenance, digests and declared limits in this pack |

Not covered: the controls on policies, roles, resources, impact assessment and use of AI systems (A.2 to A.5, A.8, A.9). They concern the organization, not a component.

## Generated

For release {{VERSION}}, commit `{{COMMIT}}`, toolchain `{{TOOLCHAIN}}`, by `scripts/assurance.py`.
