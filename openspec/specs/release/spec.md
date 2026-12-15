# release Specification

## Purpose
The release contract of LeanRDF: the dual licence, the version every package declares, continuous integration of every package, and the tagged public releases with notes on what each version proves and trusts.

## Requirements

### Requirement: Licence
LeanRDF SHALL be licensed `MIT OR Apache-2.0`, with `LICENSE-MIT` and `LICENSE-APACHE` at the repository root, the licence named in the README, and `license := "MIT OR Apache-2.0"` in both lakefiles. Vendored third-party files SHALL keep their own licences.

#### Scenario: Licence files and metadata
- **WHEN** the repository root and both lakefiles are inspected
- **THEN** both licence files exist, the README names the dual licence, and both packages declare it

### Requirement: Continuous integration
A GitHub Actions workflow SHALL build and test the core package and the Elpi package on every push and pull request to `main`, and run the demo on the example ontology, failing the run when the demo does not exit with code 0.

#### Scenario: CI runs both packages
- **WHEN** a commit is pushed to `main`
- **THEN** the CI workflow runs `lake build` and `lake test` at the root and in `elpi/`, and runs the demo, and all steps succeed

#### Scenario: Pages actions off Node 20
- **WHEN** the Pages workflow runs
- **THEN** none of its actions logs the Node.js 20 deprecation warning

### Requirement: Tagged public release
The repository SHALL be public after a secrets scan of the tree and history, and `v0.1.0` SHALL be tagged on `main` and published as a GitHub release with notes listing what the version proves and what it trusts.

#### Scenario: Release exists
- **WHEN** the release page of `Volland/rdf-lean` is opened
- **THEN** `v0.1.0` is listed with its notes, and the repository is public

### Requirement: Release version
Every Lake package of the repository (`leanrdf`, `leanrdf-elpi`, `leanrdf-sparql`, `leanrdf-owl`, `leanrdf-shacl`, `leanrdf-statements`, `leanrdf-check`, `leanrdf-gate`, `leanrdf-decide`, `leanrdf-policy`, `leanrdf-mcp`) SHALL declare the version of the latest release, `0.9.0` since `add-policy-decisions`, together with a `description`, `keywords` and the site as `homepage`. The core package's description SHALL name RDF 1.2.

#### Scenario: Every package has the release version
- **WHEN** the eleven lakefiles are inspected
- **THEN** each declares `version := v!"0.9.0"`, a description, keywords and the homepage, and the core description says "RDF 1.2"

### Requirement: RDF 1.2 release
`v0.2.0` SHALL be tagged on `main` after `add-rdf12-core`, `add-rdf12-syntax` and `add-rdf12-semantics` are archived, and published as a GitHub release whose notes list the RDF 1.2 capabilities, the breaking Lean API changes (`Term.triple`, `Literal.dirLang`, the new interpretation fields), what the version proves and what it trusts.

#### Scenario: Release v0.2.0 exists
- **WHEN** the release page of `Volland/rdf-lean` is opened
- **THEN** `v0.2.0` is listed with its notes, after `v0.1.0`

### Requirement: Statement graphs release
`v0.3.0` SHALL be tagged on `main` after `add-statement-graphs` is archived, and published as a GitHub release whose notes list the `leanrdf-statements` package, its theorems, its command line, what the version proves and what it trusts. CI SHALL build and test `statements/` and run its examples.

#### Scenario: Release v0.3.0 exists
- **WHEN** the release page of `Volland/rdf-lean` is opened
- **THEN** `v0.3.0` is listed with its notes, after `v0.2.0`

### Requirement: tiramemsu alignment release
`v0.3.1` SHALL be tagged on `main` after `align-sg-with-tiramemsu` is archived, and published as a GitHub release whose notes state the renamed valid-time predicates as a format change and the tiramemsu cross-check.

#### Scenario: Release v0.3.1 exists
- **WHEN** the release page of `Volland/rdf-lean` is opened
- **THEN** `v0.3.1` is listed with its notes, after `v0.3.0`

### Requirement: Proof-carrying answers release
`v0.4.0` SHALL be tagged on `main` after `add-certificate-check` and `add-certificate-envelope` are archived, and published as a GitHub release whose notes list:
- `leanrdf-check` and its verdicts;
- certificate version 2 and its envelope;
- RDFC-1.0 and digests;
- what the version proves and what it trusts.

CI SHALL build and test `check/` and run its example.

#### Scenario: Release v0.4.0 exists
- **WHEN** the release page of `Volland/rdf-lean` is opened
- **THEN** `v0.4.0` is listed with its notes, after `v0.3.1`

### Requirement: Four-valued verdicts release
`v0.5.0` SHALL be tagged on `main` after `add-inconsistency-certificates` and `add-countermodels` are archived. It SHALL be published as a GitHub release whose notes do all of the following:
- list the four verdicts (PROVEN, REFUTED, UNKNOWN, INCONSISTENT) with their exit codes `0`, `5`, `1` and `4`;
- name the clash and countermodel theorems;
- state that REFUTED is relative to the recognized datatypes, and that OWL countermodels are out of scope;
- state what the version proves and what it trusts.

#### Scenario: Release v0.5.0 exists
- **WHEN** the release page of `Volland/rdf-lean` is opened
- **THEN** `v0.5.0` is listed with its notes, after `v0.4.0`

### Requirement: Write gate release
`v0.6.0` SHALL be tagged on `main` after `add-write-gate` is archived, and published as a GitHub release whose notes list the `leanrdf-gate` package, the admission theorems, the consistency policies, the command line, what the version proves and what it trusts. CI SHALL build and test `gate/` and run its example.

#### Scenario: Release v0.6.0 exists
- **WHEN** the release page of `Volland/rdf-lean` is opened
- **THEN** `v0.6.0` is listed with its notes, after `v0.5.0`

### Requirement: Contributors' release
`v0.6.1` SHALL be tagged on `main` after pull requests #7, #8 and #9 are merged, and published as a GitHub release whose notes list the Lean modules, Lean 4.36.0 support, skolemization and the RDFC-1.0 fix, credit their contributor, and state what the version proves and what it trusts.

#### Scenario: Release v0.6.1 exists
- **WHEN** the release page of `Volland/rdf-lean` is opened
- **THEN** `v0.6.1` is listed with its notes, after `v0.6.0`

### Requirement: OWL contributors' release
`v0.7.0` SHALL be tagged on `main` after pull requests #11 and #10 are merged, and published as a GitHub release whose notes list the property-chain rules, the exposed OWL rule definitions, the changed `owlRules` digest and the new `OWLConds` field, credit their contributor, and state what the version proves and what it trusts.

#### Scenario: Release v0.7.0 exists
- **WHEN** the release page of `Volland/rdf-lean` is opened
- **THEN** `v0.7.0` is listed with its notes, after `v0.6.1`

### Requirement: Proof-carrying memory release
`v0.8.0` SHALL be tagged on `main` after `add-proof-carrying-memory` is archived, and published as a GitHub release whose notes list citations, the memory check and its theorems, retraction impact, the new `leanrdf-check` options, what the version proves and what it trusts.

#### Scenario: Release v0.8.0 exists
- **WHEN** the release page of `Volland/rdf-lean` is opened
- **THEN** `v0.8.0` is listed with its notes, after `v0.7.0`

### Requirement: Policy decisions release
`v0.9.0` SHALL be tagged on `main` after `add-policy-decisions` is archived, and published as a GitHub release whose notes list the `leanrdf-policy` package, the policy vocabulary and its value classes, the decision theorems, the decisions within the fragment, the guard example, the ODRL subset, what the version proves and what it trusts. CI SHALL build and test `policy/` and run its example.

#### Scenario: Release v0.9.0 exists
- **WHEN** the release page of `Volland/rdf-lean` is opened
- **THEN** `v0.9.0` is listed with its notes, after `v0.8.0`

### Requirement: Agent surface and distribution release
`v0.10.0` SHALL be tagged on `main` after `add-mcp-server` and `add-distribution` are archived, and published as a GitHub release whose notes list the `leanrdf-mcp` package and its tools, the JSON output of `leanrdf-shacl` and `leanrdf-sparql`, the release tarballs, the container image and the wrappers, what the version proves and what it trusts. The release workflow SHALL attach the Linux and macOS tarballs and `SHA256SUMS` to it.

#### Scenario: Release v0.10.0 exists
- **WHEN** the release page of `Volland/rdf-lean` is opened
- **THEN** `v0.10.0` is listed with its notes and its tarballs, after `v0.9.0`

### Requirement: Domain rules release
`v0.11.0` SHALL be tagged on `main` after `add-domain-rules` is archived, and published as a GitHub release whose notes list the rule syntax, entailment under domain rules and its theorems, the envelope's axioms, `--axioms` in the command lines, the MCP tools and the wrappers, what the version proves and what it trusts. The release workflow SHALL attach the Linux and macOS tarballs and `SHA256SUMS` to it.

#### Scenario: Release v0.11.0 exists
- **WHEN** the release page of `Volland/rdf-lean` is opened
- **THEN** `v0.11.0` is listed with its notes and its tarballs, after `v0.10.0`

### Requirement: Entailment regimes release
`v0.12.0` SHALL be tagged on `main` after `add-sparql-entailment` is archived, and published as a GitHub release whose notes list the regimes, what is proven for every answer, when an answer is complete, the command line, MCP and wrapper arguments, and what is left out. The release workflow SHALL attach the Linux and macOS tarballs and `SHA256SUMS` to it.

#### Scenario: Release v0.12.0 exists
- **WHEN** the release page of `Volland/rdf-lean` is opened
- **THEN** `v0.12.0` is listed with its notes and its tarballs, after `v0.11.0`

### Requirement: Assurance pack release
`v0.13.0` SHALL be tagged on `main` after `add-assurance-pack` is archived, and published as a GitHub release whose notes describe the assurance pack and how to check it. The release workflow SHALL attach the Linux and macOS tarballs, `leanrdf-0.13.0-assurance.tar.gz` and `SHA256SUMS` to it.

#### Scenario: Release v0.13.0 exists
- **WHEN** the release page of `Volland/rdf-lean` is opened
- **THEN** `v0.13.0` is listed with its notes, its tarballs and its assurance pack, after `v0.12.0`

### Requirement: Assurance pack fix release
`v0.13.1` SHALL be tagged on `main` with the fix that builds `TrustAll` before the trust manifest is generated, and published as a GitHub release with the Linux and macOS tarballs, `leanrdf-0.13.1-assurance.tar.gz` and `SHA256SUMS`, because the `v0.13.0` release run failed before attaching any file.

#### Scenario: Release v0.13.1 exists
- **WHEN** the release page of `Volland/rdf-lean` is opened
- **THEN** `v0.13.1` is listed with its notes, its tarballs and its assurance pack, after `v0.13.0`

### Requirement: Explanations release
`v0.14.0` SHALL be tagged on `main` after `add-faithful-explanations` is archived, and published as a GitHub release whose notes list minimal certificates, faithful explanations and their theorems, the command-line options, the MCP tool `explain` and the wrapper functions, and what is left out. The release workflow SHALL attach the Linux and macOS tarballs, the assurance pack and `SHA256SUMS` to it.

#### Scenario: Release v0.14.0 exists
- **WHEN** the release page of `Volland/rdf-lean` is opened
- **THEN** `v0.14.0` is listed with its notes, its tarballs and its assurance pack, after `v0.13.1`
