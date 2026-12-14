## MODIFIED Requirements

### Requirement: Release version
Every Lake package of the repository (`leanrdf`, `leanrdf-elpi`, `leanrdf-sparql`, `leanrdf-owl`, `leanrdf-shacl`, `leanrdf-statements`, `leanrdf-check`, `leanrdf-gate`, `leanrdf-decide`, `leanrdf-policy`, `leanrdf-mcp`) SHALL declare the version of the latest release, `0.9.0` since `add-policy-decisions`, together with a `description`, `keywords` and the site as `homepage`. The core package's description SHALL name RDF 1.2.

#### Scenario: Every package has the release version
- **WHEN** the eleven lakefiles are inspected
- **THEN** each declares `version := v!"0.9.0"`, a description, keywords and the homepage, and the core description says "RDF 1.2"
