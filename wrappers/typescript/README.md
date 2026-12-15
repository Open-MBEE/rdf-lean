# @leanrdf/client (TypeScript)

A thin TypeScript client over LeanRDF's `--json` command lines, for Node.js 18 or later, with no runtime dependencies. Each function runs one LeanRDF executable with `--json` (`child_process.execFile`) and resolves to its JSON verdict. No Lean toolchain is needed: use the executables of a [release tarball](https://volland.github.io/rdf-lean/docs/install/) or the container image.

```ts
import { check, LeanRDFInputError } from "@leanrdf/client";

const v = await check({ data: "university.nt", query: "query-kurt-person.nt", cert: "kurt-person.json" });
v.verdict; v.exit; v.theorem;   // "proven", 0, the theorem's name
v.raw;                          // the whole JSON object the command line printed
```

| Function | Command line |
|---|---|
| `check({cert, data?, statements?, view?, valid_at?, query?, regime?, datatypes?, axioms?, minimize?, out?})` | `leanrdf-check` |
| `checkCountermodel({data, query, countermodel, regime?, datatypes?})` | `leanrdf-check --countermodel` |
| `explain({data, query?, cert?, countermodel?, regime?, datatypes?, axioms?})` | `leanrdf-check --explain` |
| `impact({statements, from, to, certificates, regime?})` | `leanrdf-check impact` |
| `entail({data, query, regime?, evidence?, max_triples?, max_assignments?})` | `leanrdf-decide` |
| `validate({data, shapes})` | `leanrdf-shacl validate` |
| `query({location, query})` | `leanrdf-sparql query` |
| `gate({store, add, shapes, tx, first_eid, remove?, manifest?, policy?, clash?, clash_rules?, model?})` | `leanrdf-gate admit` |
| `policyDecide({policies, data, agent, action, target, purpose, permit?, absence?, deny?, clash?, prefixes?})` | `leanrdf-policy decide` |

The argument names are the MCP server's (`leanrdf-mcp`), mapped to the same flags in the same order; `checkCountermodel` and `policyDecide` are the MCP tools `check_countermodel` and `policy_decide`, and `call(tool, args)` takes the MCP names. Each function takes a second argument `{binDir?, cwd?, timeout?}`; relative paths are read from `cwd`.

**Verdicts.** `proven`, `unknown`, `rejected`, `inconsistent` and `refuted` resolve. `unknown` never means `refuted`: it is not a no. Exit code 3 (`input-error`) rejects with `LeanRDFInputError`, whose `.verdict` holds the JSON. A missing executable rejects with `LeanRDFNotFoundError`.

**Finding the executables.** The directory in `LEANRDF_BIN` (the `bin/` of a release), else `PATH`.

## Install

From a checkout of the repository: build the package once, then install it by path (npm links the folder) or as a tarball.

```bash
git clone https://github.com/Volland/rdf-lean && cd rdf-lean/wrappers/typescript
npm install && npm run build           # TypeScript is the only (development) dependency
cd /your/project && npm install /path/to/rdf-lean/wrappers/typescript
# or: npm pack in wrappers/typescript, then npm install ./leanrdf-client-0.13.1.tgz
```

## Test

```bash
cd wrappers/typescript
npm install            # TypeScript only
LEANRDF_BIN=$PWD/../../dist/leanrdf-0.13.1-darwin-arm64/bin npm test
```

Without `LEANRDF_BIN` and with no executables on `PATH`, the tests that run executables are skipped.

## Publishing (manual)

The package is not on npm, and no workflow publishes it. A maintainer who decides to publish runs, from a clean checkout of a release tag: `cd wrappers/typescript && npm ci && npm test && npm publish --access public` (`prepack` compiles `dist/`).

Licence: MIT OR Apache-2.0.
