# leanrdf (Python)

A thin, pure-standard-library Python wrapper over LeanRDF's `--json` command lines. Each function runs one LeanRDF executable with `--json` and returns its JSON verdict. No Lean toolchain is needed: use the executables of a [release tarball](https://volland.github.io/rdf-lean/docs/install/) or the container image.

```python
import leanrdf

v = leanrdf.check(data="university.nt", query="query-kurt-person.nt", cert="kurt-person.json")
v.verdict, v.exit, v.theorem   # ('proven', 0, 'checkQuery_sound'), for example
v.raw                          # the whole JSON object the command line printed
```

| Function | Command line |
|---|---|
| `check(cert=, data=, statements=, view=, valid_at=, query=, regime=, datatypes=, axioms=, minimize=, out=)` | `leanrdf-check` |
| `check_countermodel(data=, query=, countermodel=, regime=, datatypes=)` | `leanrdf-check --countermodel` |
| `explain(data=, query=, cert=, countermodel=, regime=, datatypes=, axioms=)` | `leanrdf-check --explain` |
| `impact(statements=, from_=, to=, certificates=, regime=)` | `leanrdf-check impact` |
| `entail(data=, query=, regime=, evidence=, max_triples=, max_assignments=)` | `leanrdf-decide` |
| `validate(data=, shapes=)` | `leanrdf-shacl validate` |
| `query(location=, query=)` | `leanrdf-sparql query` |
| `gate(store=, add=, shapes=, tx=, first_eid=, remove=, manifest=, policy=, clash=, clash_rules=, model=)` | `leanrdf-gate admit` |
| `policy_decide(policies=, data=, agent=, action=, target=, purpose=, permit=, absence=, deny=, clash=, prefixes=)` | `leanrdf-policy decide` |

The arguments are the MCP server's (`leanrdf-mcp`), mapped to the same flags in the same order; `from_` is the MCP argument `from`. Every function also takes `bin_dir=`, `cwd=` (relative paths are read from it) and `timeout=`.

**Verdicts.** `proven`, `unknown`, `rejected`, `inconsistent` and `refuted` are returned as a `Verdict`, never raised. `unknown` never means `refuted`: it is not a no. Exit code 3 (`input-error`) raises `LeanRDFInputError`, whose `.verdict` holds the JSON. A missing executable raises `LeanRDFNotFoundError`.

**Finding the executables.** The directory in `LEANRDF_BIN` (the `bin/` of a release), else `PATH`.

## Install

From the repository (Python 3.9 or later; no dependencies):

```bash
pip install "git+https://github.com/Volland/rdf-lean@v0.13.1#subdirectory=wrappers/python"
# or, in a checkout
pip install ./wrappers/python
```

## Test

```bash
scripts/dist.sh    # or unpack a release tarball
LEANRDF_BIN=$PWD/dist/leanrdf-0.13.1-darwin-arm64/bin python3 -m unittest discover -v -s wrappers/python/tests
```

Without `LEANRDF_BIN` and with no executables on `PATH`, the tests that run executables are skipped.

## Publishing (manual)

The package is not on PyPI, and no workflow publishes it. A maintainer who decides to publish runs, from a clean checkout of a release tag:

```bash
cd wrappers/python
python3 -m pip install build twine
python3 -m build
python3 -m twine upload dist/*
```

Licence: MIT OR Apache-2.0.
