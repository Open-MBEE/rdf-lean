---
title: "Proven verdicts as MCP tools, and LeanRDF without Lean"
date: 2026-12-14
summary: LeanRDF 0.10.0 serves its verified checkers to AI agents over the Model Context Protocol, and ships them as executables that need no Lean toolchain. The server passes each checker's JSON verdict through unchanged, so it adds no claim of its own.
---
# Proven verdicts as MCP tools, and LeanRDF without Lean

Until now, an agent that wanted a LeanRDF verdict had to run a command line and read what it printed. That reading step is exactly where a certified answer turns back into an uncertified one: a model that misreads "rejected" as "false", or "unknown" as "no", has thrown the proof away.

LeanRDF 0.10.0 removes that step. `leanrdf-mcp` is a [Model Context Protocol](https://modelcontextprotocol.io) server, and every LeanRDF command line becomes a tool whose result is structured data: a verdict, an exit code, and the name of the theorem behind it.

## Eight tools, one vocabulary

| Tool | What it answers | Command line |
|---|---|---|
| `check` | Does this certificate prove the query from the data? | `leanrdf-check` |
| `check_countermodel` | Does this countermodel prove the query does *not* follow? | `leanrdf-check --countermodel` |
| `impact` | Which certificates lose their support when the store's view moves? | `leanrdf-check impact` |
| `entail` | Decide simple, RDF or RDFS entailment, with checked evidence either way | `leanrdf-decide` |
| `validate` | Does the data conform to these SHACL shapes? | `leanrdf-shacl validate` |
| `query` | Answer this SPARQL query | `leanrdf-sparql query` |
| `gate` | May this write enter the store? | `leanrdf-gate admit` |
| `policy_decide` | May this agent make this tool call? | `leanrdf-policy decide` |

Every result uses the [one verdict vocabulary]({{BASE}}/docs/cli/) the command lines share: `proven`, `unknown`, `rejected`, `input-error`, `inconsistent`, `refuted`. Here is the recorded session in `examples/mcp/`, asking `check` about a certificate:

```json
{"bound":true,"dataTriples":12,"exit":0,"goals":[6],"nodes":7,"queryTriples":1,
 "regime":"rdfs","theorem":"checkQuery_sound","verdict":"proven"}
```

The same call with a tampered certificate:

```json
{"exit":2,"reason":"node 6: premises do not match the body of rdfs9","regime":"rdfs",
 "verdict":"rejected"}
```

And `entail`, asked whether Tom is a dog when the data says nothing of the kind:

```json
{"exit":5,"fragment":true,"regime":"rdfs","sorts":55,
 "theorem":"checkCountermodel_sound_rdfs","verdict":"refuted"}
```

That last one is a proof of *absence*: a countermodel of 55 sorts in which the data holds and the query fails, checked by `checkCountermodel_sound_rdfs`.

## The server adds nothing

The design rule is that the server must not become a new place where verdicts come from. Each tool calls the command line's `run` function in the same process, with `--json`, and returns its JSON unchanged, both as text and as `structuredContent`. The server never writes a verdict or names a theorem itself. What it adds to the trusted base is the mapping from tool arguments to flags, and the JSON-RPC framing around it.

One more choice matters for agents. Only an input error, such as a missing file, sets `isError`. A `rejected` certificate, an `unknown` search or a `refuted` query is a normal result, because each is a correct answer an agent should branch on, not a failure to retry. The tool descriptions say so too: `unknown` never means `refuted`, and rejected evidence proves nothing either way.

## Connecting a client

```json
{
  "mcpServers": {
    "leanrdf": {
      "command": "/path/to/leanrdf-0.10.0-linux-x86_64/bin/leanrdf-mcp",
      "cwd": "/path/to/your/data"
    }
  }
}
```

File arguments are paths relative to that working directory.

## No Lean toolchain needed

Feature F13 of the roadmap ships the checkers as executables. Each release now has tarballs for Linux x86_64 and macOS arm64 with `leanrdf-check`, `-decide`, `-shacl`, `-sparql`, `-gate`, `-policy`, `-sg` and `-mcp`. Lean links its runtime statically, so the executables depend only on system libraries, and the release script fails if that ever stops being true. The tarballs come with `SHA256SUMS` and SLSA build provenance:

```bash
gh release download v0.10.0 -R Volland/rdf-lean -p 'leanrdf-0.10.0-linux-x86_64.tar.gz' -p SHA256SUMS
sha256sum -c --ignore-missing SHA256SUMS
gh attestation verify leanrdf-0.10.0-linux-x86_64.tar.gz -R Volland/rdf-lean
```

The same executables are in a container image, run as a non-root user with no entrypoint, so the command names the tool:

```bash
docker run --rm -v "$PWD:/work" ghcr.io/volland/rdf-lean:0.10.0 \
  leanrdf-check --data d.nt --query q.nt --cert c.json --json
docker run --rm -i -v "$PWD:/work" ghcr.io/volland/rdf-lean:0.10.0 leanrdf-mcp   # MCP over stdio
```

For programs rather than agents, thin wrappers call the same command lines with the same argument names as the MCP tools. `leanrdf` is for Python 3.9 and later and uses only the standard library. `@leanrdf/client` is for Node.js 18 and later and has no runtime dependencies. Both raise only on an input error and return every other verdict:

```python
from leanrdf import check
v = check(data="university.nt", query="query-kurt-person.nt", cert="kurt-person.json")
print(v.verdict, v.theorem)   # proven checkQuery_sound
```

## What is proven, and what is not

No new theorem comes with this release: the verdicts and the theorems they name are those of 0.9.0. The new trusted parts are small and named in the [release notes](https://github.com/Volland/rdf-lean/releases/tag/v0.10.0): the server's argument mapping and framing, the wrappers' argument mapping, and the release build, which provenance ties to the workflow and commit.

The SPARQL tool reports `proven` with `executeRows_answer`. That theorem covers the evaluator: the rows are exactly the answer the SPARQL algebra defines for the parsed query. The query parser and the result writers are tested but not proven, and the [MCP page]({{BASE}}/docs/mcp/) says so.

Not served yet: `classify` (OWL classification needs the Elpi search, which is not in the shipped executables) and `explain`. Not built yet: Windows, Linux arm64 and Intel macOS.

## Next

Policies in 0.9.0 have fixed rule patterns. Next on the roadmap is F14, domain rules as named axioms: a user writes "a contractor with an active NDA may read design documents" as a rule, and a certificate proves the query from the data *together with* those rules, with the rules listed in its envelope. Trust then visibly rests on the rules the user wrote.
