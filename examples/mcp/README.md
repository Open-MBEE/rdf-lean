# MCP session

`leanrdf-mcp` serves LeanRDF's command lines as Model Context Protocol tools over stdio: JSON-RPC 2.0, one message per line. Each tool result is the command line's `--json` verdict, unchanged.

- `session.jsonl`: a recorded client session, one message per line: `initialize`, the `notifications/initialized` notification (no answer), `tools/list`, and calls of `check` (proven, then a tampered certificate: rejected), `entail` (refuted, with a countermodel), `validate` (rejected: violations), `query` (a SPARQL SELECT), `policy_decide` (deny), a `check` on a missing file (an input error: `isError` true), a `check` without its certificate (error -32602), a malformed line (-32700), an unknown method (-32601) and `ping`.
- `session.sh FILE`: sends the lines of `FILE` to the server and prints its answers. Set `LEANRDF_MCP` to the executable.
- `expected/session.txt`: the answers, one line per request.

Paths in the session are relative to this directory, the server's working directory. Run it with `scripts/examples.sh mcp`.

## Client configuration

Build the server once (`cd mcp && lake build`), then point an MCP client at it. With `lake`:

```json
{
  "mcpServers": {
    "leanrdf": {
      "command": "lake",
      "args": ["exe", "leanrdf-mcp"],
      "cwd": "/path/to/rdf-lean/mcp"
    }
  }
}
```

or with the built executable, whose working directory is where your data lives:

```json
{
  "mcpServers": {
    "leanrdf": {
      "command": "/path/to/rdf-lean/mcp/.lake/build/bin/leanrdf-mcp",
      "cwd": "/path/to/your/data"
    }
  }
}
```

File arguments are paths relative to the server's working directory. The server writes only protocol messages to standard output, and one line to standard error when it starts.
