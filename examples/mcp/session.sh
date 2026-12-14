#!/bin/sh
# Replay a recorded MCP session: send each line of FILE to leanrdf-mcp and print its answers,
# one JSON-RPC message per line. The server's log line on standard error is dropped.
# Usage: LEANRDF_MCP=path/to/leanrdf-mcp examples/mcp/session.sh FILE
set -eu
exec "${LEANRDF_MCP:?set LEANRDF_MCP to the leanrdf-mcp executable}" < "$1" 2>/dev/null
