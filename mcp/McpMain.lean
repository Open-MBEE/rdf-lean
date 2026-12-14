import LeanRDFMcp

/-! `lake exe leanrdf-mcp`: the MCP server on standard input and output. See
`LeanRDFMcp.Server`. Standard output carries protocol messages only. -/

def main : IO UInt32 := do
  IO.eprintln s!"leanrdf-mcp {LeanRDF.release}: MCP over stdio"
  LeanRDF.Mcp.serve (← IO.getStdin) (← IO.getStdout)
  return 0
