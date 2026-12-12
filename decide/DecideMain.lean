import LeanRDFDecide.Cli

def main (args : List String) : IO UInt32 := do
  let (code, out) ← LeanRDF.Decide.Cli.run args
  IO.println out
  return code
