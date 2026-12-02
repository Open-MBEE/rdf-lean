import LeanRDFGate.Cli

/-! `lake exe leanrdf-gate`: see `LeanRDFGate.Cli`. -/

def main (args : List String) : IO UInt32 := do
  let (code, out) ← LeanRDF.Gate.Cli.run args
  IO.println out
  return code
