import LeanRDFPolicy.Cli

/-! `lake exe leanrdf-policy`: see `LeanRDFPolicy.Cli`. -/

def main (args : List String) : IO UInt32 := do
  let (code, out) ← LeanRDF.Policy.Cli.run args
  IO.println out
  return code
