import LeanRDFTrust

/-! `lake exe leanrdf-trust`: see `LeanRDFTrust.Cli`. -/

unsafe def main (args : List String) : IO UInt32 := LeanRDF.Trust.run args
