import LeanRDFFuzz

/-! `lake exe leanrdf-fuzz parsers|certs|replay|record [options]`. A panic in the code under test
ends the run (`LEAN_ABORT_ON_PANIC=1`, set by re-running itself), so that it counts as a
failure; the last printed case names the input. -/

def main (args : List String) : IO UInt32 :=
  LeanRDF.Fuzz.Cli.abortOnPanic args (LeanRDF.Fuzz.Cli.main args)
