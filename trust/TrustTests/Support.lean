import LeanRDFTrust

/-! Helpers for the build-time scenario tests: each test is an `#eval` that throws, and so
fails the build, when its expectation does not hold. -/

namespace LeanRDF.Trust.Tests

open Lean Elab Command

/-- Fail with `msg` unless `b`. -/
def expect (b : Bool) (msg : String) : CommandElabM Unit :=
  unless b do throwError msg

/-- The repository root, seen from `trust/`, where Lake runs the build. -/
def repoRoot : CommandElabM System.FilePath := findRoot "."

end LeanRDF.Trust.Tests
