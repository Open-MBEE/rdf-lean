import LeanRDF.Canon.Sha256

/-!
# Source digests

SHA-256 (FIPS 180-4) of a source file, with `LeanRDF.Canon.sha256`, the digest the certificate
envelopes use. That code is tested on the NIST vectors, not proven; the `trust` CI job compares
five file digests of the manifest with `sha256sum`.
-/

namespace LeanRDF.Trust

/-- The SHA-256 of a file's contents, as lower-case hexadecimal. The file must be UTF-8, which
every source file of the project is, so the digest is that of its bytes. -/
def fileSha256 (path : System.FilePath) : IO String := do
  return LeanRDF.Canon.sha256 (← IO.FS.readFile path)

/-- The `sha256sum` line of a file: digest, two spaces, path. -/
def sumLine (digest path : String) : String := s!"{digest}  {path}\n"

/-- One digest over a list of files: the SHA-256 of their `sha256sum` lines, sorted by path. -/
def listDigest (files : Array (String × String)) : String :=
  let sorted := files.qsort (·.1 < ·.1)
  LeanRDF.Canon.sha256 (String.join (sorted.toList.map fun (p, d) => sumLine d p))

end LeanRDF.Trust
