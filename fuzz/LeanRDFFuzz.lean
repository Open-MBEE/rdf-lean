import LeanRDFFuzz.Rng
import LeanRDFFuzz.Format
import LeanRDFFuzz.Gen.Rdf
import LeanRDFFuzz.Gen.Sparql
import LeanRDFFuzz.Gen.Cert
import LeanRDFFuzz.Mutate
import LeanRDFFuzz.Oxilite
import LeanRDFFuzz.Oracle
import LeanRDFFuzz.Minimize
import LeanRDFFuzz.Corpus
import LeanRDFFuzz.Cli

/-!
# LeanRDFFuzz

Seeded differential fuzzing of LeanRDF's parsers against oxilite, and certificate mutation
testing of `leanrdf-check`. Test tooling: no trusted tool requires it.
-/
