import LeanRDFElpi
import LeanRDFStatements.Json

/-! Elpi certificates with citations, over the store of `examples/certified-memory`: Elpi finds
the certificate over the export of a view and cites the records its facts come from; `checkMem`
decides. -/

namespace LeanRDF.BridgeTests.Memory

open LeanRDF Bridge Cert LeanRDF.Statements

private def store : StatementGraph :=
  ((readRecords "
{\"eid\": 1, \"s\": \"<http://example.org/memberOf>\", \"p\": \"<http://www.w3.org/2000/01/rdf-schema#domain>\", \"o\": \"<http://example.org/Person>\", \"txAdded\": 1}
{\"eid\": 3, \"s\": \"<http://example.org/ada>\", \"p\": \"<http://example.org/memberOf>\", \"o\": \"<http://example.org/staff>\", \"txAdded\": 3}
{\"eid\": 5, \"s\": \"<http://example.org/bob>\", \"p\": \"<http://example.org/memberOf>\", \"o\": \"<http://example.org/staff>\", \"txAdded\": 5}
").bind StatementGraph.ofList?).toOption.getD .empty

private def q : Graph := (NTriples.parse
  "_:who <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/Person> .\n").toOption.getD ∅

private def asOf4 : View := { tx := .asOf 4 }

/- In `asOf 4` only Ada is a member: Elpi certifies her and cites records 1 and 3. -/
#guard match memCertificate store asOf4 q with
  | .ok mc =>
    (mc.citations.map (·.eid)).mergeSort (· ≤ ·) == [1, 3] && isStrict store asOf4 mc &&
      checkMemB RDFS.rdfsRules store asOf4 q mc &&
      -- and the certificate still holds now: nothing it cites was retracted
      (impact store asOf4 {} [mc]).isEmpty && checkMemB RDFS.rdfsRules store {} q mc
  | .error _ => false

end LeanRDF.BridgeTests.Memory
