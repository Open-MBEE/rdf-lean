import LeanRDFElpi.Encode
import LeanRDFElpi.Codegen
import LeanRDFElpi.Saturate
import LeanRDFElpi.Certify
import LeanRDFElpi.CertifyMem
import LeanRDFElpi.Countermodel
import LeanRDFElpi.Demo
import LeanRDFElpi.Oxilite.Run
import LeanRDFElpi.Classify

/-!
# LeanRDFElpi

The untrusted search side: RDF terms in Elpi, rule clauses generated from the proven rule list,
and forward-chaining saturation that reads its closure back into Lean.
-/
