import LeanRDFSparql.Entail.Closure
import LeanRDFSparql.Entail.Complete
import LeanRDFSparql.Entail.Run

/-!
# LeanRDFSparqlEntail

SPARQL 1.1 under the simple, RDF and RDFS entailment regimes, optionally under domain rules:
the proven evaluator of `LeanRDFSparql` over the certified closure of `leanrdf-decide`, sound
for every query (`bgp_entailed`, `positive_entailed`, `regimeRows_answer`) and complete on a
stated fragment (`closure_complete`, `bgp_complete`).
-/
