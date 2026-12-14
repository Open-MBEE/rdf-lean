import LeanRDFSparql.Entail.Run

/-- `lake exe leanrdf-sparql query --location FILE --query Q [--results-format F]
[--regime simple|rdf|rdfs] [--axioms RULES.n3] [--json]`. -/
def main (args : List String) : IO UInt32 := do
  let (code, out) ← LeanRDF.SparqlEntail.runCommand args
  if args.contains "--json" then IO.println out
  else if code == 0 then IO.print out else IO.eprintln out
  return code
