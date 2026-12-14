import LeanRDFElpi.Certify
import LeanRDFStatements.Memory

/-!
# Memory certificates from Elpi

When the data is a statement graph in a view, certify the query over the view's export and cite,
for each `fact` node that is the base triple of a record live in the view, the first such record.
Facts that are reifying or clock triples need no citation, so the result is strict whenever every
other fact is a live base triple, which holds for any certificate over the export. Untrusted:
`checkMem` decides.
-/

namespace LeanRDF.Bridge

open Cert LeanRDF.Statements

/-- The citations of a certificate over the export of `sg` in `v`: each `fact` node that is the
base triple of a live record cites the record with the smallest eid. -/
def citationsFor (sg : StatementGraph) (v : View) (c : Certificate) : List Citation :=
  c.nodes.filterMap fun n =>
    if n.rule == "fact" then
      (sg.records.find? fun r => r.live v && r.base == n.conclusion).map fun r => ⟨n.id, r.eid⟩
    else none

/-- Saturate the export of `sg` in `v` with `rules` in Elpi, certify `q`, and cite the records
the facts come from. -/
def memCertificate (sg : StatementGraph) (v : View) (q : Graph) (fuel : Nat := Elpi.defaultFuel)
    (rules : List Rule := RDFS.rdfsRules) : Except String MemCert := do
  let c ← entailmentCertificate (sg.toRDF v) q fuel rules
  return { cert := c, citations := citationsFor sg v c }

end LeanRDF.Bridge
