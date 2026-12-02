import LeanRDFGate.Manifest

/-!
# Deltas

A delta is what an agent proposes to write: triples to add and triples to remove, each read
from RDF 1.2 N-Triples, and a manifest that marks some added triples as derived. A derived
triple is also an added triple; the others are *asserted*. Each derived triple carries the
certificate that proves it, read from the path the manifest gives.
-/

namespace LeanRDF.Gate

open Check

/-- A derived triple with its certificate. -/
structure Derived where
  triple : Triple
  regime : Regime
  cert : Cert.Certificate
  deriving Inhabited

/-- A delta, its certificates read. `added` keeps the order of the addition, derived triples
included; `asserted` is `added` without the derived triples. -/
structure Delta where
  added : List Triple
  derived : List Derived
  remove : List Triple
  deriving Inhabited

namespace Delta

/-- The added triples that are not derived. -/
def asserted (d : Delta) : List Triple :=
  d.added.filter fun t => !d.derived.any (·.triple == t)

/-- The derived triples. -/
def derivedTriples (d : Delta) : List Triple := d.derived.map (·.triple)

end Delta

-- @tg: implements:: [[openspec:write-gate#Delta format]]
/-- Check a manifest against the addition: every derived triple must be added. The
certificates are read by `read`. -/
def checkManifest (added : List Triple) (m : Manifest) : Except String Unit := do
  for e in m.derived do
    unless added.contains e.triple do
      throw s!"manifest: the derived triple {tripleText e.triple} is not among the added triples"

/-- Build a delta from the addition, the removal, the manifest and a way to read each
certificate (the command line reads files; tests give them directly). -/
def Delta.build {m : Type → Type} [Monad m] [MonadExcept String m]
    (add remove : Graph) (man : Manifest)
    (readCert : System.FilePath → m Cert.Certificate) : m Delta := do
  let added := add.toList
  match checkManifest added man with
  | .error e => throw e
  | .ok () => pure ()
  let derived ← man.derived.mapM fun e => do
    return { triple := e.triple, regime := e.regime, cert := ← readCert e.cert : Derived }
  return { added, derived, remove := remove.toList }

end LeanRDF.Gate
