import LeanRDFDecide

/-! The W3C RDF 1.2 semantics suite, decided by `decideEntailment`. The suite is read in place
from `elpi/BridgeTests/data/rdf12-semantics` (data only, no Elpi). Tests that recognize a
datatype outside `D = {xsd:string, rdf:langString, rdf:dirLangString}` are not run: those listed
in its `expected-not-run.txt` (`rdf:JSON`), and those with recognized datatypes in the sixth
column of `index.txt` (`opaque-literal` and `malformed-literal`, run by the bridge over
`{xsd:integer}`), since the decision procedure is over D₀. Every other test of the simple, RDF and RDFS regimes is
decided: a test in the fragment must get its expected verdict, and a test outside it its expected
verdict or UNKNOWN. -/

namespace LeanRDF.Decide.Tests.Rdf12Semantics

open Model

def dir : System.FilePath := "../elpi/BridgeTests/data/rdf12-semantics"

def base : String := "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-semantics/"

def regimeOf : String → Option CRegime
  | "simple" => some .simple
  | "RDF" => some .rdf
  | "RDFS" => some .rdfs
  | _ => none

def graphOf (file : String) : IO (Except String Graph) := do
  return (Turtle.parse (← IO.FS.readFile (dir / file)) (base ++ file)).mapError toString

def expectedNotRun : IO (List String) := do
  let lines ← IO.FS.lines (dir / "expected-not-run.txt")
  return lines.toList.filterMap fun l =>
    if l.startsWith "#" || l.trimAscii.isEmpty then none else (l.splitOn ":").head?

/-- The counts of a run. -/
structure Counts where
  inFragment : Nat := 0
  decided : Nat := 0
  unknown : Nat := 0
  skipped : Nat := 0
  deriving Repr, BEq

-- @tg: implements:: [[openspec:entailment-decision#Decision conformance]] {note: "the suite runner"}
-- @tg: verifies:: [[openspec:entailment-decision#Decision conformance#Tests in the fragment are decided]] {level: e2e}
-- @tg: verifies:: [[openspec:entailment-decision#Decision conformance#Tests outside the fragment are never wrong]] {level: e2e}
/-- Decide the suite: the counts, and the failures. -/
def runSuite : IO (Counts × List String) := do
  let skip ← expectedNotRun
  let mut c : Counts := {}
  let mut fails : List String := []
  for line in ← IO.FS.lines (dir / "index.txt") do
    let ws := line.splitOn " "
    let (kind, name, regime, action, result) := (ws[0]!, ws[1]!, ws[2]!, ws[3]!, ws[4]!)
    if skip.contains name || (ws[5]?.getD "-") != "-" then
      c := { c with skipped := c.skipped + 1 }; continue
    let some r := regimeOf regime | fails := fails ++ [s!"{name}: regime {regime}"]; continue
    match ← graphOf action, ← graphOf result with
    | .ok g, .ok q =>
      let inFrag := fragment? r g q
      if inFrag then c := { c with inFragment := c.inFragment + 1 }
      let pos := kind == "entail+"
      match decideEntailment r g q with
      | .proven _ | .inconsistent _ =>
        if pos then c := { c with decided := c.decided + 1 }
        else fails := fails ++ [s!"{name}: negative test, but proven under {regime}"]
      | .refuted _ =>
        if pos then fails := fails ++ [s!"{name}: positive test, but refuted under {regime}"]
        else c := { c with decided := c.decided + 1 }
      | .unknown why _ =>
        if inFrag then fails := fails ++ [s!"{name}: in the fragment, but unknown: {why}"]
        else c := { c with unknown := c.unknown + 1 }
    | .error e, _ | _, .error e => fails := fails ++ [s!"{name}: {e}"]
  return (c, fails)

/-- The recorded counts. -/
def recorded : Counts := { inFragment := 1, decided := 20, unknown := 0, skipped := 9 }

end LeanRDF.Decide.Tests.Rdf12Semantics
