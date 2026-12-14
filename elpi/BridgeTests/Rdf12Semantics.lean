import LeanRDFElpi

/-! The W3C RDF 1.2 semantics suite (`BridgeTests/data/rdf12-semantics`), run at build time.

For each test of regime `simple`, `RDF` or `RDFS`, the action and result graphs are read with
Turtle 1.2, and the test's recognized datatypes `ds` from the sixth column of `index.txt`. With
an empty `ds`, the action is saturated in Elpi under that regime's rules (`simpleRules`,
`rdfRules`, `rdfsRules`) and a certificate is built for the result, its blank nodes existential.
A positive test passes when the checker accepts the certificate under the same rules, which by
`checkQuery_sound_simple`, `checkQuery_sound_rdf` and `checkQuery_sound` proves the entailment.
With a non-empty `ds`, the value normalizations of both graphs are saturated and certified under
the regime's rules over `ds` (`simpleRules`, `rdfRulesOver ds`, `rdfsRulesOver ds`), and
`checkQueryOver ds` decides, which by `checkQueryOver_sound_d`, `_rdf` and `checkQueryOver_sound`
proves the entailment over `ds`. A test whose result is `false` passes when a clash certificate
found in the saturation is accepted under the regime's rules and clash rules over `ds`
(`dClashRulesOver ds`, under RDFS with `rdfsClashRules`), which by `checkClash_sound_over_d`,
`_rdf` and `_rdfs` proves that no interpretation of the regime recognizing `ds` satisfies the
action.
A negative test passes when no certificate is accepted: the result is *not derived*, which is
not a proof of non-entailment ([[decisions#Demo never claims non-entailment]]); the
non-entailment of `triple-term-not-asserted` is proven by a countermodel in
`Tests/Semantics/TripleTerms.lean`. Tests in `expected-not-run.txt` are skipped, each with its
reason. Any other outcome throws, which fails `lake test`. -/

namespace LeanRDF.BridgeTests.Rdf12Semantics

open LeanRDF Bridge Cert

private def dir : System.FilePath := "BridgeTests/data/rdf12-semantics"

private def base : String := "https://w3c.github.io/rdf-tests/rdf/rdf12/rdf-semantics/"

/-- The rule set of an entailment regime over the recognized datatypes `ds`: the base rule
lists when `ds` is empty. -/
private def rulesFor (ds : List Xsd.DType) : String → Option (List Rule)
  | "simple" => some RDFS.simpleRules
  | "RDF" => some (if ds.isEmpty then RDFS.rdfRules else RDFS.rdfRulesOver ds)
  | "RDFS" => some (if ds.isEmpty then RDFS.rdfsRules else RDFS.rdfsRulesOver ds)
  | _ => none

/-- The clash rules of an entailment regime over `ds`. -/
private def clashRulesFor (ds : List Xsd.DType) : String → List ClashRule
  | "RDFS" => rdfsClashRules ++ dClashRulesOver ds
  | _ => dClashRulesOver ds

/-- The recognized datatypes of a test: `-` for none, otherwise a comma-separated list of
`xsd:` names; `none` when one of them is not a `DType` (`rdf:JSON`). -/
private def datatypesOf (col : String) : Option (List Xsd.DType) :=
  if col == "-" then some [] else
    (col.splitOn ",").mapM fun n => Xsd.DType.all.find? ("xsd:" ++ ·.name == n)

/-- The checker accepts an Elpi certificate for `q` from `g` modulo the values of `ds`: both
graphs are normalized for the search, and `checkQueryOver` decides. -/
private def certifiedOver (ds : List Xsd.DType) (rules : List Rule) (g q : Graph) : Bool :=
  q.toList.all (fun t => decide t.WellFormed) &&
    match entailmentCertificate (g.vnorm ds) (q.vnorm ds) (rules := rules) with
    | .ok c => (checkQueryOver ds rules g q c).toBool
    | .error _ => false

/-- A clash certificate found in the Elpi saturation of `g` is accepted by the clash checker. -/
private def inconsistent (rules : List Rule) (clashes : List ClashRule) (g : Graph) : Bool :=
  match saturate rules g >>= (clashCertificate · clashes) with
  | .ok (some c) => (checkClash rules clashes g c).toBool
  | _ => false

/-- The checker accepts an Elpi certificate for `q` from `g` under the regime's rules, and `q` is
well formed, as `checkQuery_sound_simple` requires. -/
private def certified (rules : List Rule) (g q : Graph) : Bool :=
  q.toList.all (fun t => decide t.WellFormed) &&
    match entailmentCertificate g q (rules := rules) with
    | .ok c => (checkQuery rules g q c).toBool
    | .error _ => false

/-- The names of the tests not run. -/
private def expectedNotRun : IO (List String) := do
  let lines ← IO.FS.lines (dir / "expected-not-run.txt")
  return lines.toList.filterMap fun l =>
    if l.startsWith "#" || l.trimAscii.isEmpty then none else (l.splitOn ":").head?

private def graphOf (file : String) : IO (Except String Graph) := do
  return (Turtle.parse (← IO.FS.readFile (dir / file)) (base ++ file)).mapError toString

-- @tg: implements:: [[openspec:rdf-semantics#RDF 1.2 semantics conformance]] {since: "0.2.0", note: "the suite runner"}
/-- Run the suite: the numbers of certified positive tests, not-derived negative tests, tests
with result `false` whose clash is certified, and skipped tests, or throw with the failures. -/
def runSuite : IO (Nat × Nat × Nat × Nat) := do
  let skip ← expectedNotRun
  let mut fails : Array String := #[]
  let mut pos := 0
  let mut neg := 0
  let mut clash := 0
  let mut skipped := 0
  for line in ← IO.FS.lines (dir / "index.txt") do
    let ws := line.splitOn " "
    let (kind, name, regime, action, result) := (ws[0]!, ws[1]!, ws[2]!, ws[3]!, ws[4]!)
    if skip.contains name then skipped := skipped + 1; continue
    let some ds := datatypesOf (ws[5]?.getD "-")
      | fails := fails.push s!"{name}: datatypes {ws[5]?.getD ""} not recognized"; continue
    let some rules := rulesFor ds regime | fails := fails.push s!"{name}: regime {regime} not run"; continue
    if result == "false" then
      match ← graphOf action with
      | .ok g =>
        if kind == "entail+" && inconsistent rules (clashRulesFor ds regime) g then clash := clash + 1
        else fails := fails.push s!"{name}: no clash certified under {regime} over {ws[5]?.getD "-"}"
      | .error e => fails := fails.push s!"{name}: {e}"
      continue
    match ← graphOf action, ← graphOf result with
    | .ok g, .ok q =>
      let ok := if ds.isEmpty then certified rules g q else certifiedOver ds rules g q
      if kind == "entail+" then
        if ok then pos := pos + 1 else fails := fails.push s!"{name}: not certified under {regime}"
      else
        if ok then fails := fails.push s!"{name}: negative test, but certified under {regime}"
        else neg := neg + 1
    | .error e, _ | _, .error e => fails := fails.push s!"{name}: {e}"
  unless fails.isEmpty do
    throw <| IO.userError s!"{fails.size} W3C RDF 1.2 semantics test(s) failed:\n{"\n".intercalate fails.toList}"
  return (pos, neg, clash, skipped)

-- @tg: verifies:: [[openspec:rdf-semantics#RDF 1.2 semantics conformance#Positive tests are certified]] {level: e2e}
-- @tg: verifies:: [[openspec:rdf-semantics#RDF 1.2 semantics conformance#Skipped tests are listed with reasons]] {level: e2e}
/-- info: (17, 4, 1, 7) -/
#guard_msgs in
#eval runSuite

/-- The graphs of one test, read from the suite. -/
private def pair (action result : String) : IO (Graph × Graph) := do
  match ← graphOf action, ← graphOf result with
  | .ok g, .ok q => return (g, q)
  | _, _ => throw <| IO.userError s!"{action} or {result} does not parse"

-- @tg: verifies:: [[openspec:rdf-semantics#RDF 1.2 semantics conformance#Triple terms are not asserted]] {level: e2e}
-- `triple-term-not-asserted`: not derived here; `Tests/Semantics/TripleTerms.lean` proves the
-- non-entailment by a countermodel of the same shape.
/-- info: false -/
#guard_msgs in
#eval do
  let (g, q) ← pair "test002a.ttl" "test002pgr.ttl"
  return certified RDFS.simpleRules g q

-- @tg: verifies:: [[openspec:rdf-semantics#RDF 1.2 semantics conformance#Propositions are certified]] {level: e2e}
/-- info: (true, true) -/
#guard_msgs in
#eval do
  let (g1, q1) ← pair "test001a.ttl" "triple-terms-propositions.ttl"
  let (g2, q2) ← pair "reifies-rangea.ttl" "reifies-ranger.ttl"
  return (certified RDFS.rdfsRules g1 q1, certified RDFS.rdfsRules g2 q2)

-- @tg: verifies:: [[openspec:rdf-semantics#RDF 1.2 semantics conformance#Literals in triple terms are transparent]] {level: e2e}
-- `opaque-literal`: `"042"^^xsd:integer` and `"42"^^xsd:integer` inside a triple term have the
-- same value; certified over `{xsd:integer}` only, not over the base datatypes.
/-- info: (true, false) -/
#guard_msgs in
#eval do
  let (g, q) ← pair "non-canonical-literal.ttl" "canonical-literal.ttl"
  return (certifiedOver [.integer] RDFS.simpleRules g q, certified RDFS.simpleRules g q)

-- @tg: verifies:: [[openspec:rdf-semantics#RDF 1.2 semantics conformance#A malformed literal is inconsistent]] {level: e2e}
-- `malformed-literal`: the clash certificate uses `d-clash-o` and is accepted under
-- `rdfRulesOver [integer]`; without `xsd:integer` no clash rule applies.
/-- info: (some "d-clash-o", true, false) -/
#guard_msgs in
#eval do
  let g ← IO.ofExcept ((Turtle.parse (← IO.FS.readFile (dir / "malformed-literal.ttl"))
    (base ++ "malformed-literal.ttl")).mapError toString)
  let rules := RDFS.rdfRulesOver [.integer]
  let some (c : Certificate) ← IO.ofExcept (saturate rules g >>= (clashCertificate · (dClashRulesOver [.integer])))
    | throw (IO.userError "no clash found")
  return (c.clash.map (fun (k : ClashRef) => k.rule), (checkClash rules (dClashRulesOver [.integer]) g c).toBool,
    inconsistent RDFS.rdfRules (dClashRulesOver []) g)

-- @tg: verifies:: [[openspec:rdf-semantics#RDF 1.2 semantics conformance#Only the rdf:JSON tests are skipped]] {level: e2e}
/-- info: true -/
#guard_msgs in
#eval do
  let skip ← expectedNotRun
  let lines ← IO.FS.lines (dir / "expected-not-run.txt")
  let reasons := lines.toList.filter fun (l : String) => !l.startsWith "#" && !l.trimAscii.isEmpty
  return skip.length == 7 && skip.all (·.startsWith "json-") &&
    reasons.all fun (l : String) => (l.splitOn "simplifications#").length > 1

end LeanRDF.BridgeTests.Rdf12Semantics
