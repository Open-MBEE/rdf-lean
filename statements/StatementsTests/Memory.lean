import LeanRDFStatements

/-! Scenarios of `certified-memory`: citations, the view-relative check, memory soundness, strict
citations and retraction impact, over a small memory with a correction (the store of
`examples/certified-memory`), and a recorded tiramemsu export. The exhaustive impact test is in
`StatementsTestsMain`. -/

namespace LeanRDF.Statements.Tests.Memory

open Cert Vocab

private def ex (n : String) : IRI := ⟨"http://example.org/" ++ n⟩
private def T (n : String) : Node := .term (.iri (ex n))
private def km (n : Nat) : Node := .term (intLit n)

private def rec (e : Nat) (s : Node) (p : IRI) (o : Node) (tx : Nat) (ret : Option Nat := none) :
    Record :=
  { eid := e, s, p, o, txAdded := tx, txRetracted := ret }

private def sg! (rs : List Record) : StatementGraph := (StatementGraph.ofList? rs).toOption.getD .empty

/-- The memory: who is staff, a route, and a distance corrected from 665 to 655 km in
transaction 6, with a source on the correction. -/
private def r1 : Record := rec 1 (T "memberOf") rdfs.domain (T "Person") 1
private def r2 : Record := rec 2 (T "FRA") (ex "route") (T "LHR") 2
private def r3 : Record := rec 3 (T "ada") (ex "memberOf") (T "staff") 3
private def r4 : Record := rec 4 (T "dist") (ex "km") (km 665) 4 (some 6)
private def r5 : Record := rec 5 (T "bob") (ex "memberOf") (T "staff") 5
private def r6 : Record := rec 6 (.eid 7) (ex "source") (T "airlineDB") 6
private def r7 : Record := rec 7 (T "dist") (ex "km") (km 655) 6
private def store : StatementGraph := sg! [r1, r2, r3, r4, r5, r6, r7]
/-- The three-record store of the soundness scenario. -/
private def store3 : StatementGraph := sg! [r1, r2, r3]

private def now : View := {}
private def asOf (t : Nat) : View := { tx := .asOf t }

private def fact (i : Nat) (t : Triple) : Cert.Node := { id := i, conclusion := t, rule := "fact", premises := [] }
private def typeOf (who : String) : Triple := ⟨.iri (ex who), .iri rdf.type, .iri (ex "Person")⟩

/-- `ex:who rdf:type ex:Person` by rdfs2, from the membership (node 0, citing `e`) and the domain
of `ex:memberOf` (node 1, citing eid 1). -/
private def personCert (r : Record) : MemCert :=
  { cert := { nodes := [fact 0 r.base, fact 1 r1.base,
                        { id := 2, conclusion := typeOf (match r.s with | .term (.iri i) => (i.val.drop 19).toString | _ => ""),
                          rule := "rdfs2", premises := [1, 0] }],
              goals := [2] }
    citations := [⟨0, r.eid⟩, ⟨1, 1⟩] }

private def adaPerson : MemCert := personCert r3
private def bobPerson : MemCert := personCert r5
private def qAda : Graph := Graph.ofList [typeOf "ada"]
private def qBob : Graph := Graph.ofList [typeOf "bob"]

/-- The distance as it was: node 0 is the base triple of record 4. -/
private def dist665 : MemCert :=
  { cert := { nodes := [fact 0 r4.base], goals := [0] }, citations := [⟨0, 4⟩] }
/-- The claim that was made: record 4's reifying triple, exported in every view. -/
private def claim665 : MemCert := { cert := { nodes := [fact 0 r4.reifying], goals := [0] } }

private def err (r : Except String Unit) : String := match r with | .error e => e | .ok () => ""

/-! ## Citations -/

-- @tg: verifies:: [[openspec:certified-memory#Citations#A citation of a live record is accepted]] {level: unit}
#guard r3.base == ⟨.iri (ex "ada"), .iri (ex "memberOf"), .iri (ex "staff")⟩ &&
  (checkCitation store now adaPerson.cert ⟨0, 3⟩).toBool

-- @tg: verifies:: [[openspec:certified-memory#Citations#Bad citations are rejected]] {level: unit}
#guard err (checkMem RDFS.rdfsRules store now qAda { adaPerson with citations := [⟨0, 9⟩] }) ==
    "citation [0, 9]: eid 9 is not in the store" &&
  err (checkMem RDFS.rdfsRules store now (Graph.ofList [r4.base]) dist665) ==
    "citation [0, 4]: eid 4 is not live in the view" &&
  err (checkMem RDFS.rdfsRules store now qAda { adaPerson with citations := [⟨2, 3⟩] }) ==
    "citation [2, 3]: node 2 is derived (rdfs2), not a fact" &&
  err (checkMem RDFS.rdfsRules store now qAda { adaPerson with citations := [⟨1, 3⟩] }) ==
    "citation [1, 3]: node 1 is not the base triple of eid 3"

/-! ## The view-relative check -/

-- @tg: verifies:: [[openspec:certified-memory#View-relative check#A certificate holds now but not as of an earlier transaction]] {level: unit}
#guard checkMemB RDFS.rdfsRules store now qBob bobPerson &&
  err (checkMem RDFS.rdfsRules store (asOf 4) qBob bobPerson) ==
    "citation [0, 5]: eid 5 is not live in the view"

/-! ## Memory soundness -/

-- @tg: verifies:: [[openspec:certified-memory#Memory soundness#An accepted memory check gives entailment of the view]] {level: unit}
theorem ada_person : (store3.toRDF {}).RDFSEntails qAda :=
  -- native: hash-index
  checkMem_sound (mc := adaPerson) (checkMemB_ok (by native_decide))

-- @tg: verifies:: [[openspec:certified-memory#Memory soundness#Memory theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Statements.checkMem_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkMem_sound

/-- info: 'LeanRDF.Statements.checkMem_cites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkMem_cites

/-- info: 'LeanRDF.Statements.checkMemRDF_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checkMemRDF_sound

/-- info: 'LeanRDF.Statements.unimpacted_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unimpacted_checks

/-- info: 'LeanRDF.Statements.impacted_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms impacted_rejected

/-- info: 'LeanRDF.Statements.isStrict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms isStrict_iff

/-! ## Strict citations -/

-- @tg: verifies:: [[openspec:certified-memory#Strict citations#An uncited base triple is not strict]] {level: unit}
#guard isStrict store (asOf 5) adaPerson && isStrict store now claim665 &&
  !isStrict store (asOf 5) { adaPerson with citations := [⟨1, 1⟩] } &&
  checkMemB RDFS.rdfsRules store (asOf 5) qAda { adaPerson with citations := [⟨1, 1⟩] }

/-! ## Retraction impact -/

-- @tg: verifies:: [[openspec:certified-memory#Retraction impact#A correction impacts exactly the certificates that cite it]] {level: unit}
#guard
  let cs := [adaPerson, dist665, claim665]
  let qs := [qAda, Graph.ofList [r4.base], Graph.ofList [r4.reifying]]
  (cs.zip qs).all (fun (c, q) => checkMemB RDFS.rdfsRules store (asOf 5) q c && isStrict store (asOf 5) c) &&
  (impact store (asOf 5) now cs).map (·.citations) == [[⟨0, 4⟩]] &&
  checkMemB RDFS.rdfsRules store now qAda adaPerson &&
  checkMemB RDFS.rdfsRules store now (Graph.ofList [r4.reifying]) claim665 &&
  !checkMemB RDFS.rdfsRules store now (Graph.ofList [r4.base]) dist665

/-! ## A recorded tiramemsu export -/

private def tmDir : System.FilePath := "StatementsTests/data/tm"

/-- `correction.now.nt`, written by `tm export --format sg-nt12`: decode it in `now`, then check a
certificate citing record 1 (the route) and record 4 (the corrected distance, 655). `"ok"`, or
the failure. -/
def runTmMemory : IO String := do
  let g ← match NTriples.parse (← IO.FS.readFile (tmDir / "correction.now.nt")) with
    | .ok g => pure g
    | .error e => return s!"does not parse: {e}"
  let .ok sg := decode {} g | return "does not decode"
  let some e1 := sg.find? 1 | return "no eid 1"
  let some e4 := sg.find? 4 | return "no eid 4"
  let mc : MemCert := { cert := { nodes := [fact 0 e1.base, fact 1 e4.base], goals := [0, 1] }
                        citations := [⟨0, 1⟩, ⟨1, 4⟩] }
  let q := Graph.ofList [e1.base, e4.base]
  -- the cited distance is the corrected one
  unless e4.base.o == intLit 655 do return "eid 4 is not the 655 km distance"
  match checkMem RDFS.rdfsRules sg {} q mc with
  | .ok () =>
    -- and the facts are triples of the file's graph itself
    if q.toList.all (· ∈ g) then return "ok" else return "a cited fact is not in the file"
  | .error e => return e

-- @tg: verifies:: [[openspec:certified-memory#Checks on exported files#A recorded tiramemsu export is a certified memory]] {level: integration}
/-- info: "ok" -/
#guard_msgs in
#eval runTmMemory

/-- What the accepted check above stands for: the file's graph entails the query. -/
example {g q : Graph} {sg : StatementGraph} {mc : MemCert} (hd : decode {} g = .ok sg)
    (h : checkMem RDFS.rdfsRules sg {} q mc = .ok ()) : g.RDFSEntails q :=
  checkMemRDF_sound hd h

end LeanRDF.Statements.Tests.Memory
