import LeanRDF

/-! Scenarios of `certificates`: a hand-written certificate, its JSON form, the propositions the
checker yields, rejection of tampered certificates, and the CertifyingDatalog export. -/

namespace LeanRDF.Tests.CertChecks

open Vocab LeanRDF.Cert RDFS

private def ex (n : String) : Term := .iri ⟨"http://example.org/" ++ n⟩
private def T (s p o : Term) : Triple := ⟨s, p, o⟩
private def sc : Term := .iri rdfs.subClassOf
private def ty : Term := .iri rdf.type

private def gl : List Triple := [T (ex "A") sc (ex "B"), T (ex "B") sc (ex "C"), T (ex "x") ty (ex "A")]
private def g : Graph := Graph.ofList gl

/-- `ex:x rdf:type ex:C` by rdfs11 then rdfs9. -/
private def cert : Certificate :=
  { nodes := [ ⟨0, T (ex "A") sc (ex "B"), "fact", []⟩, ⟨1, T (ex "B") sc (ex "C"), "fact", []⟩,
               ⟨2, T (ex "x") ty (ex "A"), "fact", []⟩,
               ⟨3, T (ex "A") sc (ex "C"), "rdfs11", [0, 1]⟩,
               ⟨4, T (ex "x") ty (ex "C"), "rdfs9", [3, 2]⟩ ]
    goals := [4] }

-- @tg: verifies:: [[openspec:certificates#Checker#A valid certificate is accepted]] {level: unit}
#guard (check rdfsRules g cert).toOption == some (T (ex "x") ty (ex "C"))

-- @tg: verifies:: [[openspec:certificates#Checker soundness#An accepted certificate gives Derives]] {level: unit}
-- @tg: implements:: [[openspec:kernel-check#Kernel proofs in tests]]
-- @tg: verifies:: [[openspec:kernel-check#Kernel proofs in tests]] {level: unit}
theorem x_type_C : Derives rdfsRules g (T (ex "x") ty (ex "C")) :=
  checkK_sound (gl := gl) (c := cert) (by decide +kernel)

/-- The query `_:who rdf:type ex:C`, answered with `_:who ↦ ex:x`. -/
private def ql : List Triple := [T (.bnode ⟨"who"⟩) ty (ex "C")]
private def q : Graph := Graph.ofList ql
private def qcert : Certificate := { cert with mapping := [(⟨"who"⟩, ex "x")] }

-- @tg: verifies:: [[openspec:certificates#Checker soundness#An accepted query certificate gives RDFS entailment]] {level: unit}
-- @tg: verifies:: [[openspec:kernel-check#Kernel checker soundness#A kernel proof of RDFS entailment]] {level: unit}
theorem g_entails_q : g.RDFSEntails q := checkQueryK_sound (gl := gl) (ql := ql) (c := qcert) (by decide +kernel)

/-- info: 'LeanRDF.Tests.CertChecks.g_entails_q' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms g_entails_q

-- @tg: verifies:: [[openspec:certificates#Certificate format#JSON round-trips]] {level: unit}
#guard (Certificate.parse qcert.render).toOption == some qcert

/- The mapping is read through a hash map that keeps the first value of a blank node, as
`Certificate.mu` does: a later entry for `_:who` is ignored. -/
#guard checkQueryB rdfsRules g q { qcert with mapping := qcert.mapping ++ [(⟨"who"⟩, ex "A")] }
#guard !checkQueryB rdfsRules g q { qcert with mapping := [(⟨"who"⟩, ex "A")] ++ qcert.mapping }
#guard [⟨"who"⟩, ⟨"other"⟩].all fun b =>
  let c : Certificate := { qcert with mapping := [(⟨"who"⟩, ex "x"), (⟨"who"⟩, ex "A")] }
  c.muFast b == c.mu b

/-- A nested triple term with a directional literal, typed by rdfs3 through a range. -/
private def tt : Term :=
  .triple (ex "b") (ex "q") (.triple (ex "c") (ex "r") (.lit (.dirLang "x" "en" .rtl)))
private def g12 : Graph := Graph.ofList [T (ex "p") (.iri rdfs.range) (ex "C"), T (ex "a") (ex "p") tt]
private def cert12 : Certificate :=
  { nodes := [ ⟨0, T (ex "p") (.iri rdfs.range) (ex "C"), "fact", []⟩, ⟨1, T (ex "a") (ex "p") tt, "fact", []⟩,
               ⟨2, T tt ty (ex "C"), "rdfs3", [0, 1]⟩ ]
    goals := [2]
    mapping := [(⟨"t"⟩, tt)] }

-- @tg: verifies:: [[openspec:certificates#Certificate format#RDF 1.2 terms in certificates]] {level: unit}
#guard
  match Certificate.parse cert12.render with
  | .ok c => c == cert12 && (check rdfsRules g12 c).toOption == (check rdfsRules g12 cert12).toOption &&
      (check rdfsRules g12 c).toOption == some (T tt ty (ex "C"))
  | .error _ => false

/- Literal subjects (generalized triples) survive the JSON form. -/
#guard
  let c : Certificate := { nodes := [⟨0, T (.lit (.lang "v" "en")) ty (ex "R"), "fact", []⟩], goals := [0] }
  (Certificate.parse c.render).toOption == some c

private def tamper (f : List Node → List Node) : Certificate := { cert with nodes := f cert.nodes }
private def rejects (c : Certificate) : Bool := (check rdfsRules g c).toOption.isNone

-- @tg: verifies:: [[openspec:certificates#Checker#Tampered certificates are rejected]] {level: unit}
#guard rejects (tamper (·.map fun n => if n.id == 4 then { n with rule := "rdfs99" } else n))
#guard rejects (tamper (·.map fun n => if n.id == 3 then { n with premises := [0, 4] } else n))
#guard rejects (tamper (·.map fun n => if n.id == 4 then { n with conclusion := T (ex "x") ty (ex "B") } else n))
#guard rejects (tamper (·.map fun n => if n.id == 2 then { n with conclusion := T (ex "y") ty (ex "A") } else n))
#guard rejects (tamper (·.map fun n => if n.id == 4 then { n with premises := [2, 3] } else n))
#guard rejects (tamper (·.map fun n => if n.id == 1 then { n with id := 7 } else n))
#guard rejects (tamper (·.map fun n => if n.id == 3 then { n with premises := [0] } else n))
#guard (checkQuery rdfsRules g (Graph.ofList [T (ex "x") ty (ex "D")]) cert).toOption.isNone

-- @tg: verifies:: [[openspec:certificates#CertifyingDatalog export#Export has the GraphProblemInput shape]] {level: unit}
#guard
  let j := toDatalog rdfsRules g cert
  match (j.getObjValD "graph").getObjValD "edges", j.getObjValD "program" with
  | .arr edges, .arr prog => edges.size == 5 && prog.size == rdfsRules.length + 3 &&
      ((edges[4]!.getObjValD "predecessors").getArr?.toOption.map (·.size)) == some 2 &&
      ((prog[0]!.getObjValD "head").getObjValD "symbol") == .str "triple" &&
      -- the three facts hang from `graph()`, so a fake fact matches no rule
      (prog.toList.drop rdfsRules.length).all (·.getObjValD "body" == .arr #[datalogAnchor]) &&
      (edges[0]!.getObjValD "predecessors") == .arr #[datalogAnchor]
  | _, _ => false

/-- The program and the edges of an export, as lists. -/
private def parts (j : Lean.Json) : List Lean.Json × List Lean.Json :=
  match j.getObjValD "program", (j.getObjValD "graph").getObjValD "edges" with
  | .arr p, .arr e => (p.toList, e.toList)
  | _, _ => ([], [])

private def atomJ (sym : String) (cs : List String) : Lean.Json :=
  Lean.Json.mkObj [("symbol", .str sym),
    ("terms", .arr (cs.map fun c => Lean.Json.mkObj [("constant", .str c)]).toArray)]

private def isFact (a : Lean.Json) (r : Lean.Json) : Bool :=
  r.getObjValD "head" == a && r.getObjValD "body" == .arr #[]

private def tt3 : Term := .triple (ex "a") (ex "p") (ex "b")
private def gP : Graph := Graph.ofList [T (ex "r") (.iri rdf.reifies) tt3]
private def certP : Certificate :=
  { nodes := [⟨0, T (ex "r") (.iri rdf.reifies) tt3, "fact", []⟩,
              ⟨1, T tt3 ty (.iri rdfs.Proposition), "Grdfs14-o", [0]⟩]
    goals := [1] }

-- @tg: verifies:: [[openspec:certificates#CertifyingDatalog export#Proposition rules are exported]] {level: unit}
#guard
  let (prog, edges) := parts (toDatalog rdfsRules gP certP)
  let rule := (ruleDatalog? grdfs14O).getD .null
  let ttFact := atomJ "tt" [tt3.toNTriples, "<http://example.org/a>", "<http://example.org/p>",
    "<http://example.org/b>"]
  let hasTT (r : Lean.Json) : Bool := match r.getObjValD "body" with
    | .arr b => b.any (·.getObjValD "symbol" == .str "tt")
    | _ => false
  prog.contains rule && hasTT rule && prog.any (isFact ttFact) &&
    edges.any fun e => e.getObjValD "vertex" == atomJ "triple" [tt3.toNTriples, ty.toNTriples,
      (Term.iri rdfs.Proposition).toNTriples] &&
      match e.getObjValD "predecessors" with
      | .arr ps => ps.contains ttFact
      | _ => false

private def strX : Term := .lit (.typed "x" xsd.string)
private def gS : Graph := Graph.ofList [T (ex "s") (ex "p") strX]
private def certS : Certificate :=
  { nodes := [⟨0, T (ex "s") (ex "p") strX, "fact", []⟩,
              ⟨1, T strX ty (.iri xsd.string), "GrdfD1-string", [0]⟩]
    goals := [1] }

-- @tg: verifies:: [[openspec:certificates#CertifyingDatalog export#A guard is exported as a fact]] {level: unit}
#guard
  let (prog, edges) := parts (toDatalog rdfsRules gS certS)
  -- `"x"^^xsd:string` is written `"x"` in N-Triples
  let fact := atomJ "stringLiteral" [strX.toNTriples]
  let rule := (rdfsRules.find? (·.name == "GrdfD1-string")).bind ruleDatalog? |>.getD .null
  let hasGuard := match rule.getObjValD "body" with
    | .arr b => b.any (·.getObjValD "symbol" == .str "stringLiteral")
    | _ => false
  (check rdfsRules gS certS).toOption.isSome && prog.contains rule && hasGuard &&
    prog.any (isFact fact) &&
    edges.any fun e => match e.getObjValD "predecessors" with
      | .arr ps => ps.contains fact
      | _ => false

-- @tg: verifies:: [[openspec:certificates#CertifyingDatalog export#No rule is left out]] {level: unit}
#guard rdfsRules.all (·.datalogExportable) &&
  (parts (toDatalog rdfsRules (Graph.ofList []) { nodes := [], goals := [] })).1.length == rdfsRules.length

end LeanRDF.Tests.CertChecks
