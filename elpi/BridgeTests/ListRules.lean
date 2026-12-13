import LeanRDFElpi

/-! Scenarios of `elpi-bridge#Expanded rule lists`: Elpi saturates with the list rules expanded
in Lean for the input graph, and finds list clashes. -/

namespace LeanRDF.BridgeTests.ListRules

open LeanRDF Bridge Vocab Cert

private def expect (cond : Bool) (msg : String) : IO Unit := unless cond do throw (IO.userError msg)
private def contains (s sub : String) : Bool := (s.splitOn sub).length > 1
private def ex (n : String) : Term := .iri ⟨"http://example.org/" ++ n⟩
private def o (i : IRI) : Term := .iri i
private def T (s p o : Term) : Triple := ⟨s, p, o⟩
private def dir : System.FilePath := "BridgeTests/data/lists"

/-- The list `nodes` with members `es`, node by node. -/
private def listTriples : List Term → List Term → List Triple
  | n :: ns, e :: es => T n (o rdf.first) e :: T n (o rdf.rest) (ns.head?.getD (o rdf.nil)) ::
      listTriples ns es
  | _, _ => []

/-- `ex:Pet owl:unionOf (ex:Cat ex:Dog ex:Fish) . ex:tom a ex:Fish .` -/
private def pets : Graph := Graph.ofList
  ([T (ex "Pet") (o Owl.unionOf) (ex "u1")] ++
    listTriples [ex "u1", ex "u2", ex "u3"] [ex "Cat", ex "Dog", ex "Fish"] ++
    [T (ex "tom") (o rdf.type) (ex "Fish")])

-- @tg: verifies:: [[openspec:elpi-bridge#Expanded rule lists#A union derives in Elpi]] {level: integration}
#eval show IO Unit from do
  let rules := Owl.owlRulesFor pets
  let c ← IO.ofExcept (saturate rules pets)
  let some e := c.find? (T (ex "tom") (o rdf.type) (ex "Pet"))
    | throw (IO.userError "tom a Pet is not derived")
  expect (e.rule == "cls-uni-3-3") s!"derived by {e.rule}"
  let nodes := c.toList.zipIdx.map fun (e, i) =>
    { id := i, conclusion := e.conclusion, rule := e.rule,
      premises := e.premises.filterMap fun p => c.idOf? p : Node }
  expect c.wellOrdered "the closure is not well-ordered"
  expect ((checkCert rules pets { nodes, goals := [] }).toOption.map (·.size) == some c.size)
    "the checker rejects an entry of the closure"
  -- under the static rules alone it is not derived
  let c0 ← IO.ofExcept (saturate Owl.owlRules pets)
  expect (c0.find? (T (ex "tom") (o rdf.type) (ex "Pet"))).isNone "derived without list rules"

/-- Lists of lengths 1 to 6 under every list-taking property. -/
private def templateGraph : Graph :=
  let mk (p : IRI) (tag : String) (n : Nat) : List Triple :=
    let ns := (List.range n).map fun i => ex (tag ++ toString n ++ "n" ++ toString i)
    let ms := (List.range n).map fun i => ex (tag ++ toString n ++ "m" ++ toString i)
    T (ex (tag ++ toString n)) (o p) (ns.head?.getD (o rdf.nil)) :: listTriples ns ms
  Graph.ofList (([1, 2, 3, 4, 5, 6].zip [Owl.propertyChainAxiom, Owl.hasKey, Owl.intersectionOf,
    Owl.unionOf, Owl.oneOf, Owl.members]).flatMap fun (n, p) => mk p "t" n ++ mk Owl.distinctMembers "d" n)

-- @tg: verifies:: [[openspec:elpi-bridge#Expanded rule lists#Generated clauses load]] {level: integration}
#eval show IO Unit from do
  let g := templateGraph
  let e ← IO.ofExcept (program (Owl.owlELRulesFor g))
  let inst := Owl.listRules g ++ Owl.elListRules g
  expect (inst.length > 0) "no instance"
  for r in inst do
    let k := (e.clauses.filter (·.name == r.name)).size
    expect (k == r.body.length) s!"{r.name}: {k} clauses for {r.body.length} premises"
  let _ ← IO.ofExcept (saturateWith e g)

-- @tg: verifies:: [[openspec:elpi-bridge#Expanded rule lists#A list clash is found]] {level: e2e}
#eval show IO Unit from do
  IO.FS.createDirAll ".lake"
  let out : System.FilePath := ".lake/different-clash.json"
  let (code, text) ← Demo.run { data := dir / "different.nt", query := dir / "query-fish.nt",
                                profile := .owl, certOut := some out }
  expect (code == 4 && contains text "eq-diff2-2-1-2" && contains text "checkClash_sound_owlFor")
    s!"exit {code}\n{text}"
  let g ← IO.ofExcept ((NTriples.parse (← IO.FS.readFile (dir / "different.nt"))).mapError toString)
  let c ← IO.ofExcept (Certificate.parse (← IO.FS.readFile out))
  let some env := c.envelope | throw (IO.userError "no envelope")
  -- what `leanrdf-check --rules owl` runs: the envelope against `Regime.digest .owl`
  -- (`= Owl.owlRulesDigest`, `Regime.digest_owl`), then `checkClash` over the expanded lists
  expect (env.verifyDigest g (Graph.ofList []) Owl.owlRulesDigest "owl").toBool "envelope rejected"
  expect (checkClash (Owl.owlRulesFor g) (Owl.owlClashRulesFor g) g c).toBool "clash rejected"

end LeanRDF.BridgeTests.ListRules
