import LeanRDFElpi

/-! The rules over recognized datatypes in the Elpi bridge: the `valueIn` guard is a lookup in
flags computed when a literal is interned (`rdf.is-val`), and the saturation of the rule lists
over `ds` derives what the checker accepts. -/

namespace LeanRDF.BridgeTests.Datatypes

open LeanRDF Bridge Cert Xsd

private def expect (cond : Bool) (msg : String) : IO Unit := unless cond do throw (IO.userError msg)
private def ex (n : String) : Term := .iri ⟨"http://example.org/" ++ n⟩
private def T (s p o : Term) : Triple := ⟨s, p, o⟩
private def typed (lex : String) (d : DType) : Term := .lit (.typed lex d.iri)
private def ty : Term := .iri Vocab.rdf.type

-- @tg: verifies:: [[openspec:rdfs-entailment#Datatype rules over recognized datatypes#An integer literal is typed]] {level: integration}
#eval show IO Unit from do
  let g := Graph.ofList [T (ex "a") (ex "age") (typed "42" .integer), T (ex "a") (ex "bad") (typed "x" .integer),
    T (typed "7" .integer) (ex "p") (ex "b")]
  let rules := RDFS.rdfRulesOver [.integer, .decimal]
  let c ← IO.ofExcept (saturate rules g)
  for t in [T (typed "42" .integer) ty (.iri DType.integer.iri), T (typed "42" .integer) ty (.iri DType.decimal.iri),
            T (typed "7" .integer) ty (.iri DType.integer.iri)] do
    expect (c.idOf? t).isSome s!"not derived: {repr t}"
  -- an ill-typed literal is not typed
  expect (c.idOf? (T (typed "x" .integer) ty (.iri DType.integer.iri))).isNone "an ill-typed literal is typed"
  let q := Graph.ofList [T (typed "42" .integer) ty (.iri DType.decimal.iri)]
  let cert ← IO.ofExcept (certify c q)
  expect (checkQueryOver [.integer, .decimal] rules g q cert).toBool "the checker rejects the certificate"

-- @tg: verifies:: [[openspec:rdfs-entailment#Datatype typing in every position#A literal inside a triple term is typed under RDFS over D₀]] {level: integration}
#eval show IO Unit from do
  let lit : Term := .lit (.lang "x" "en")
  let g := Graph.ofList [T (ex "r") (.iri Vocab.rdf.reifies) (.triple (ex "a") (ex "p") lit)]
  let q := Graph.ofList [T lit ty (.iri Vocab.rdf.langString)]
  let cert ← IO.ofExcept (entailmentCertificate g q (rules := RDFS.rdfsRulesOver []))
  expect (cert.nodes.any (·.rule == "GrdfD1-langString-in-o")) "GrdfD1-langString-in-o not used"
  expect (checkQueryOver [] (RDFS.rdfsRulesOver []) g q cert).toBool "the checker rejects the certificate"
  -- the default regime keeps the position simplification
  expect (entailmentCertificate g q (rules := RDFS.rdfsRules)).toOption.isNone "derived under rdfsRules"

end LeanRDF.BridgeTests.Datatypes
