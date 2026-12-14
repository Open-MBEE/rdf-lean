import LeanRDFElpi

/-! Comparison guards in the Elpi bridge: `valueCompare op` is a lookup in the table
`rdf.cmp-<op>`, which the saturation fills from the values of the interned literals only when a
rule of the list compares values; the checker re-decides every guard. -/

namespace LeanRDF.BridgeTests.Comparisons

open LeanRDF Bridge Cert Xsd

private def expect (cond : Bool) (msg : String) : IO Unit := unless cond do throw (IO.userError msg)
private def ex (n : String) : Term := .iri ⟨"http://example.org/" ++ n⟩
private def T (s p o : Term) : Triple := ⟨s, p, o⟩
private def typedL (lex : String) (d : DType) : Literal := .typed lex d.iri
private def typed (lex : String) (d : DType) : Term := .lit (typedL lex d)
private def ty : Term := .iri Vocab.rdf.type

private def adult : Rule :=
  { name := "ex-adult", body := [⟨.var "p", .const (ex "age"), .var "a"⟩],
    head := ⟨.var "p", .const ty, .const (ex "Adult")⟩,
    guards := [.valueCompare .ge (.var "a") (.lit (typedL "18" .integer))] }

-- the clause looks the comparison up in the table of its operator, once its variable is bound
#guard (stepClauses adult).toOption.any fun cls => cls.any fun cl => (cl.splitOn "rdf.cmp-ge V1 ").length == 2
#guard usesValueCompare adult && !(RDFS.rdfsRulesOver DType.all).any usesValueCompare

-- @tg: verifies:: [[openspec:rdfs-entailment#Value comparison guards#A domain rule with a comparison is sound]] {level: integration}
#eval show IO Unit from do
  let ds := [DType.integer, .decimal]
  let g := Graph.ofList [T (ex "bob") (ex "age") (typed "042" .integer),
    T (ex "eve") (ex "age") (typed "18.0" .decimal), T (ex "tim") (ex "age") (typed "17" .integer),
    T (ex "ann") (ex "age") (typed "x" .integer), T (ex "joe") (ex "age") (ex "old")]
  let rules := RDFS.rdfsRulesOver ds ++ [adult]
  let c ← IO.ofExcept (saturate rules (g.vnorm ds))
  for p in ["bob", "eve"] do
    expect (c.idOf? (T (ex p) ty (ex "Adult"))).isSome s!"{p} is not an adult"
  for p in ["tim", "ann", "joe"] do
    expect (c.idOf? (T (ex p) ty (ex "Adult"))).isNone s!"{p} is an adult"
  let q := Graph.ofList [T (ex "bob") ty (ex "Adult"), T (ex "eve") ty (ex "Adult")]
  let cert ← IO.ofExcept (certify c q)
  expect (checkQueryOver ds rules g q cert).toBool "the checker rejects the certificate"
  -- without a comparison rule the table stays empty
  let c' ← IO.ofExcept (saturate (RDFS.rdfsRulesOver ds) (g.vnorm ds))
  expect c'.vals.isEmpty "values filled without a comparison rule"

end LeanRDF.BridgeTests.Comparisons
