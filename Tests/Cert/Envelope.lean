import LeanRDF

/-! Scenarios of `certificates#Certificate format` for version 2: the envelope round-trips,
version 1 still reads, and the checker's verdict does not depend on the envelope. -/

namespace LeanRDF.Tests.CertEnvelope

open Vocab LeanRDF.Cert RDFS

private def ex (n : String) : Term := .iri ⟨"http://example.org/" ++ n⟩
private def T (s p o : Term) : Triple := ⟨s, p, o⟩
private def sc : Term := .iri rdfs.subClassOf
private def ty : Term := .iri rdf.type

private def g : Graph :=
  Graph.ofList [T (ex "A") sc (ex "B"), T (ex "x") ty (ex "A")]
private def q : Graph := Graph.ofList [T (.bnode ⟨"who"⟩) ty (ex "B")]

private def v1 : Certificate :=
  { nodes := [ ⟨0, T (ex "A") sc (ex "B"), "fact", []⟩, ⟨1, T (ex "x") ty (ex "A"), "fact", []⟩,
               ⟨2, T (ex "x") ty (ex "B"), "rdfs9", [0, 1]⟩ ]
    goals := [2], mapping := [(⟨"who"⟩, ex "x")] }

private def env : Envelope :=
  match Envelope.build g q "rdfs" rdfsRules "rdfs" "checkQuery_sound" s!"leanrdf {release}" with
  | .ok e => e
  | .error _ => default

private def v2 : Certificate := { v1 with version := 2, envelope := some env }

-- @tg: verifies:: [[openspec:certificates#Certificate format#Version 2 round-trips]] {level: unit}
#guard (Certificate.parse v2.render).toOption == some v2
#guard (Certificate.parse v1.render).toOption == some v1
#guard ((Certificate.parse v1.render).toOption.map (·.envelope.isNone)) == some true
#guard env.graph.startsWith "sha256:" && env.query.startsWith "sha256:" && env.rules.digest.startsWith "sha256:"
#guard (Certificate.parse "{\"version\": 3, \"nodes\": [], \"goals\": []}").toOption.isNone
#guard (Certificate.parse "{\"version\": 2, \"nodes\": [], \"goals\": []}").toOption.isNone

-- @tg: verifies:: [[openspec:certificates#Certificate format#The envelope does not change the checker's verdict]] {level: unit}
private def wrong : Certificate :=
  { v1 with version := 2, envelope := some { env with graph := "sha256:00", query := "sha256:00" } }
#guard (checkQuery rdfsRules g q v1).toBool && (checkQuery rdfsRules g q wrong).toBool
#guard (env.verify g q rdfsRules "rdfs").toBool
#guard (match (wrong.envelope.getD env).verify g q rdfsRules "rdfs" with
  | .error e => e == "envelope: graph digest mismatch" | .ok _ => false)

/- The rules digest changes with any rule and with the order. -/
#guard rulesDigest rdfsRules != rulesDigest rdfsRules.reverse
#guard rulesDigest rdfsRules != rulesDigest (rdfsRules.take (rdfsRules.length - 1))
#guard rulesDigest rdfsRules == rulesDigest rdfsRules

-- @tg: verifies:: [[openspec:rdfs-entailment#Value guards#New guards have their own rendering]] {level: unit}
/- The eight guard kinds render pairwise differently, and the five base guards as before. -/
private def guardLines : List String :=
  [Guard.containerMembership "l", .stringLiteral "l", .langLiteral "l", .dirLangLiteral "l",
    .illTypedString "l", .valueIn "l" .integer, .valueIn "l" .decimal,
    .containsIllTyped [.integer] "l",
    .valueCompare .ge (.var "l") (.lit (.typed "18" Xsd.DType.integer.iri)),
    .valueCompare .gt (.var "l") (.lit (.typed "18" Xsd.DType.integer.iri)),
    .valueCompare .ge (.lit (.typed "18" Xsd.DType.integer.iri)) (.var "l"),
    .valueCompare .ge (.var "l") (.var "m")].map Guard.render
#guard guardLines.Nodup
#guard guardLines.take 5 == ["containerMembership(?l)", "stringLiteral(?l)", "langLiteral(?l)",
  "dirLangLiteral(?l)", "illTypedString(?l)"]
#guard guardLines.drop 5 == ["valueIn(?l, <http://www.w3.org/2001/XMLSchema#integer>)",
  "valueIn(?l, <http://www.w3.org/2001/XMLSchema#decimal>)",
  "containsIllTyped(<http://www.w3.org/2001/XMLSchema#integer>, ?l)",
  "valueCompare(ge, ?l, \"18\"^^<http://www.w3.org/2001/XMLSchema#integer>)",
  "valueCompare(gt, ?l, \"18\"^^<http://www.w3.org/2001/XMLSchema#integer>)",
  "valueCompare(ge, \"18\"^^<http://www.w3.org/2001/XMLSchema#integer>, ?l)",
  "valueCompare(ge, ?l, ?m)"]

-- The rules digests of the base regimes are those bound in the recorded envelopes.
#guard rulesDigest rdfsRules == "sha256:3f141744e87a45ff3f53143c7ec7108de3bd0f6393c030b72d5b1bb1c3a3e9d0"
#guard rulesDigest rdfRules == "sha256:ead120fbbb4803fc2bed88bef7e8a4f0e2cd3d31e5587ab94d8c3d78c85e57e2"

end LeanRDF.Tests.CertEnvelope
