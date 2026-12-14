import LeanRDF

/-! Robustness of the N-Triples parser: the triple-term nesting limit, positions in non-ASCII
input, and the character classes rewritten for speed, checked against their definitions. -/

namespace LeanRDF.Tests.NTriplesRobust

open NTriples

/-- A data triple whose object is a triple term nested `n` deep. -/
private def nested (n : Nat) : String := Id.run do
  let mut t := "<http://e/o>"
  for _ in [0:n] do
    t := "<<( <http://e/s> <http://e/p> " ++ t ++ " )>>"
  return "<http://e/s> <http://e/p> " ++ t ++ " .\n"

private def errorOf {α : Type} : Except ParseError α → Option ParseError
  | .error e => some e
  | .ok _ => none

-- the default limit admits 1024 levels and refuses 1025, with a positioned message
#guard (parseTriples (nested defaultMaxTermDepth)).toOption.map (·.size) == some 1
#guard (errorOf (parseTriples (nested (defaultMaxTermDepth + 1)))).map (·.msg) ==
  some s!"triple term nested deeper than {defaultMaxTermDepth}"
#guard (errorOf (parseTriples (nested (defaultMaxTermDepth + 1)))).map (·.line) == some 1
-- the limit is a parameter, and applies to N-Quads and to single terms
#guard (parseTriples (nested 2) (maxDepth := 2)).toOption.isSome
#guard (errorOf (parseTriples (nested 3) (maxDepth := 2))).map (·.msg) ==
  some "triple term nested deeper than 2"
#guard (errorOf (parseQuads (nested 3) (maxDepth := 2))).map (·.msg) ==
  some "triple term nested deeper than 2"
#guard (errorOf (parseTerm
  "<<( <<( <http://e/s> <http://e/p> <http://e/o> )>> <http://e/p> <http://e/o> )>>"
  (maxDepth := 1))).map (·.msg) == some "triple term nested deeper than 1"
-- a refused document fails fast: one triple 100,000 deep
#guard (errorOf (parseTriples (nested 100000))).isSome

-- positions count characters, not bytes, in non-ASCII input
#guard (errorOf (parseTriples "<http://e/s> <http://e/p> \"été\" <x> .")).map
  (fun e => (e.line, e.col)) == some (1, 33)
#guard (errorOf (parseTriples "<http://e/é> <http://e/p> \"x\" .\n<http://e/s> <http://e/p> \"x\"")).map
  (fun e => (e.line, e.col)) == some (2, 30)
-- non-ASCII terms parse to the same strings
#guard (parseTriples "<http://e/é> <http://e/p> \"日本\"@ja .").toOption.map (·.toList) ==
  some [⟨.iri ⟨"http://e/é"⟩, .iri ⟨"http://e/p"⟩, .lit (.lang "日本" "ja")⟩]
-- escapes after a plain run, and a blank-node label with trailing dots
#guard (parseTriples "<http://e/a\\u0062c> <http://e/p> \"x\\ty\" .").toOption.map (·.toList) ==
  some [⟨.iri ⟨"http://e/abc"⟩, .iri ⟨"http://e/p"⟩, .lit (.str "x\ty")⟩]
#guard (parseTriples "_:b.1 <http://e/p> _:c.").toOption.map (·.toList) ==
  some [⟨.bnode ⟨"b.1"⟩, .iri ⟨"http://e/p"⟩, .bnode ⟨"c"⟩⟩]

/-! The character classes against their original definitions. -/

private def isAbsoluteIRIRef (s : String) : Bool :=
  match s.toList with
  | c :: rest =>
    c.isAlpha &&
      match rest.dropWhile (fun d => d.isAlphanum || d == '+' || d == '-' || d == '.') with
      | ':' :: _ => true
      | _ => false
  | [] => false

private def iriForbiddenRef (c : Char) : Bool :=
  c.toNat ≤ 0x20 || "<>\"{}|^`\\".toList.contains c

#guard ["", ":", "a", "a:", "a:b", "1a:b", "ab+-.9:x", "a b:c", "é:x", "aé:x", "http://e/x",
  "urn:x", "a/b:c", "a.b", "-a:b", "A:"].all fun s => isAbsoluteIRI s == isAbsoluteIRIRef s
#guard (List.range 0x300).all fun n =>
  iriForbidden (Char.ofNat n) == iriForbiddenRef (Char.ofNat n)

/-! ## Lexical checks -/

private def msgOf {α : Type} (r : Except ParseError α) : String :=
  match r with
  | .error e => e.msg
  | .ok _ => ""

-- @tg: verifies:: [[openspec:ntriples#Lexical checks in N-Triples and N-Quads#A lone singleton in a tag is rejected]] {level: unit}
#guard msgOf (parseTriples "<http://example/s> <http://example/p> \"x\"@en-a-b .") ==
  "language tag 'en-a-b' is not well-formed (BCP 47)"
#guard msgOf (parseQuads "<http://example/s> <http://example/p> \"x\"@en-a-b <http://example/g> .") ==
  "language tag 'en-a-b' is not well-formed (BCP 47)"
-- a well-formed tag with a direction still parses
#guard (parseTriples "<http://example/s> <http://example/p> \"x\"@en-US--ltr .").toOption.isSome

-- @tg: verifies:: [[openspec:ntriples#Lexical checks in N-Triples and N-Quads#A malformed percent escape is rejected]] {level: unit}
#guard msgOf (parseTriples "<http://example/%zz> <http://example/p> <http://example/o> .") ==
  "IRI <http://example/%zz> is not an RFC 3987 IRI: invalid path"
#guard msgOf (parseQuads "<http://example/s> <http://example/p> <http://example/o> <http://example/%zz> .") ==
  "IRI <http://example/%zz> is not an RFC 3987 IRI: invalid path"

-- @tg: verifies:: [[openspec:ntriples#Lexical checks in N-Triples and N-Quads#The serializer refuses a malformed tag]] {level: unit}
#guard (match (Graph.ofList [⟨.iri ⟨"http://example/s"⟩, .iri ⟨"http://example/p"⟩,
    .lit (.lang "x" "en-a-b")⟩]).toNTriples with
  | .error e => e
  | .ok _ => "") == "language tag 'en-a-b' is invalid"
#guard (match (Graph.ofList [⟨.iri ⟨"http://example/%zz"⟩, .iri ⟨"http://example/p"⟩,
    .iri ⟨"http://example/o"⟩⟩]).toNTriples with
  | .error e => e
  | .ok _ => "") == "IRI <http://example/%zz> cannot be written"

end LeanRDF.Tests.NTriplesRobust
