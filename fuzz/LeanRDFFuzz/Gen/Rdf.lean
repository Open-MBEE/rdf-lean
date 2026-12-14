import LeanRDFFuzz.Rng
import LeanRDFFuzz.Format

/-!
# Generators for RDF documents

Weighted grammar generators for N-Triples, N-Quads, Turtle, TriG and RDF/XML, written straight
to text. Each construct is a named production, so a run can leave it out (`--exclude`):

- terms: `iri`, `iri-unicode`, `iri-pct`, `iri-uchar`, `iri-edge`, `bnode`, `literal`, `lang`,
  `dir-lang`, `lang-edge`, `typed`, `escape`, `escape-edge`, `triple-term`;
- Turtle and TriG: `prefixed`, `pname-edge`, `base`, `version`, `numeric`, `long-string`,
  `long-string-quoted` (in a triple term or reified triple), `single-quote`, `bnode-list`,
  `collection`, `reifier`, `reifier-alone` (a reified triple with no predicate list), `annotation`, `object-list`,
  `predicate-list`, `graph-bnode`, `default-block`;
- RDF/XML: `rdfxml-typed-node`, `rdfxml-nested`, `rdfxml-parse-resource`,
  `rdfxml-collection`, `rdfxml-literal`, `rdfxml-id`, `rdfxml-li`, `rdfxml-12`, `lang-empty`
  (`xml:lang=""`);
- layout: `comment`, `crlf`, `ws`.

The generated documents follow the grammars ([[constraints#RDF 1.2 N-Triples grammar]] and its
siblings) and, outside `iri-edge` and `lang-edge`, use only IRIs that RFC 3987 accepts and
well-formed BCP 47 tags, the checks of `tighten-lexical-checks`. `iri-edge`, `lang-edge`,
`escape-edge` and `pname-edge` generate inputs on both sides of those checks on purpose.
-/

namespace LeanRDF.Fuzz.Rdf

open Gen

/-- The namespace of generated IRIs. -/
def ns : String := "http://e/"

/-- Local names: few, so that statements share terms. All are valid `PN_LOCAL`s. -/
def locals : List String := ["a", "b", "c", "s", "p", "o", "q", "x1", "y_2", "z-3", "g1", "g2"]

/-- IRIs around the RFC 3987 boundary: valid ones that are unusual, and invalid ones. -/
def edgeIris : List String :=
  ["urn:x:y", "http://[::1]/a", "http://e:8080/a?q=1#f", "http://u:pw@e/", "tag:e,2026:x",
   "http://e/a%20b", "http://e/%zz", "http://e:8x/", "1http://e/", "http://e/a%2",
   "http://[::g]/", "http://e/\uE000", "http://e/?\uE000", "http:e", "x:", "http://e/a#b#c",
   "http://e/[x]", "http://e/é?ü#ö", "HTTP://E/A", "http://192.168.0.1/x", "http://[v1.x]/",
   "mailto:a@e", "http://e/a|b", "http://e/a`b", "http://e/a\\b", "http://e/ab:c@d/"]

/-- Language tags that are well-formed by BCP 47. -/
def langTags : List String :=
  ["en", "en-US", "de-CH-1996", "zh-Hant-TW", "x-private", "sgn-BE-FR", "EN-us",
   "en-a-bbb-x-a-ccc", "i-klingon", "es-419"]

/-- Tags that BCP 47 rejects, or that sit on its boundary. -/
def edgeTags : List String :=
  ["en-", "123", "a-b", "toolongtag1", "en_US", "en-x", "abcdefghi", "en-US-x-a-b-c-d-e-f-g-h",
   "q", "e1"]

/-- Generic datatypes with lexical forms, valid and ill-typed. -/
def typedPairs : List (String × String) :=
  [("http://www.w3.org/2001/XMLSchema#integer", "1"),
   ("http://www.w3.org/2001/XMLSchema#integer", "01"),
   ("http://www.w3.org/2001/XMLSchema#integer", "-0"),
   ("http://www.w3.org/2001/XMLSchema#integer", "abc"),
   ("http://www.w3.org/2001/XMLSchema#decimal", "1.50"),
   ("http://www.w3.org/2001/XMLSchema#double", "1e3"),
   ("http://www.w3.org/2001/XMLSchema#double", "NaN"),
   ("http://www.w3.org/2001/XMLSchema#boolean", "true"),
   ("http://www.w3.org/2001/XMLSchema#boolean", "yes"),
   ("http://www.w3.org/2001/XMLSchema#string", "s"),
   ("http://www.w3.org/2001/XMLSchema#dateTime", "2026-01-01T00:00:00Z"),
   ("http://www.w3.org/1999/02/22-rdf-syntax-ns#langString", "x"),
   ("http://www.w3.org/1999/02/22-rdf-syntax-ns#dirLangString", "x"),
   ("http://e/dt", "v")]

/-- Spaces between tokens. -/
def ws : Gen String := oneOf ("space", 12, pure " ") [("ws", 2, pick ["  ", "\t", " \t "])]

/-- The end of a statement line. -/
def eol : Gen String :=
  oneOf ("newline", 12, pure "\n")
    [("crlf", 1, pure "\r\n"), ("comment", 2, pure " # a comment\n"), ("ws", 1, pure "\n\n")]

/-- The text of an absolute IRI. -/
def iriText : Gen String :=
  oneOf ("iri", 240, do return ns ++ (← pick locals))
    [("iri-unicode", 6, do return ns ++ (← pick ["é", "日本", "😀x", "a·b"])),
     ("iri-pct", 6, do return ns ++ (← pick ["%41b", "a%2Fb", "%C3%A9"])),
     ("iri-edge", 2, pick edgeIris)]

/-- An `IRIREF` token, sometimes with a `UCHAR` escape inside. -/
def iriRef (body : String) : Gen String := do
  if (← excluded "iri-uchar") || !(← chance 1 40) then return "<" ++ body ++ ">"
  if ← chance 1 4 then
    -- an escape for a character an IRIREF may not hold
    return "<" ++ body ++ (← pick ["\\u0020", "\\u003E", "\\u007B"]) ++ ">"
  return "<" ++ body.replace "e" "\\u0065" ++ ">"

/-- An IRI term in N-Triples syntax. -/
def iriNT : Gen String := do iriRef (← iriText)

/-- A blank node label. -/
def bnodeNT : Gen String := do
  return "_:" ++ (← pick ["b1", "b2", "b3", "x", "a.b", "a-b", "_c", "1a", "b1"])

/-- A piece of a string's content, raw or escaped. Never a raw quote, backslash or line end. -/
def strPiece : Gen String :=
  oneOf ("plain", 60, pick ["a", "b c", "xyz", "0", "é", "日本", "'", "<>"])
    [("escape", 10, pick ["\\t", "\\n", "\\r", "\\\"", "\\'", "\\\\", "\\b", "\\f", "\\u00E9",
                          "\\U0001F600", "\\u0041"]),
     ("escape-edge", 1, pick ["\\uD800", "\\U00110000", "\\x", "\\u12", "\\u0000", "\\U0010FFFF"])]

/-- The content of a quoted string. -/
def strBody : Gen String := do return String.join (← many (← range 0 3) strPiece)

/-- What follows a quoted lexical form: nothing, a tag, a tag with a direction, a datatype. The
lexical form is chosen with the datatype. -/
def literalWith (quote : String → String) (dtRef : String → Gen String) : Gen String := do
  oneOf ("literal", 60, do return quote (← strBody))
    [("lang", 30, do return quote (← strBody) ++ "@" ++ (← pick langTags)),
     ("dir-lang", 20, do
        return quote (← strBody) ++ "@" ++ (← pick ["en", "ar", "he-IL"]) ++ "--" ++
          (← pick ["ltr", "rtl"])),
     ("lang-edge", 2, do
        return quote (← strBody) ++ "@" ++ (← pick (edgeTags ++ ["en--up", "en--LTR"]))),
     ("typed", 30, do
        let (dt, lex) ← pick typedPairs
        return quote lex ++ "^^" ++ (← dtRef dt))]

/-- A literal in N-Triples syntax. -/
def literalNT : Gen String := literalWith (fun s => "\"" ++ s ++ "\"") iriRef

/-- A subject in N-Triples syntax. -/
def subjNT : Gen String := oneOf ("iri", 5, iriNT) [("bnode", 2, bnodeNT)]

/-- An object in N-Triples syntax, triple terms nested at most `d` deep. -/
def objNT : Nat → Gen String
  | 0 => oneOf ("iri", 4, iriNT) [("bnode", 2, bnodeNT), ("literal", 5, literalNT)]
  | d + 1 => oneOf ("iri", 4, iriNT)
      [("bnode", 2, bnodeNT), ("literal", 5, literalNT),
       ("triple-term", 2, do
          return s!"<<({← ws}{← subjNT} {← iriNT} {← objNT d}{← ws})>>")]

/-- One N-Triples statement, or one N-Quads statement when `quads`. -/
def statementNT (quads : Bool) : Gen String := do
  let g ← if quads then
      oneOf ("default-block", 3, pure "")
        [("named", 3, do return " " ++ (← iriNT)), ("graph-bnode", 1, do return " " ++ (← bnodeNT))]
    else pure ""
  return s!"{← subjNT}{← ws}{← iriNT}{← ws}{← objNT 2}{g}{← ws}.{← eol}"

/-- An N-Triples document. -/
def ntriples : Gen String := do return String.join (← many (← range 1 6) (statementNT false))

/-- An N-Quads document. -/
def nquads : Gen String := do return String.join (← many (← range 1 6) (statementNT true))

/-! ## Turtle and TriG -/

/-- What a Turtle document declared: prefixes and a base. -/
structure Ctx where
  prefixes : Bool
  base : Bool

/-- A prefixed name for an IRI of the namespace. -/
def pname : Gen String := do
  let p ← pick ["ex:", ":"]
  oneOf ("prefixed", 40, do return p ++ (← pick locals))
    [("pname-edge", 1, do return p ++ (← pick ["a.b", "1a", "a%41", "a\\~b", "", "a:b", "a-"]))]

/-- An IRI in Turtle: an IRIREF, a prefixed name or a relative reference. -/
def iriTTL (c : Ctx) : Gen String :=
  oneOf ("iri", 6, iriNT)
    [("prefixed", if c.prefixes then 6 else 0, pname),
     ("base", if c.base then 2 else 0, do
        return "<" ++ (← pick ["a", "../b", "#f", "?q", "", "c/d", "//h/p"]) ++ ">")]

/-- A datatype IRI in Turtle. -/
def dtTTL (c : Ctx) (dt : String) : Gen String := do
  if c.prefixes && dt.startsWith "http://www.w3.org/2001/XMLSchema#" && (← chance 1 2) then
    return "xsd:" ++ (dt.drop "http://www.w3.org/2001/XMLSchema#".length).toString
  iriRef dt

/-- A literal in Turtle: quoted in any of four ways, numeric or Boolean. Inside a triple term
or a reified triple (`quoted`), a long string is the production `long-string-quoted`. -/
def literalTTL (c : Ctx) (quoted : Bool := false) : Gen String :=
  oneOf ("literal", 8, literalWith (fun s => "\"" ++ s ++ "\"") (dtTTL c))
    [("single-quote", 2, literalWith (fun s => "'" ++ s ++ "'") (dtTTL c)),
     (if quoted then "long-string-quoted" else "long-string", 2, do
        let body ← pick ["a\nb", "\"q\" x", "a\"\"b", "line\r\nend", "", "\\n\"\"\\\""]
        let q ← pick ["\"\"\"", "'''"]
        let body := if q == "'''" then body.replace "'" "x" else body
        literalWith (fun _ => q ++ body ++ q) (dtTTL c)),
     ("numeric", 3, pick ["1", "-2", "+3", "1.5", ".5", "-0.0", "1e3", "1.2E-3", "007"]),
     ("numeric", 1, pick ["true", "false"])]

/-- A blank node in Turtle: a label or `[]`. -/
def bnodeTTL : Gen String := oneOf ("bnode", 4, bnodeNT) [("bnode-list", 1, pure "[]")]

mutual

/-- A triple term `<<( s p o )>>`. -/
partial def tripleTermTTL (c : Ctx) (d : Nat) : Gen String := do
  let s ← oneOf ("iri", 3, iriTTL c) [("bnode", 1, bnodeTTL)]
  let o ← if d == 0 then oneOf ("iri", 3, iriTTL c) [("literal", 2, literalTTL c true)]
    else (oneOf ("iri", 3, iriTTL c)
      [("bnode", 1, bnodeTTL), ("literal", 2, literalTTL c true), ("triple-term", 1, tripleTermTTL c (d - 1))])
  return s!"<<( {s} {← iriTTL c} {o} )>>"

/-- A reified triple `<< s p o ~ r >>`. -/
partial def reifiedTTL (c : Ctx) (d : Nat) : Gen String := do
  let s ← if d == 0 then iriTTL c
    else oneOf ("iri", 3, iriTTL c) [("bnode", 1, bnodeTTL), ("reifier", 1, reifiedTTL c (d - 1))]
  let o ← if d == 0 then oneOf ("iri", 3, iriTTL c) [("literal", 2, literalTTL c true)]
    else (oneOf ("iri", 3, iriTTL c)
      [("bnode", 1, bnodeTTL), ("literal", 2, literalTTL c true), ("triple-term", 1, tripleTermTTL c (d - 1)),
       ("reifier", 1, reifiedTTL c (d - 1))])
  let r ← oneOf ("reifier", 1, pure "") [("reifier", 2, do return " ~ " ++ (← oneOf ("iri", 2, iriTTL c) [("bnode", 1, bnodeNT)]))]
  return s!"<< {s} {← iriTTL c} {o}{r} >>"

/-- An object in Turtle, nested at most `d` deep. -/
partial def objTTL (c : Ctx) (d : Nat) : Gen String :=
  if d == 0 then oneOf ("iri", 4, iriTTL c) [("bnode", 2, bnodeTTL), ("literal", 6, literalTTL c)]
  else oneOf ("iri", 4, iriTTL c)
    [("bnode", 2, bnodeTTL), ("literal", 6, literalTTL c),
     ("bnode-list", 1, do return "[ " ++ (← polTTL c (d - 1)) ++ " ]"),
     ("collection", 1, do
        return "(" ++ String.join ((← many (← range 0 3) (objTTL c (d - 1))).map (" " ++ ·)) ++ " )"),
     ("triple-term", 1, tripleTermTTL c (d - 1)),
     ("reifier", 1, reifiedTTL c (d - 1))]

/-- An object followed, sometimes, by a reifier and an annotation block. -/
partial def objAnnTTL (c : Ctx) (d : Nat) : Gen String := do
  let o ← objTTL c d
  if (← excluded "annotation") || !(← chance 1 6) || d == 0 then return o
  let r ← if ← chance 1 2 then do pure <| " ~ " ++ (← oneOf ("iri", 2, iriTTL c) [("bnode", 1, bnodeNT)])
    else pure ""
  let blk ← if (← chance 2 3) || r.isEmpty then do pure <| " {| " ++ (← polTTL c (d - 1)) ++ " |}"
    else pure ""
  return o ++ r ++ blk

/-- A predicate-object list. -/
partial def polTTL (c : Ctx) (d : Nat) : Gen String := do
  let verb : Gen String := oneOf ("iri", 5, iriTTL c) [("prefixed", 1, pure "a")]
  let objs : Gen String := do
    let n ← oneOf ("object", 4, pure 1) [("object-list", 1, range 2 3)]
    return ", ".intercalate (← many n (objAnnTTL c d))
  let n ← oneOf ("object", 4, pure 1) [("predicate-list", 1, range 2 3)]
  let parts ← many n (do return (← verb) ++ " " ++ (← objs))
  let trail ← oneOf ("object", 4, pure "") [("predicate-list", 1, pure " ;")]
  return " ; ".intercalate parts ++ trail

end

/-- A subject and its predicate-object list, without the final dot. -/
def triplesTTL (c : Ctx) : Gen String := do
  oneOf ("iri", 6, do return (← iriTTL c) ++ " " ++ (← polTTL c 2))
    [("bnode", 2, do return (← bnodeNT) ++ " " ++ (← polTTL c 2)),
     ("bnode-list", 1, do
        let inner ← polTTL c 1
        let after ← if ← chance 1 2 then do pure <| " " ++ (← polTTL c 1) else pure ""
        return "[ " ++ inner ++ " ]" ++ after),
     ("collection", 1, do
        return "(" ++ String.join ((← many (← range 1 3) (objTTL c 1)).map (" " ++ ·)) ++ " ) " ++
          (← polTTL c 1)),
     ("reifier", 1, do
        let after ← if (← excluded "reifier-alone") || (← chance 1 2) then do pure <| " " ++ (← polTTL c 1) else pure ""
        return (← reifiedTTL c 1) ++ after)]

/-- The directives a Turtle or TriG document starts with, and what they declare. -/
def header : Gen (String × Ctx) := do
  let prefixes := !(← excluded "prefixed") && (← chance 2 3)
  let base := !(← excluded "base") && (← chance 1 4)
  let mut h := ""
  if !(← excluded "version") && (← chance 1 6) then
    h := h ++ (← pick ["VERSION \"1.2\"\n", "@version \"1.2\" .\n", "VERSION '1.2-basic'\n"])
  if prefixes then
    h := h ++ (← pick ["@prefix ex: <http://e/> .\n", "PREFIX ex: <http://e/>\n"])
    h := h ++ (← pick ["@prefix : <http://e/> .\n", "prefix : <http://e/>\n"])
    h := h ++ "@prefix xsd: <http://www.w3.org/2001/XMLSchema#> .\n"
  if base then
    h := h ++ (← pick ["@base <http://e/base/> .\n", "BASE <http://e/base/>\n"])
  return (h, { prefixes, base })

/-- A Turtle document. -/
def turtle : Gen String := do
  let (h, c) ← header
  let sts ← many (← range 1 5) (do return (← triplesTTL c) ++ (← ws) ++ "." ++ (← eol))
  return h ++ String.join sts

/-- A TriG document: triples in the default graph and graph blocks. -/
def trig : Gen String := do
  let (h, c) ← header
  let block : Gen String := do
    let body ← many (← range 0 3) (triplesTTL c)
    let dot ← pick ["", " ."]
    let inner := " .\n  ".intercalate body ++ (if body.isEmpty then "" else dot)
    let label ← oneOf ("named", 4, iriTTL c) [("graph-bnode", 1, bnodeTTL)]
    oneOf ("named", 4, do return s!"GRAPH {label} \{\n  {inner}\n}\n")
      [("named", 3, do return s!"{label} \{ {inner} }\n"),
       ("default-block", 1, do return s!"\{ {inner} }\n")]
  let sts ← many (← range 1 4)
    (oneOf ("named", 2, block) [("default-block", 1, do return (← triplesTTL c) ++ " ." ++ (← eol))])
  return h ++ String.join sts

/-! ## RDF/XML -/

/-- XML character content: escaped markup characters and character references. -/
def xmlText : Gen String := do
  return String.join (← many (← range 0 3)
    (pick ["a", "b c", "é", "&amp;", "&lt;", "&gt;", "&#233;", "&#x1F600;", "\"", "'", " ", "\n"]))

/-- An attribute value. -/
def xmlAttr : Gen String := do
  return String.join (← many (← range 0 2) (pick ["a", "é", "&amp;", "&quot;", "&#x41;", " "]))

/-- A property name in the `e:` namespace. -/
def propName : Gen String := do return "e:" ++ (← pick ["p", "q", "r"])

/-- The subject attribute of a node element. -/
def subjectAttr (path : String) (base : Bool) : Gen String :=
  oneOf ("iri", 6, do return s!" rdf:about=\"{← iriText}\"")
    [("bnode", 2, do return s!" rdf:nodeID=\"{← pick ["n1", "n2", "n3"]}\""),
     ("bnode", 1, pure ""),
     ("rdfxml-id", if base then 1 else 0, do return s!" rdf:ID=\"i{path}\"")]

mutual

/-- A node element, nested at most `d` deep. `path` keeps `rdf:ID` values distinct. -/
partial def nodeElt (v12 base : Bool) (path : String) (d : Nat) : Gen String := do
  let (open_, close) ← oneOf ("iri", 4, pure ("rdf:Description", "rdf:Description"))
    [("rdfxml-typed-node", 2, do let t ← pick ["e:C", "e:D"]; return (t, t)),
     ("rdfxml-li", 1, pure ("rdf:Seq", "rdf:Seq"))]
  let subj ← subjectAttr path base
  let attrs ← if ← chance 1 4 then do pure <| s!" {← propName}=\"{← xmlAttr}\"" else pure ""
  let n ← range 0 3
  let mut props := ""
  for i in [0:n] do
    props := props ++ "\n" ++ (← propElt v12 base s!"{path}_{i}" d (open_ == "rdf:Seq"))
  if props.isEmpty && (← chance 1 2) then return s!"<{open_}{subj}{attrs}/>"
  return s!"<{open_}{subj}{attrs}>{props}\n</{close}>"

/-- A property element. -/
partial def propElt (v12 base : Bool) (path : String) (d : Nat) (seq : Bool) : Gen String := do
  let name ← if seq && (← chance 1 2) then pure "rdf:li" else propName
  let lang ← if ← chance 1 4 then do pure <| s!" xml:lang=\"{← pick (langTags ++ edgeTags.take 2 ++ (if ← excluded "lang-empty" then [] else [""]))}\""
    else pure ""
  let dir ← if v12 && !lang.isEmpty && (← chance 1 2) then do
      pure <| s!" its:dir=\"{← pick ["ltr", "rtl", "ltr", "up"]}\""
    else pure ""
  let ann ← if v12 && !(← excluded "rdfxml-12") && (← chance 1 6) then
      pick [" rdf:annotation=\"http://e/r\"", " rdf:annotationNodeID=\"r1\""]
    else pure ""
  let rid ← if base && !(← excluded "rdfxml-id") && (← chance 1 8) then pure s!" rdf:ID=\"r{path}\""
    else pure ""
  let deeper := d > 0
  oneOf ("iri", 4, do return s!"<{name}{rid}{ann} rdf:resource=\"{← iriText}\"/>")
    [("literal", 4, do return s!"<{name}{rid}{ann}{lang}{dir}>{← xmlText}</{name}>"),
     ("typed", 2, do
        let (dt, lex) ← pick typedPairs
        return s!"<{name}{rid}{ann} rdf:datatype=\"{dt}\">{lex}</{name}>"),
     ("bnode", 1, do return s!"<{name}{rid}{ann} rdf:nodeID=\"{← pick ["n1", "n2"]}\"/>"),
     ("rdfxml-nested", if deeper then 2 else 0, do
        return s!"<{name}{rid}{ann}>\n{← nodeElt v12 base path (d - 1)}\n</{name}>"),
     ("rdfxml-parse-resource", if deeper then 1 else 0, do
        return s!"<{name} rdf:parseType=\"Resource\">\n{← propElt v12 base (path ++ "r") (d - 1) false}\n</{name}>"),
     ("rdfxml-collection", if deeper then 1 else 0, do
        let items ← many (← range 0 2) (nodeElt v12 base (path ++ "c") (d - 1))
        return s!"<{name} rdf:parseType=\"Collection\">{String.join (items.map ("\n" ++ ·))}\n</{name}>"),
     ("rdfxml-literal", 1, do
        return s!"<{name} rdf:parseType=\"Literal\">{← pick ["<b>x</b>", "a<i xmlns=\"http://h/\">b</i>", "", "t &amp; u"]}</{name}>"),
     ("rdfxml-12", if v12 && deeper then 1 else 0, do
        return s!"<{name} rdf:parseType=\"Triple\">\n<rdf:Description rdf:about=\"{← iriText}\">\n<{← propName} rdf:resource=\"{← iriText}\"/>\n</rdf:Description>\n</{name}>")]

end

/-- An RDF/XML document; with the production `rdfxml-12`, sometimes announced as RDF 1.2. -/
def rdfxml : Gen String := do
  let v12 := !(← excluded "rdfxml-12") && (← chance 1 3)
  let base := !(← excluded "rdfxml-id") && (← chance 1 3)
  let version ← if v12 then pick [" rdf:version=\"1.2\"", " rdf:version=\"1.2-basic\"", " rdf:version=\"1.2\" its:version=\"2.0\""]
    else pure ""
  let its := if v12 then " xmlns:its=\"http://www.w3.org/2005/11/its\"" else ""
  let xb := if base then " xml:base=\"http://e/base/\"" else ""
  let mut nodes := []
  for i in [0:(← range 1 3)] do nodes := nodes ++ [← nodeElt v12 base s!"{i}" 2]
  return "<?xml version=\"1.0\"?>\n<rdf:RDF xmlns:rdf=\"http://www.w3.org/1999/02/22-rdf-syntax-ns#\" xmlns:e=\"http://e/\"" ++
    its ++ version ++ xb ++ ">\n" ++ "\n".intercalate nodes ++ "\n</rdf:RDF>\n"

/-- A generated document of a format. -/
def document : Fmt → Gen String
  | .nt => ntriples
  | .nq => nquads
  | .ttl => turtle
  | .trig => trig
  | .rdf => rdfxml
  | .rq => pure ""

end LeanRDF.Fuzz.Rdf
