module
public import LeanRDF.Parse.NTriples.Parser

@[expose] public section

/-!
# XML reader

A recursive-descent reader for XML 1.0 (Fifth Edition) documents with Namespaces in XML 1.0, for
the RDF/XML parser. It reads the prolog (XML declaration, comments, processing instructions and a
`DOCTYPE` with an internal subset), one root element, and its content: elements, attributes,
character data, CDATA sections, comments, processing instructions, character references, the
five predefined entities and the internal general entities the internal subset declares. Line
ends are normalized (§2.11) and attribute values normalized (§3.3.3) as XML 1.0 says.

Names are resolved against the namespace declarations in scope; an undeclared prefix, a name with
two colons, a duplicate attribute and a misuse of the `xml` and `xmlns` prefixes are errors.

Nothing outside the document is ever read: an external DTD subset, a reference to an external
entity and a parameter-entity reference are rejected with a `ParseError`. Element and attribute-list
declarations are skipped, so attribute defaults declared in the internal subset are not applied;
a document that relies on them is read without them. Entity expansion is bounded, so a document
whose entities expand to more than `maxExpansion` characters is rejected.
-/

namespace LeanRDF.Xml

open NTriples (ParseError Src)

/-- The namespace name bound to the prefix `xml` (Namespaces in XML 1.0 §3). -/
def xmlNS : String := "http://www.w3.org/XML/1998/namespace"

/-- The namespace name of the `xmlns` attributes (Namespaces in XML 1.0 §3). -/
def xmlnsNS : String := "http://www.w3.org/2000/xmlns/"

/-- The characters all entity references of a document may expand to, together. -/
def maxExpansion : Nat := 16000000

/-- A namespace-resolved name: its prefix (`""` for none), local part and namespace name (`""`
for none). -/
structure Name where
  pre : String
  localName : String
  ns : String
  deriving BEq, Repr, Inhabited

/-- The qualified name as written: `prefix:local`, or `local`. -/
def Name.qname (n : Name) : String := if n.pre.isEmpty then n.localName else n.pre ++ ":" ++ n.localName

/-- The IRI of a name, as RDF/XML forms it: namespace name followed by local part. -/
def Name.iri (n : Name) : String := n.ns ++ n.localName

/-- An attribute: its name, its normalized value and the position of its name. Namespace
declarations are not attributes here; they are in the element's scope. -/
structure Attr where
  name : Name
  value : String
  pos : Nat
  deriving Repr, Inhabited

/-- A node of the document tree. An element has its name, attributes (namespace declarations
excluded), the namespace bindings in scope on it, innermost first (prefix `""` is the default
namespace, bound to `""` when there is none), its children and the position of its `<`.
Adjacent character data, CDATA sections and entity text are one `text` node. -/
inductive Node where
  | elem (name : Name) (attrs : Array Attr) (scope : List (String × String)) (children : Array Node)
      (pos : Nat)
  | text (s : String) (pos : Nat)
  | comment (s : String)
  | pi (target data : String)
  deriving Repr, Inhabited

/-- A read document: its root element and the input it was read from, for positions. -/
structure Document where
  root : Node
  src : Src

/-- The 1-based line and column of a position of the document. -/
def Document.position (d : Document) (pos : Nat) : Nat × Nat := d.src.position pos

/-! ## Characters -/

/-- Whether `c` is in the code point range `lo`..`hi`. -/
def inRange (c : Char) (lo hi : Nat) : Bool := lo ≤ c.toNat && c.toNat ≤ hi

/-- `Char` (XML 1.0 §2.2, production [2]). -/
def isChar (c : Char) : Bool :=
  c == '\t' || c == '\n' || c == '\r' || inRange c 0x20 0xD7FF || inRange c 0xE000 0xFFFD ||
    inRange c 0x10000 0x10FFFF

/-- `S` (production [3]). -/
def isSpace (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- `NameStartChar` (production [4]). -/
def isNameStartChar (c : Char) : Bool :=
  c == ':' || ('A' ≤ c && c ≤ 'Z') || c == '_' || ('a' ≤ c && c ≤ 'z') || inRange c 0xC0 0xD6 ||
    inRange c 0xD8 0xF6 || inRange c 0xF8 0x2FF || inRange c 0x370 0x37D || inRange c 0x37F 0x1FFF ||
    inRange c 0x200C 0x200D || inRange c 0x2070 0x218F || inRange c 0x2C00 0x2FEF ||
    inRange c 0x3001 0xD7FF || inRange c 0xF900 0xFDCF || inRange c 0xFDF0 0xFFFD ||
    inRange c 0x10000 0xEFFFF

/-- `NameChar` (production [4a]). -/
def isNameChar (c : Char) : Bool :=
  isNameStartChar c || c == '-' || c == '.' || c.isDigit || c.toNat == 0xB7 ||
    inRange c 0x300 0x36F || inRange c 0x203F 0x2040

/-- An `NCName` (Namespaces in XML 1.0 §3, production [4]): a `Name` with no colon. -/
def isNCName (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => isNameStartChar c && c != ':' && cs.all (fun d => isNameChar d && d != ':')

/-- Normalize line ends (XML 1.0 §2.11): `\r\n` and a lone `\r` become `\n`. -/
def normalizeNewlines (s : String) : String := Id.run do
  if !s.contains '\r' then return s
  let mut out := ""
  let mut cr := false
  for c in s.toList do
    if c == '\r' then out := out.push '\n'; cr := true
    else
      if !(cr && c == '\n') then out := out.push c
      cr := false
  return out

/-! ## The reader -/

/-- A declared general entity: internal, with its replacement text, or external. -/
private inductive Entity where
  | internal (text : String)
  | external

/-- Reader state: position in the current input, declared entities, entities being expanded and
the expansion budget left. -/
private structure St where
  pos : Nat
  entities : Std.HashMap String Entity := {}
  stack : List String := []
  budget : Nat := maxExpansion

private abbrev P := ReaderT Src (StateT St (Except (Nat × String)))

private def peek? : P (Option Char) := do return (← read).get? (← get).pos
private def peekAt? (k : Nat) : P (Option Char) := do return (← read).get? ((← get).pos + k)
private def bump : P Unit := modify fun s => { s with pos := s.pos + 1 }
private def here : P Nat := do return (← get).pos
private def fail {α : Type} (msg : String) : P α := do throw ((← get).pos, msg)

/-- Whether the input continues with `s`, without consuming anything. -/
private def lookingAt (s : String) : P Bool := do
  let src ← read
  let pos := (← get).pos
  let ks := s.toList
  return (List.range ks.length).all fun i => src.get? (pos + i) == ks[i]?

/-- Consume `s` or fail. -/
private def expectStr (s : String) : P Unit := do
  if ← lookingAt s then modify fun st => { st with pos := st.pos + s.length }
  else fail s!"expected '{s}'"

/-- Consume `s` if it comes next. -/
private def accept (s : String) : P Bool := do
  if ← lookingAt s then modify fun st => { st with pos := st.pos + s.length }; return true
  else return false

/-- Optional white space. -/
private partial def skipS : P Unit := do
  match ← peek? with
  | some c => if isSpace c then bump; skipS else pure ()
  | none => pure ()

/-- Required white space. -/
private def needS : P Unit := do
  match ← peek? with
  | some c => if isSpace c then skipS else fail "expected white space"
  | none => fail "expected white space"

/-- A `Name` (production [5]). -/
private partial def name : P String := do
  match ← peek? with
  | some c =>
    if !isNameStartChar c then fail "expected a name"
    bump
    let rec go (acc : String) : P String := do
      match ← peek? with
      | some d => if isNameChar d then bump; go (acc.push d) else return acc
      | none => return acc
    go (String.singleton c)
  | none => fail "expected a name"

/-- A character reference after `&#` (production [66]), as a character. -/
private partial def charRef : P Char := do
  let start ← here
  let hex ← accept "x"
  let rec go (v : Nat) (n : Nat) : P (Nat × Nat) := do
    match ← peek? with
    | some ';' => bump; return (v, n)
    | some c =>
      if hex && NTriples.isHex c then bump; go (v * 16 + NTriples.hexVal c) (n + 1)
      else if !hex && c.isDigit then bump; go (v * 10 + (c.toNat - '0'.toNat)) (n + 1)
      else fail "invalid character reference"
    | none => fail "unterminated character reference"
  let (v, n) ← go 0 0
  if n == 0 || v > 0x10FFFF || !v.isValidChar then throw (start, "invalid character reference")
  let c := Char.ofNat v
  if !isChar c then throw (start, "character reference to a character XML does not allow")
  return c

/-- Run `k` on the replacement text of entity `nm`, referenced at `at_`; the position afterwards
is where it was. Errors inside are reported at the reference. -/
private def withEntity {α : Type} (nm text : String) (at_ : Nat) (k : P α) : P α := do
  let s ← get
  if s.stack.contains nm then throw (at_, s!"entity '{nm}' refers to itself")
  if text.length > s.budget then throw (at_, "entity expansion exceeds the limit")
  set { s with budget := s.budget - text.length, stack := nm :: s.stack, pos := 0 }
  let r ← tryCatch (withReader (fun _ => Src.ofString text) k)
    (fun (_, msg) => throw (at_, s!"in entity '{nm}': {msg}"))
  modify fun s' => { s' with pos := s.pos, stack := s.stack }
  return r

/-- The value of a predefined entity (§4.6). -/
private def predefined : String → Option Char
  | "lt" => some '<'
  | "gt" => some '>'
  | "amp" => some '&'
  | "apos" => some '\''
  | "quot" => some '"'
  | _ => none

/-- An internal entity by name, or an error for an undeclared or external one. -/
private def lookupEntity (nm : String) (at_ : Nat) : P String := do
  match (← get).entities[nm]? with
  | some (.internal t) => return t
  | some .external => throw (at_, s!"reference to external entity '{nm}' (external entities are not read)")
  | none => throw (at_, s!"undeclared entity '{nm}'")

/-- Attribute-value characters up to `stop` (or the end of input when `none`), with references
expanded and white space normalized (§3.3.3). -/
private partial def attChars (stop : Option Char) (acc : String) : P String := do
  match ← peek? with
  | none => if stop.isNone then return acc else fail "unterminated attribute value"
  | some c =>
    if some c == stop then bump; return acc
    else if c == '<' then fail "'<' in an attribute value"
    else if c == '&' then
      let at_ ← here
      bump
      if ← accept "#" then attChars stop (acc.push (← charRef))
      else
        let nm ← name
        expectStr ";"
        match predefined nm with
        | some d => attChars stop (acc.push d)
        | none =>
          let text ← lookupEntity nm at_
          let sub ← withEntity nm text at_ (attChars none "")
          attChars stop (acc ++ sub)
    else if !isChar c then fail "character XML does not allow"
    else bump; attChars stop (acc.push (if isSpace c then ' ' else c))

/-- A quoted attribute value (production [10]). -/
private def attValue : P String := do
  match ← peek? with
  | some '"' => bump; attChars (some '"') ""
  | some '\'' => bump; attChars (some '\'') ""
  | _ => fail "expected a quoted attribute value"

/-- Characters up to the terminator `term`, which is consumed; `bad` is a substring that must not
occur. -/
private partial def until_ (term : String) (what : String) (acc : String) : P String := do
  if ← accept term then return acc
  match ← peek? with
  | none => fail s!"unterminated {what}"
  | some c => if isChar c then bump; until_ term what (acc.push c) else fail "character XML does not allow"

/-- A comment after `<!--` (production [15]). -/
private def comment : P String := do
  let start ← here
  let s ← until_ "-->" "comment" ""
  if (s.splitOn "--").length > 1 || s.endsWith "-" then throw (start, "'--' in a comment")
  return s

/-- A processing instruction after `<?` (production [16]). -/
private def pi : P (String × String) := do
  let start ← here
  let target ← name
  if target.toLower == "xml" then throw (start, "processing instruction named 'xml' outside the XML declaration")
  if target.contains ':' then throw (start, "processing instruction target with a colon")
  if ← accept "?>" then return (target, "")
  needS
  let data ← until_ "?>" "processing instruction" ""
  return (target, data)

/-- A quoted literal with no references (`SystemLiteral`, `PubidLiteral`). -/
private def quoted : P String := do
  match ← peek? with
  | some '"' => bump; until_ "\"" "literal" ""
  | some '\'' => bump; until_ "'" "literal" ""
  | _ => fail "expected a quoted literal"

/-- An `ExternalID` (production [75]), after `SYSTEM` or `PUBLIC` was seen. -/
private def externalID : P Unit := do
  if ← accept "SYSTEM" then needS; discard quoted
  else if ← accept "PUBLIC" then needS; discard quoted; needS; discard quoted
  else fail "expected SYSTEM or PUBLIC"

/-- An `EntityValue` (production [9]): character references are expanded, general entity
references kept as written; a parameter-entity reference is an error in the internal subset. -/
private partial def entityValue : P String := do
  let q ← match ← peek? with
    | some '"' => pure '"'
    | some '\'' => pure '\''
    | _ => fail "expected a quoted entity value"
  bump
  let rec go (acc : String) : P String := do
    match ← peek? with
    | none => fail "unterminated entity value"
    | some c =>
      if c == q then bump; return acc
      else if c == '%' then fail "parameter-entity reference in the internal subset"
      else if c == '&' then
        bump
        if ← accept "#" then go (acc.push (← charRef))
        else
          let nm ← name
          expectStr ";"
          go (acc ++ "&" ++ nm ++ ";")
      else if !isChar c then fail "character XML does not allow"
      else bump; go (acc.push c)
  go ""

/-- An entity declaration after `<!ENTITY` (production [70]). The first declaration of a name
binds it (§4.2). -/
private def entityDecl : P Unit := do
  needS
  let param ← accept "%"
  if param then needS
  let nm ← name
  needS
  let ent ← if (← peek?) == some '"' || (← peek?) == some '\'' then
      pure (Entity.internal (← entityValue))
    else
      externalID
      skipS
      if ← accept "NDATA" then needS; discard name
      pure Entity.external
  skipS
  expectStr ">"
  unless param do
    unless (← get).entities.contains nm do
      modify fun s => { s with entities := s.entities.insert nm ent }

/-- Skip a markup declaration to its `>`, over quoted strings. -/
private partial def skipDecl : P Unit := do
  match ← peek? with
  | none => fail "unterminated declaration"
  | some '>' => bump
  | some '"' => bump; discard (until_ "\"" "literal" ""); skipDecl
  | some '\'' => bump; discard (until_ "'" "literal" ""); skipDecl
  | some _ => bump; skipDecl

/-- The internal subset after `[` (production [28b]), to its `]`. -/
private partial def intSubset : P Unit := do
  skipS
  if ← accept "]" then return
  if ← accept "<!ENTITY" then entityDecl
  else if ← accept "<!--" then discard comment
  else if ← accept "<?" then discard pi
  else if (← accept "<!ELEMENT") || (← accept "<!ATTLIST") || (← accept "<!NOTATION") then skipDecl
  else if (← peek?) == some '%' then fail "parameter-entity references are not read"
  else fail "expected a markup declaration"
  intSubset

/-- A document type declaration after `<!DOCTYPE` (production [28]). -/
private def doctype : P Unit := do
  needS
  discard name
  skipS
  if (← lookingAt "SYSTEM") || (← lookingAt "PUBLIC") then
    fail "external DTD subset (external entities are not read)"
  if ← accept "[" then intSubset
  skipS
  expectStr ">"

/-- Split a qualified name into prefix and local part (Namespaces in XML 1.0 §4). -/
private def splitQName (q : String) (at_ : Nat) : P (String × String) := do
  match q.splitOn ":" with
  | [l] => return ("", l)
  | [p, l] =>
    if p.isEmpty || l.isEmpty || !isNCName l then throw (at_, s!"name '{q}' is not a qualified name")
    return (p, l)
  | _ => throw (at_, s!"name '{q}' is not a qualified name")

/-- The namespace bound to a prefix in a scope. -/
def lookupNS (scope : List (String × String)) (p : String) : Option String :=
  if p == "xml" then some xmlNS else (scope.find? (·.1 == p)).map (·.2)

/-- Append text to children, merging with a text node before it. -/
private def pushText (cs : Array Node) (t : String) (pos : Nat) : Array Node :=
  if t.isEmpty then cs else
  match cs.back? with
  | some (.text s p) => cs.pop.push (.text (s ++ t) p)
  | _ => cs.push (.text t pos)

mutual

/-- Element content (production [43]) up to `</` or the end of input. -/
private partial def content (scope : List (String × String)) (cs : Array Node) : P (Array Node) := do
  match ← peek? with
  | none => return cs
  | some '<' =>
    if ← lookingAt "</" then return cs
    else if ← accept "<!--" then content scope (cs.push (.comment (← comment)))
    else if ← accept "<![CDATA[" then
      let at_ ← here
      let t ← until_ "]]>" "CDATA section" ""
      content scope (pushText cs t at_)
    else if ← accept "<?" then
      let (t, d) ← pi
      content scope (cs.push (.pi t d))
    else content scope (cs.push (← element scope))
  | some '&' =>
    let at_ ← here
    bump
    if ← accept "#" then content scope (pushText cs (String.singleton (← charRef)) at_)
    else
      let nm ← name
      expectStr ";"
      match predefined nm with
      | some d => content scope (pushText cs (String.singleton d) at_)
      | none =>
        let text ← lookupEntity nm at_
        let sub ← withEntity nm text at_ do
          let r ← content scope #[]
          if (← peek?).isSome then fail "end tag in entity replacement text"
          return r
        -- text from the entity merges with the text around it
        let cs := sub.foldl (fun acc n => match n with
          | .text t _ => pushText acc t at_
          | .elem nm' as sc ch _ => acc.push (.elem nm' as sc ch at_)
          | n => acc.push n) cs
        content scope cs
  | some _ =>
    let at_ ← here
    let rec chars (acc : String) : P String := do
      match ← peek? with
      | some '<' | some '&' | none => return acc
      | some c =>
        if c == ']' then
          if ← lookingAt "]]>" then fail "']]>' in character data"
        if !isChar c then fail "character XML does not allow"
        bump; chars (acc.push c)
    let t ← chars ""
    content scope (pushText cs t at_)

/-- An element at its `<` (production [39]), with namespaces resolved. -/
private partial def element (outer : List (String × String)) : P Node := do
  let start ← here
  expectStr "<"
  let qn ← name
  -- raw attributes: qualified name, value, position
  let rec attrs (acc : Array (String × String × Nat)) : P (Array (String × String × Nat) × Bool) := do
    let hadSpace := (← peek?).any isSpace
    skipS
    if ← accept "/>" then return (acc, true)
    if ← accept ">" then return (acc, false)
    if !hadSpace then fail "expected white space before an attribute"
    let at_ ← here
    let an ← name
    skipS; expectStr "="; skipS
    let v ← attValue
    if acc.any (·.1 == an) then throw (at_, s!"duplicate attribute '{an}'")
    attrs (acc.push (an, v, at_))
  let (raw, empty) ← attrs #[]
  -- namespace declarations
  let mut scope := outer
  for (an, v, at_) in raw do
    if an == "xmlns" then
      if v == xmlNS || v == xmlnsNS then throw (at_, "the default namespace cannot be the xml or xmlns namespace")
      scope := ("", v) :: scope
    else if an.startsWith "xmlns:" then
      let p := (an.drop 6).toString
      if !isNCName p then throw (at_, s!"invalid namespace prefix '{p}'")
      if p == "xmlns" then throw (at_, "the prefix xmlns cannot be declared")
      if p == "xml" && v != xmlNS then throw (at_, "the prefix xml cannot be rebound")
      if p != "xml" && (v == xmlNS || v == xmlnsNS) then throw (at_, s!"prefix '{p}' bound to a reserved namespace")
      if v.isEmpty then throw (at_, s!"prefix '{p}' undeclared (Namespaces in XML 1.0 does not allow it)")
      scope := (p, v) :: scope
  let resolve (q : String) (at_ : Nat) (isAttr : Bool) : P Name := do
    let (p, l) ← splitQName q at_
    if p.isEmpty then
      if isAttr then return ⟨"", l, ""⟩
      return ⟨"", l, (lookupNS scope "").getD ""⟩
    match lookupNS scope p with
    | some ns => return ⟨p, l, ns⟩
    | none => throw (at_, s!"undeclared namespace prefix '{p}'")
  let ename ← resolve qn start false
  let mut out : Array Attr := #[]
  for (an, v, at_) in raw do
    if an == "xmlns" || an.startsWith "xmlns:" then continue
    let n ← resolve an at_ true
    if !n.ns.isEmpty && out.any (fun a => a.name.ns == n.ns && a.name.localName == n.localName) then
      throw (at_, s!"duplicate attribute '{n.ns}{n.localName}'")
    out := out.push ⟨n, v, at_⟩
  if empty then return .elem ename out scope #[] start
  let children ← content scope #[]
  let endAt ← here
  expectStr "</"
  let en ← name
  if en != qn then throw (endAt, s!"end tag '{en}' does not match start tag '{qn}'")
  skipS
  expectStr ">"
  return .elem ename out scope children start

end

/-- `Misc*` (production [27]): comments, processing instructions and white space. -/
private partial def misc : P Unit := do
  skipS
  if ← accept "<!--" then discard comment; misc
  else if (← lookingAt "<?") then
    expectStr "<?"; discard pi; misc
  else pure ()

/-- Skip white space; whether there was any. -/
private def spaced : P Bool := do
  let p ← here
  skipS
  pure ((← here) != p)

/-- One pseudo-attribute of the XML declaration, after its white space and name: `Eq` and a
quoted value whose characters satisfy `ok` (productions [25], [26], [81], [32]). -/
private partial def declValue (what : String) (ok : String → Bool) : P Unit := do
  skipS
  expectStr "="
  skipS
  let q ← match ← peek? with
    | some '"' => pure '"'
    | some '\'' => pure '\''
    | _ => fail s!"expected a quoted {what}"
  bump
  let start ← here
  let rec go (acc : String) : P String := do
    match ← peek? with
    | none => fail s!"unterminated {what}"
    | some c => if c == q then bump; return acc else bump; go (acc.push c)
  let v ← go ""
  unless ok v do throw (start, s!"invalid {what} '{v}'")

/-- The XML declaration (production [23]), if the document starts with it:
`'<?xml' VersionInfo EncodingDecl? SDDecl? S? '?>'`. It was skipped up to `?>` before
`leanrdf-fuzz` (add-differential-testing) found `<?xml version="1.0"|?>` read as well formed. -/
private def xmlDecl : P Unit := do
  if (← lookingAt "<?xml") && ((← peekAt? 5).any isSpace || (← peekAt? 5) == some '?') then
    expectStr "<?xml"
    let versionNum (v : String) : Bool :=
      v.startsWith "1." && v.length > 2 && (v.drop 2).toString.all Char.isDigit
    let encName (v : String) : Bool := match v.toList with
      | c :: more => c.isAlpha && more.all (fun c => c.isAlphanum || "._-".contains c)
      | [] => false
    let sd (v : String) : Bool := v == "yes" || v == "no"
    let ws ← spaced
    unless ws && (← accept "version") do fail "expected 'version' in the XML declaration"
    declValue "version number" versionNum
    let ws ← spaced
    let ws ← if ws && (← accept "encoding") then do
        declValue "encoding name" encName
        spaced
      else pure ws
    if ws && (← accept "standalone") then declValue "standalone value" sd; skipS
    unless ← accept "?>" do fail "expected '?>' to end the XML declaration"

/-- `document` (production [1]). -/
private def document : P Node := do
  if (← peek?) == some '﻿' then bump
  xmlDecl
  misc
  if ← accept "<!DOCTYPE" then doctype; misc
  if (← peek?) != some '<' then fail "expected the root element"
  let root ← element [("", "")]
  misc
  if (← peek?).isSome then fail "content after the root element"
  return root

-- @tg: implements:: [[openspec:rdf-xml#XML reader]]
/-- Read an XML 1.0 document with namespaces into its root element. Ill-formed XML, an undeclared
prefix or entity, and any external entity or external DTD subset give a `ParseError` with the
line and column. Nothing but `src` is read. -/
@[no_expose] def parseDocument (src : String) : Except ParseError Document :=
  let input := Src.ofString (normalizeNewlines src)
  match (document.run input).run { pos := 0 } with
  | .ok (root, _) => .ok { root, src := input }
  | .error (pos, msg) =>
    let (line, col) := input.position pos
    .error { line, col, msg }

/-- Read an XML 1.0 document with namespaces into its root element (see `parseDocument`). -/
def parse (src : String) : Except ParseError Node := (parseDocument src).map (·.root)

end LeanRDF.Xml
