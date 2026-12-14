module
public import LeanRDF.Core.Graph
public import LeanRDF.Core.Literal
public import LeanRDF.Parse.Turtle.Iri
public import LeanRDF.Parse.Xml.Reader

@[expose] public section

/-!
# RDF/XML parser

The graph of an RDF/XML document, by the grammar of RDF 1.1 XML Syntax §7, over the tree of
`LeanRDF.Xml`: node elements with `rdf:about`, `rdf:ID` and `rdf:nodeID`, typed nodes, property
attributes, property elements with `rdf:resource`, `rdf:nodeID`, `rdf:datatype` and `rdf:li`,
reification by `rdf:ID`, and `rdf:parseType` `Resource`, `Literal` and `Collection`, any other
parse type being read as `Literal`. IRIs are resolved against `xml:base` or the given base by
RFC 3986 §5.2 (`Turtle.resolve`) and must be RFC 3987 IRIs; literals are built with the Core
smart constructors; generated blank nodes get labels `genidN` that no label of the document uses.

The RDF 1.2 XML Syntax productions (Working Draft of 10 December 2026) are read as the W3C RDF 1.2
RDF/XML suite reads them:
- `rdf:annotation` and `rdf:annotationNodeID` in every document: the triple is asserted and the
  reifier gets `rdf:reifies` its triple term;
- `its:dir` (with `its:version`) under an in-scope `rdf:version` of `1.2-basic` or above, and
  ignored without one;
- `rdf:parseType="Triple"` under an in-scope `rdf:version` other than `1.1` and `1.2-basic`; without
  one, the property element is ignored.

The XML literal of `rdf:parseType="Literal"` is the content written by exclusive XML
canonicalization with comments: namespace declarations where a name of the literal first uses
them, attributes in canonical order, end tags for empty elements and the canonical escapes.
-/

namespace LeanRDF.RdfXml

open NTriples Vocab Xml

/-- The namespace of the Internationalization Tag Set (ITS 2.0), of `its:dir` and `its:version`. -/
def itsNS : String := "http://www.w3.org/2005/11/its"

/-- `rdf:XMLLiteral`, the datatype of `rdf:parseType="Literal"` (RDF 1.2 Concepts §5.3). -/
def xmlLiteral : IRI := rdf.mk "XMLLiteral"

/-- What an element inherits: base IRI, language, base direction and the `rdf:version` and
`its:version` in scope. -/
private structure Ctx where
  base : String
  lang : String := ""
  dir : String := ""
  version : Option String := none

/-- The RDF 1.2 level the in-scope `rdf:version` announces: 0 for none and `1.1`, 1 for
`1.2-basic`, 2 for `1.2` and any other value. -/
private def Ctx.level (c : Ctx) : Nat :=
  match c.version with
  | none | some "1.1" => 0
  | some "1.2-basic" => 1
  | some _ => 2

/-- Parser state: the triples so far, the blank-node counter and the `rdf:ID` IRIs used. -/
private structure St where
  triples : Array Triple := #[]
  fresh : Nat := 0
  ids : Std.HashSet String := {}

private abbrev P := StateT St (Except (Nat × String))

private def failAt {α : Type} (pos : Nat) (msg : String) : P α := throw (pos, msg)

private def emit (s p o : Term) : P Unit := modify fun st => { st with triples := st.triples.push ⟨s, p, o⟩ }

/-- Generated blank nodes carry a NUL prefix, which no document label can contain; they are
renamed after parsing. -/
private def freshNode : P Term := do
  let st ← get
  set { st with fresh := st.fresh + 1 }
  return .bnode ⟨"\x00" ++ toString st.fresh⟩

private def rdfI (l : String) : String := rdfNS ++ l

/-- `coreSyntaxTerms` (RDF 1.2 XML Syntax §6.2.2). -/
private def coreSyntaxTerms : List String :=
  ["RDF", "ID", "about", "annotation", "annotationNodeID", "parseType", "resource", "nodeID",
    "datatype", "version"].map rdfI

/-- `oldTerms` (§6.2.4). -/
private def oldTerms : List String := ["aboutEach", "aboutEachPrefix", "bagID"].map rdfI

private def isNodeElementIRI (i : String) : Bool :=
  !(coreSyntaxTerms.contains i || i == rdfI "li" || oldTerms.contains i)

private def isPropertyElementIRI (i : String) : Bool :=
  !(coreSyntaxTerms.contains i || i == rdfI "Description" || oldTerms.contains i)

private def isPropertyAttrIRI (i : String) : Bool :=
  !(coreSyntaxTerms.contains i || i == rdfI "Description" || i == rdfI "li" || oldTerms.contains i)

/-- Resolve a reference against the base and check that the result is an RFC 3987 IRI. -/
private def resolveIRI (ctx : Ctx) (ref : String) (pos : Nat) : P IRI := do
  if let .error part := Rfc3987.checkRefScheme ref then
    failAt pos s!"<{ref}> is not an RFC 3987 IRI reference: invalid {part}"
  let iri := Turtle.resolve ctx.base ref
  unless isAbsoluteIRI iri do failAt pos s!"relative IRI <{ref}> with no absolute base"
  match Rfc3987.check iri with
  | .ok () => return ⟨iri⟩
  | .error part => failAt pos s!"IRI <{iri}> is not an RFC 3987 IRI: invalid {part}"

/-- An IRI formed from an element or attribute name: the namespace name and the local name.
It must be absolute and an RFC 3987 IRI, as an IRI written in an attribute must be; a namespace
name is any string to XML, so the concatenation is checked here. -/
private def nameIRI (i : String) (pos : Nat) : P IRI := do
  unless isAbsoluteIRI i do failAt pos s!"name '{i}' is not in a namespace"
  match Rfc3987.check i with
  | .ok () => return ⟨i⟩
  | .error part => failAt pos s!"name IRI <{i}> is not an RFC 3987 IRI: invalid {part}"

/-- The value of `rdf:nodeID` and `rdf:annotationNodeID` (production `rdf-id`) as a blank node. -/
private def nodeIdTerm (v : String) (pos : Nat) : P Term := do
  unless isNCName v do failAt pos s!"rdf:nodeID '{v}' is not an XML NCName"
  return .bnode ⟨v⟩

/-- The IRI of an `rdf:ID`: `#` and the name resolved against the base; each may be used once
against a base (constraint-id). -/
private def idIRI (ctx : Ctx) (v : String) (pos : Nat) : P Term := do
  unless isNCName v do failAt pos s!"rdf:ID '{v}' is not an XML NCName"
  let i ← resolveIRI ctx ("#" ++ v) pos
  if (← get).ids.contains i.val then failAt pos s!"rdf:ID '{v}' used twice against the same base"
  modify fun st => { st with ids := st.ids.insert i.val }
  return .iri i

/-- A plain literal: the language and base direction in scope, if any. -/
private def plainLit (ctx : Ctx) (lex : String) (pos : Nat) : P Term := do
  if ctx.lang.isEmpty then return .lit (.typed lex xsd.string)
  unless Bcp47.isWellFormed ctx.lang do failAt pos s!"language tag '{ctx.lang}' is not well-formed (BCP 47)"
  match Direction.ofString? ctx.dir with
  | some d => return .lit (Literal.dirLang' lex ctx.lang d)
  | none => return .lit (Literal.lang' lex ctx.lang)

/-- The IRI of an attribute (RDF 1.2 XML Syntax §5.1.4): its namespace name and local name, or
for a few names without a namespace the RDF namespace; `none` for the reserved `xml` names. -/
private def attrIRI (a : Attr) : P (Option String) := do
  if a.name.pre.toLower.startsWith "xml" then return none
  if !a.name.ns.isEmpty then return some a.name.iri
  if a.name.localName.toLower.startsWith "xml" then return none
  if ["ID", "about", "parseType", "resource", "type", "version"].contains a.name.localName then
    return some (rdfI a.name.localName)
  failAt a.pos s!"attribute '{a.name.localName}' is not in a namespace"

/-- The context of an element and its attributes left after `xml:base`, `xml:lang`,
`rdf:version`, `its:dir` and `its:version` (§5.1.2); the last two are read under the version
gate and dropped without it. -/
private def elemCtx (ctx : Ctx) (attrs : Array Attr) : P (Ctx × Array (String × Attr)) := do
  let mut ctx := ctx
  for a in attrs do
    if a.name.ns == xmlNS && a.name.localName == "base" then
      ctx := { ctx with base := Turtle.resolve ctx.base a.value }
    if a.name.ns == xmlNS && a.name.localName == "lang" then
      ctx := { ctx with lang := a.value }
  let mut rest : Array (String × Attr) := #[]
  for a in attrs do
    if let some i ← attrIRI a then
      if i == rdfI "version" then ctx := { ctx with version := some a.value }
      else rest := rest.push (i, a)
  if ctx.level ≥ 1 then
    let mut kept := #[]
    for (i, a) in rest do
      if i == itsNS ++ "dir" then
        unless ["ltr", "rtl", ""].contains a.value do
          failAt a.pos s!"its:dir '{a.value}' is not 'ltr', 'rtl' or empty"
        ctx := { ctx with dir := a.value }
      else if i == itsNS ++ "version" then
        unless a.value == "2.0" do failAt a.pos s!"its:version '{a.value}' is not 2.0"
      else kept := kept.push (i, a)
    rest := kept
  else
    -- without the announcement `its:dir` and `its:version` give no direction (W3C rdf12-xml-dir-02)
    rest := rest.filter fun (i, _) => i != itsNS ++ "dir" && i != itsNS ++ "version"
  return (ctx, rest)

/-! ## XML literals -/

private def escText (s : String) : String :=
  s.foldl (fun acc c => match c with
    | '&' => acc ++ "&amp;"
    | '<' => acc ++ "&lt;"
    | '>' => acc ++ "&gt;"
    | '\r' => acc ++ "&#xD;"
    | c => acc.push c) ""

private def escAttr (s : String) : String :=
  s.foldl (fun acc c => match c with
    | '&' => acc ++ "&amp;"
    | '<' => acc ++ "&lt;"
    | '"' => acc ++ "&quot;"
    | '\t' => acc ++ "&#x9;"
    | '\n' => acc ++ "&#xA;"
    | '\r' => acc ++ "&#xD;"
    | c => acc.push c) ""

mutual

/-- Exclusive XML canonicalization with comments of a node; `rendered` holds the namespace
declarations the output ancestors wrote, innermost first. -/
private partial def canonNode (rendered : List (String × String)) : Node → String
  | .text s _ => escText s
  | .comment s => "<!--" ++ s ++ "-->"
  | .pi t d => "<?" ++ t ++ (if d.isEmpty then "" else " " ++ d) ++ "?>"
  | .elem nm attrs scope children _ =>
    let used := (#[nm.pre] ++ attrs.filterMap (fun a =>
      if a.name.pre.isEmpty then none else some a.name.pre)).toList.eraseDups.filter (· != "xml")
    let decls := used.filterMap fun p =>
      let v := (lookupNS scope p).getD ""
      let cur := lookupNS rendered p
      if p.isEmpty then
        if v == cur.getD "" then none else some (p, v)
      else if cur == some v then none else some (p, v)
    let decls := decls.toArray.qsort (fun a b => a.1 < b.1)
    let sorted := attrs.qsort fun a b =>
      a.name.ns < b.name.ns || (a.name.ns == b.name.ns && a.name.localName < b.name.localName)
    let declStr := decls.foldl (fun acc (p, v) =>
      acc ++ (if p.isEmpty then " xmlns=\"" else " xmlns:" ++ p ++ "=\"") ++ escAttr v ++ "\"") ""
    let attrStr := sorted.foldl (fun acc a => acc ++ " " ++ a.name.qname ++ "=\"" ++ escAttr a.value ++ "\"") ""
    "<" ++ nm.qname ++ declStr ++ attrStr ++ ">" ++
      canonNodes (decls.toList ++ rendered) children ++ "</" ++ nm.qname ++ ">"

/-- The canonical form of a sequence of nodes. -/
private partial def canonNodes (rendered : List (String × String)) (ns : Array Node) : String :=
  ns.foldl (fun acc n => acc ++ canonNode rendered n) ""

end

/-! ## The grammar -/

private def isWs (s : String) : Bool := s.all Xml.isSpace

/-- Text that a list of elements may hold: white space only, and comments and processing
instructions, which the syntax data model drops. -/
private def onlyWs (children : Array Node) : P Unit := do
  for c in children do
    if let .text s pos := c then
      unless isWs s do failAt pos "text where only elements are allowed"

/-- Reify `s p o` by `i` (RDF 1.1 XML Syntax §7.3). -/
private def reify (i s p o : Term) : P Unit := do
  emit i (.iri rdf.type) (.iri rdf.Statement)
  emit i (.iri rdf.subject) s
  emit i (.iri rdf.predicate) p
  emit i (.iri rdf.object) o

/-- The attributes of a property element, by role. -/
private structure PropAttrs where
  id : Option Attr := none
  nodeID : Option Attr := none
  resource : Option Attr := none
  datatype : Option Attr := none
  parseType : Option Attr := none
  annotation : Option Attr := none
  annotationNodeID : Option Attr := none
  props : Array (String × Attr) := #[]

private def classify (as : Array (String × Attr)) (pos : Nat) : P PropAttrs := do
  let mut r : PropAttrs := {}
  for (i, a) in as do
    if i == rdfI "ID" then r := { r with id := some a }
    else if i == rdfI "nodeID" then r := { r with nodeID := some a }
    else if i == rdfI "resource" then r := { r with resource := some a }
    else if i == rdfI "datatype" then r := { r with datatype := some a }
    else if i == rdfI "parseType" then r := { r with parseType := some a }
    else if i == rdfI "annotation" then r := { r with annotation := some a }
    else if i == rdfI "annotationNodeID" then r := { r with annotationNodeID := some a }
    else if isPropertyAttrIRI i then r := { r with props := r.props.push (i, a) }
    else failAt a.pos s!"attribute <{i}> is not allowed on a property element"
  if r.annotation.isSome && r.annotationNodeID.isSome then
    failAt pos "both rdf:annotation and rdf:annotationNodeID"
  return r

/-- Emit `s p o`, then reify it by `rdf:ID` and annotate it by `rdf:annotation` or
`rdf:annotationNodeID` when given. -/
private def statement (ctx : Ctx) (r : PropAttrs) (s p o : Term) : P Unit := do
  emit s p o
  if let some a := r.id then reify (← idIRI ctx a.value a.pos) s p o
  if let some a := r.annotation then
    emit (.iri (← resolveIRI ctx a.value a.pos)) (.iri rdf.reifies) (.triple s p o)
  if let some a := r.annotationNodeID then
    emit (← nodeIdTerm a.value a.pos) (.iri rdf.reifies) (.triple s p o)

/-- Fail when an attribute not allowed here is given. -/
private def forbid (what : String) (as : List (Option Attr)) : P Unit := do
  for a in as do
    if let some a := a then failAt a.pos s!"attribute {a.name.qname} is not allowed {what}"

mutual

/-- `nodeElement` (§6.2.11), returns the subject. -/
private partial def nodeElement (ctx : Ctx) (n : Node) : P Term := do
  match n with
  | .elem nm attrs _ children pos =>
    let (ctx, as) ← elemCtx ctx attrs
    let iri ← nameIRI nm.iri pos
    unless isNodeElementIRI iri.val do failAt pos s!"<{iri.val}> cannot be a node element"
    let mut subj : Option Term := none
    let mut props : Array (String × Attr) := #[]
    for (i, a) in as do
      if i == rdfI "ID" || i == rdfI "nodeID" || i == rdfI "about" then
        if subj.isSome then failAt a.pos "more than one of rdf:ID, rdf:nodeID and rdf:about"
        if i == rdfI "ID" then subj := some (← idIRI ctx a.value a.pos)
        else if i == rdfI "nodeID" then subj := some (← nodeIdTerm a.value a.pos)
        else subj := some (.iri (← resolveIRI ctx a.value a.pos))
      else if isPropertyAttrIRI i then props := props.push (i, a)
      else failAt a.pos s!"attribute <{i}> is not allowed on a node element"
    let s ← match subj with
      | some s => pure s
      | none => freshNode
    if iri.val != rdfI "Description" then emit s (.iri rdf.type) (.iri iri)
    for (i, a) in props do
      if i == rdf.type.val then emit s (.iri rdf.type) (.iri (← resolveIRI ctx a.value a.pos))
      else emit s (.iri (← nameIRI i a.pos)) (← plainLit ctx a.value a.pos)
    propertyEltList ctx s children
    return s
  | .text _ pos => failAt pos "text where a node element is expected"
  | _ => failAt 0 "expected a node element"

/-- `propertyEltList` (§6.2.13) of subject `s`. -/
private partial def propertyEltList (ctx : Ctx) (s : Term) (children : Array Node) : P Unit := do
  onlyWs children
  let mut li := 1
  for c in children do
    if let .elem .. := c then li ← propertyElt ctx s c li

/-- The node elements of a `nodeElementList` (§6.2.10). -/
private partial def nodeElementList (ctx : Ctx) (children : Array Node) : P (Array Term) := do
  onlyWs children
  let mut out := #[]
  for c in children do
    if let .elem .. := c then out := out.push (← nodeElement ctx c)
  return out

/-- `propertyElt` (§6.2.14) of subject `s`, with the `rdf:li` counter of the parent; returns
the counter after it. -/
private partial def propertyElt (ctx : Ctx) (s : Term) (n : Node) (li : Nat) : P Nat := do
  match n with
  | .elem nm attrs _ children pos =>
    let (ctx, as) ← elemCtx ctx attrs
    let mut iri ← nameIRI nm.iri pos
    let mut li := li
    if iri.val == rdfI "li" then
      iri := rdf.member li
      li := li + 1
    unless isPropertyElementIRI iri.val do failAt pos s!"<{iri.val}> cannot be a property element"
    let p : Term := .iri iri
    let r ← classify as pos
    let elems := children.filter fun | .elem .. => true | _ => false
    match r.parseType with
    | some pt =>
      forbid "with rdf:parseType" [r.nodeID, r.resource, r.datatype]
      if let some (_, a) := r.props[0]? then failAt a.pos s!"attribute {a.name.qname} is not allowed with rdf:parseType"
      match pt.value with
      | "Resource" =>
        let o ← freshNode
        statement ctx r s p o
        propertyEltList ctx o children
      | "Collection" =>
        let items ← nodeElementList ctx children
        let mut cells : Array Term := #[]
        for _ in items do cells := cells.push (← freshNode)
        statement ctx r s p (cells[0]?.getD (.iri rdf.nil))
        for k in [0:cells.size] do
          emit cells[k]! (.iri rdf.first) items[k]!
          emit cells[k]! (.iri rdf.rest) (cells[k + 1]?.getD (.iri rdf.nil))
      | "Triple" =>
        -- RDF 1.2 §6.2.19, under the version gate; without it the element is ignored
        if ctx.level < 2 then return li
        forbid "with rdf:parseType=\"Triple\"" [r.id, r.annotation, r.annotationNodeID]
        onlyWs children
        let some e := elems[0]? | failAt pos "rdf:parseType=\"Triple\" without a node element"
        if elems.size > 1 then failAt pos "rdf:parseType=\"Triple\" with more than one node element"
        let start := (← get).triples.size
        discard <| nodeElement ctx e
        let st ← get
        let inner := (st.triples.extract start st.triples.size).toList.eraseDups
        set { st with triples := st.triples.extract 0 start }
        match inner with
        | [t] => emit s p (.triple t.s t.p t.o)
        | ts => failAt pos s!"rdf:parseType=\"Triple\" gives {ts.length} triples, not one"
      | _ =>
        let lex := canonNodes [] children
        statement ctx r s p (.lit (.typed lex xmlLiteral))
    | none =>
      if elems.isEmpty then
        let text := children.foldl (fun acc c => match c with | .text t _ => acc ++ t | _ => acc) ""
        let hasObjectAttrs := r.resource.isSome || r.nodeID.isSome || !r.props.isEmpty
        if !text.isEmpty && !(isWs text && hasObjectAttrs) then
          -- literalPropertyElt (§6.2.16)
          forbid "on a property element with text" [r.nodeID, r.resource]
          if let some (_, a) := r.props[0]? then failAt a.pos s!"attribute {a.name.qname} is not allowed on a property element with text"
          let o ← match r.datatype with
            | some d =>
              let dt ← resolveIRI ctx d.value d.pos
              match Literal.mk? text dt none with
              | some l => pure (Term.lit l)
              | none => failAt d.pos s!"datatype <{dt.val}> needs a language tag"
            | none => plainLit ctx text pos
          statement ctx r s p o
        else if !hasObjectAttrs then
          -- emptyPropertyElt (§6.2.22) with an empty literal
          let o ← match r.datatype with
            | some d =>
              let dt ← resolveIRI ctx d.value d.pos
              match Literal.mk? "" dt none with
              | some l => pure (Term.lit l)
              | none => failAt d.pos s!"datatype <{dt.val}> needs a language tag"
            | none => plainLit ctx "" pos
          statement ctx r s p o
        else
          -- emptyPropertyElt (§6.2.22) with a resource
          forbid "with rdf:resource, rdf:nodeID or property attributes" [r.datatype]
          if r.resource.isSome && r.nodeID.isSome then failAt pos "both rdf:resource and rdf:nodeID"
          let o ← match r.resource, r.nodeID with
            | some a, _ => pure (Term.iri (← resolveIRI ctx a.value a.pos))
            | _, some a => nodeIdTerm a.value a.pos
            | none, none => freshNode
          for (i, a) in r.props do
            if i == rdf.type.val then emit o (.iri rdf.type) (.iri (← resolveIRI ctx a.value a.pos))
            else emit o (.iri (← nameIRI i a.pos)) (← plainLit ctx a.value a.pos)
          statement ctx r s p o
      else
        -- resourcePropertyElt (§6.2.15)
        forbid "on a property element with a node element" [r.nodeID, r.resource, r.datatype]
        if let some (_, a) := r.props[0]? then failAt a.pos s!"attribute {a.name.qname} is not allowed on a property element with a node element"
        onlyWs children
        if elems.size > 1 then failAt pos "a property element with more than one node element"
        let o ← nodeElement ctx elems[0]!
        statement ctx r s p o
    return li
  | _ => return li

end

/-- `doc` (§6.2.8): `rdf:RDF` with its node elements, or a single node element. -/
private def doc (base : String) (root : Node) : P Unit := do
  let ctx : Ctx := { base }
  match root with
  | .elem nm attrs _ children _ =>
    if nm.iri == rdfI "RDF" then
      let (ctx, as) ← elemCtx ctx attrs
      for (i, a) in as do
        unless i.startsWith itsNS do failAt a.pos s!"attribute <{i}> is not allowed on rdf:RDF"
      discard <| nodeElementList ctx children
    else discard <| nodeElement ctx root
  | _ => failAt 0 "expected an element"

private def isGen (b : BlankNode) : Bool := b.label.startsWith "\x00"

/-- The labels of the document's own blank nodes in a term, inside triple terms too. -/
private def docLabels (acc : Std.HashSet String) : Term → Std.HashSet String
  | .bnode b => if isGen b then acc else acc.insert b.label
  | .triple s p o => docLabels (docLabels (docLabels acc s) p) o
  | _ => acc

private abbrev Ren := StateM (Std.HashMap String String × Nat)

/-- Rename the generated blank nodes of a term, inside triple terms too. -/
private def renameTerm (used : Std.HashSet String) : Term → Ren Term
  | .bnode b =>
    if isGen b then do
      let (names, next) ← get
      match names[b.label]? with
      | some n => return .bnode ⟨n⟩
      | none =>
        let mut k := next
        while used.contains s!"genid{k}" do k := k + 1
        let n := s!"genid{k}"
        set (names.insert b.label n, k + 1)
        return .bnode ⟨n⟩
    else return .bnode b
  | .triple s p o => do
    return .triple (← renameTerm used s) (← renameTerm used p) (← renameTerm used o)
  | t => return t

/-- Rename generated blank nodes to `genidN`, avoiding every label of the document. -/
private def renameFresh (ts : Array Triple) : Array Triple := Id.run do
  let used : Std.HashSet String := ts.foldl (init := {}) fun acc t => [t.s, t.p, t.o].foldl docLabels acc
  let go : Ren (Array Triple) := ts.mapM fun t => do
    return ⟨← renameTerm used t.s, ← renameTerm used t.p, ← renameTerm used t.o⟩
  return (go.run ({}, 1)).1

-- @tg: implements:: [[openspec:rdf-xml#RDF XML parsing]]
-- @tg: implements:: [[openspec:rdf-xml#RDF 1.2 additions to RDF XML]]
/-- Parse an RDF/XML document (RDF 1.1 XML Syntax §7, with the RDF 1.2 productions) into its
triples, relative IRIs resolved against `xml:base` or `base`. Errors carry line and column. -/
@[no_expose] def parseTriples (src : String) (base : String := "") : Except ParseError (Array Triple) :=
  match Xml.parseDocument src with
  | .error e => .error e
  | .ok d =>
    match (doc base d.root).run {} with
    | .ok ((), st) => .ok (renameFresh st.triples)
    | .error (pos, msg) =>
      let (line, col) := d.position pos
      .error { line, col, msg }

-- @tg: implements:: [[openspec:rdf-xml#RDF XML W3C conformance]]
/-- Parse an RDF/XML document into a graph. -/
def parse (src : String) (base : String := "") : Except ParseError Graph :=
  (parseTriples src base).map fun ts => Graph.ofList ts.toList

end LeanRDF.RdfXml
