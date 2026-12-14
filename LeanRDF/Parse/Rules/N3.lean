module
public import LeanRDF.Parse.Turtle.Parser
public import LeanRDF.Entailment.Rule
public import LeanRDF.Parse.NTriples.Serializer

@[expose] public section

/-!
# Domain rules in an N3 subset

A domain-rules file is a sequence of `@prefix` and `@base` directives and rules, each rule named
by a `# name: NAME` comment on a line before it:

```
@prefix ex:   <http://example.org/> .
@prefix math: <http://www.w3.org/2000/10/swap/math#> .

# name: nda-holder
{ ?x a ex:Contractor . ?x ex:signed ?n . ?n ex:status ex:Active . } => { ?x a ex:NDAHolder . } .
```

The body and the head are read by the Turtle parser, with every variable `?v` written as the IRI
`<urn:leanrdf:var:v>` and turned back into a variable afterwards; so prefixed names, `a`,
literals, numbers and triple terms are Turtle's. A body triple whose predicate is one of the N3
comparisons `math:lessThan`, `math:notGreaterThan`, `math:equalTo`, `math:notEqualTo`,
`math:notLessThan`, `math:greaterThan` is a value-comparison guard (`Guard.valueCompare`) between
two variables or literals, not a pattern.

A rule has exactly one head triple. Blank nodes are rejected everywhere: a blank node in a head
would be an existential, which a Horn rule cannot state. A rule is rejected when a variable of
its head or of a comparison does not occur in a body pattern (an unsafe rule). Errors carry the
line and column of the source. At most `maxRules` rules of at most `maxBody` body triples are
read, and triple terms nest at most `maxDepth` deep, as in the other parsers.
-/

namespace LeanRDF.DomainRules

open NTriples (ParseError)

/-- The IRI prefix variables are written with while the Turtle parser reads a rule. -/
def varNS : String := "urn:leanrdf:var:"

/-- The N3 math namespace of the comparisons. -/
def mathNS : String := "http://www.w3.org/2000/10/swap/math#"

/-- The most rules a file may hold. -/
def maxRules : Nat := 10000

/-- The most body triples (patterns and comparisons) a rule may have. -/
def maxBody : Nat := 64

/-- The comparison of an N3 math builtin. -/
def cmpOfLocal? : String → Option CmpOp
  | "lessThan" => some .lt
  | "notGreaterThan" => some .le
  | "equalTo" => some .eq
  | "notEqualTo" => some .ne
  | "notLessThan" => some .ge
  | "greaterThan" => some .gt
  | _ => none

/-- The N3 math builtin of a comparison, for rendering. -/
def cmpN3 : CmpOp → String
  | .lt => "lessThan" | .le => "notGreaterThan" | .eq => "equalTo" | .ne => "notEqualTo"
  | .ge => "notLessThan" | .gt => "greaterThan"

/-! ## Positions -/

/-- Line and column, from 1, of a character offset. -/
def position (cs : Array Char) (off : Nat) : Nat × Nat := Id.run do
  let mut line := 1
  let mut col := 1
  for i in [0:min off cs.size] do
    if cs[i]! == '\n' then line := line + 1; col := 1 else col := col + 1
  return (line, col)

/-- The character offset of a line and column, from 1. -/
def offsetOf (cs : Array Char) (line col : Nat) : Nat := Id.run do
  let mut l := 1
  let mut i := 0
  while l < line && i < cs.size do
    if cs[i]! == '\n' then l := l + 1
    i := i + 1
  return i + (col - 1)

/-- A text built from pieces of the source and substitutions, with the source offset of the
start of every piece, so that an error in it is reported where it is in the source. -/
structure Chunk where
  text : Array Char := #[]
  marks : Array (Nat × Nat) := #[]

/-- Append the source characters `[a, b)`. -/
def Chunk.copy (k : Chunk) (cs : Array Char) (a b : Nat) : Chunk :=
  { text := k.text ++ cs.extract a b, marks := k.marks.push (k.text.size, a) }

/-- Append text that stands for the source from offset `at_`. -/
def Chunk.put (k : Chunk) (s : String) (at_ : Nat) : Chunk :=
  { text := k.text ++ s.toList.toArray, marks := k.marks.push (k.text.size, at_) }

/-- The source offset of a chunk offset. -/
def Chunk.source (k : Chunk) (off : Nat) : Nat :=
  match k.marks.toList.reverse.find? (·.1 ≤ off) with
  | some (c, s) => s + (off - c)
  | none => 0

/-- A parse error at a source offset. -/
def errAt (cs : Array Char) (off : Nat) (msg : String) : ParseError :=
  let (line, col) := position cs off
  { line, col, msg }

/-! ## Scanning -/

def isVarChar (c : Char) : Bool := c.isAlphanum || c == '_'

def isNameChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '-' || c == '.' || c == ':' || c == '/' || c == '#'

/-- Skip a string literal starting at `i` (at its opening quote); the offset after it. -/
def skipString (cs : Array Char) (i : Nat) : Except ParseError Nat := do
  let q := cs[i]!
  let long := cs[i+1]? == some q && cs[i+2]? == some q
  let mut j := if long then i + 3 else i + 1
  let mut fuel := cs.size
  while fuel > 0 do
    fuel := fuel - 1
    if j ≥ cs.size then throw (errAt cs i "unterminated string")
    let c := cs[j]!
    if c == '\\' then j := j + 2
    else if c == q then
      if !long then return j + 1
      else if cs[j+1]? == some q && cs[j+2]? == some q then return j + 3
      else j := j + 1
    else if !long && (c == '\n' || c == '\r') then throw (errAt cs j "line break in a string")
    else j := j + 1
  throw (errAt cs i "unterminated string")

/-- Scan a `{ … }` block whose `{` is at `i`: the chunk of its content with variables
substituted, and the offset after the `}`. -/
def scanBlock (cs : Array Char) (i : Nat) : Except ParseError (Chunk × Nat) := do
  let mut k : Chunk := {}
  let mut seg := i + 1
  let mut j := i + 1
  let mut fuel := cs.size
  while fuel > 0 do
    fuel := fuel - 1
    if j ≥ cs.size then throw (errAt cs i "unclosed {")
    let c := cs[j]!
    if c == '}' then
      k := k.copy cs seg j
      -- a last triple may omit its dot, as in N3 formulas
      let body := String.ofList (cs.extract (i + 1) j).toList
      let t := body.trimAscii.toString
      if !t.isEmpty && !t.endsWith "." then k := k.put " ." j
      return (k, j + 1)
    else if c == '{' then throw (errAt cs j "nested formulas are not supported")
    else if c == '"' || c == '\'' then j ← skipString cs j
    else if c == '<' then
      if cs[j+1]? == some '<' then j := j + 2
      else
        let mut e := j + 1
        while e < cs.size && cs[e]! != '>' && cs[e]! != '\n' do e := e + 1
        if e ≥ cs.size || cs[e]! != '>' then throw (errAt cs j "unterminated IRI")
        j := e + 1
    else if c == '#' then
      while j < cs.size && cs[j]! != '\n' do j := j + 1
    else if c == '?' then
      let mut e := j + 1
      while e < cs.size && isVarChar cs[e]! do e := e + 1
      if e == j + 1 then throw (errAt cs j "a variable needs a name: ?name")
      let name := String.ofList (cs.extract (j + 1) e).toList
      k := (k.copy cs seg j).put ("<" ++ varNS ++ name ++ ">") j
      seg := e
      j := e
    else j := j + 1
  throw (errAt cs i "unclosed {")

/-- Skip white space and comments; the pending rule name of a `# name:` comment, if any. -/
def skipSpace (cs : Array Char) (i : Nat) (name : Option (String × Nat)) :
    Except ParseError (Nat × Option (String × Nat)) := do
  let mut j := i
  let mut nm := name
  let mut fuel := cs.size + 1
  while fuel > 0 do
    fuel := fuel - 1
    if j ≥ cs.size then return (j, nm)
    let c := cs[j]!
    if c == ' ' || c == '\t' || c == '\n' || c == '\r' then j := j + 1
    else if c == '#' then
      let mut e := j
      while e < cs.size && cs[e]! != '\n' do e := e + 1
      let line := (String.ofList (cs.extract (j + 1) e).toList).trimAscii.toString
      if line.startsWith "name:" then
        let n := (line.drop 5).toString.trimAscii.toString
        if n.isEmpty || !n.all isNameChar then
          throw (errAt cs j s!"a rule name is letters, digits and _ - . : / #, not {n}")
        nm := some (n, j)
      j := e
    else return (j, nm)
  return (j, nm)

/-- Read a directive at `i` (`@prefix …` or `@base …`, up to its final `.`): the offset after it. -/
def scanDirective (cs : Array Char) (i : Nat) : Except ParseError Nat := do
  let word := String.ofList (cs.extract i (i + 7)).toList
  unless word.startsWith "@prefix" || word.startsWith "@base" do
    throw (errAt cs i "expected @prefix, @base or a rule")
  let mut j := i
  let mut fuel := cs.size
  while fuel > 0 do
    fuel := fuel - 1
    if j ≥ cs.size then throw (errAt cs i "a directive ends with .")
    let c := cs[j]!
    if c == '<' then
      while j < cs.size && cs[j]! != '>' do j := j + 1
      j := j + 1
    else if c == '.' then return j + 1
    else if c == '\n' || c == '{' then throw (errAt cs i "a directive ends with . on its line")
    else j := j + 1
  throw (errAt cs i "a directive ends with .")

/-! ## Terms and rules -/

/-- A term of a parsed block as a pattern: the IRIs of `varNS` are variables. -/
def toPat : Term → Except String Pat
  | .iri i =>
    if i.val.startsWith varNS then .ok (.var (i.val.drop varNS.length).toString) else .ok (.const (.iri i))
  | .bnode _ =>
    .error "blank nodes are not allowed in domain rules: use a variable in a body, and a named term in a head (a rule has no existentials)"
  | .lit l => .ok (.const (.lit l))
  | .triple s p o => do return .triple (← toPat s) (← toPat p) (← toPat o)

/-- A comparison argument: a variable or a literal. -/
def toGArg : Term → Except String GArg
  | .iri i => if i.val.startsWith varNS then .ok (.var (i.val.drop varNS.length).toString)
    else .error s!"a comparison compares variables and literals, not <{i.val}>"
  | .lit l => .ok (.lit l)
  | _ => .error "a comparison compares variables and literals"

/-- A body triple: a comparison guard or a pattern. -/
def bodyItem (t : Triple) : Except String (TPat ⊕ Guard) := do
  match t.p with
  | .iri i =>
    if i.val.startsWith mathNS then
      match cmpOfLocal? (i.val.drop mathNS.length).toString with
      | some op => return .inr (.valueCompare op (← toGArg t.s) (← toGArg t.o))
      | none => throw s!"unsupported builtin <{i.val}>: the comparisons are math:lessThan, math:notGreaterThan, math:equalTo, math:notEqualTo, math:notLessThan and math:greaterThan"
    else return .inl ⟨← toPat t.s, ← toPat t.p, ← toPat t.o⟩
  | _ => return .inl ⟨← toPat t.s, ← toPat t.p, ← toPat t.o⟩

/-- Parse a block's chunk with the directives in front of it. -/
def parseChunk (cs : Array Char) (pre k : Chunk) (maxDepth : Nat) :
    Except ParseError (Array Triple) :=
  let all : Chunk := { text := pre.text ++ k.text,
                       marks := pre.marks ++ k.marks.map fun (c, s) => (c + pre.text.size, s) }
  match Turtle.parseTriples (String.ofList all.text.toList) "" maxDepth with
  | .ok ts => .ok ts
  | .error e =>
    let off := offsetOf all.text e.line e.col
    .error (errAt cs (all.source off) e.msg)

/-- The variables of a guard's arguments. -/
def guardVars : Guard → List String := Guard.vars

/-- Build a rule from its parsed body and head; `.error` names what is wrong. -/
def mkRule (name : String) (body head : Array Triple) : Except String Rule := do
  if body.size > maxBody then throw s!"rule {name}: more than {maxBody} body triples"
  let items ← body.toList.mapM bodyItem
  let pats := items.filterMap fun | .inl p => some p | .inr _ => none
  let guards := items.filterMap fun | .inr g => some g | .inl _ => none
  let h ← match head.toList with
    | [t] => match bodyItem t with
      | .ok (.inl p) => pure p
      | .ok (.inr _) => throw s!"rule {name}: a comparison is not a conclusion"
      | .error e => throw s!"rule {name}: {e}"
    | [] => throw s!"rule {name}: a rule has one head triple, and this one has none"
    | _ => throw s!"rule {name}: a rule has one head triple; write one rule per conclusion"
  let bvars := pats.flatMap TPat.vars
  for v in h.vars do
    unless bvars.contains v do
      throw s!"unsafe rule {name}: the head variable ?{v} does not occur in a body pattern"
  for g in guards do
    for v in guardVars g do
      unless bvars.contains v do
        throw s!"unsafe rule {name}: the comparison variable ?{v} does not occur in a body pattern"
  return { name, body := pats, head := h, guards }

/-- The names no domain rule may take: `fact`, which names the data in certificates. -/
def reservedNames : List String := ["fact"]

-- @tg: implements:: [[openspec:domain-rules#Rule syntax]]
/-- Parse a domain-rules file into its rules, in file order. -/
def parse (src : String) (maxDepth : Nat := NTriples.defaultMaxTermDepth) :
    Except ParseError (List Rule) := do
  let cs := src.toList.toArray
  if src.contains '\x00' then throw (errAt cs 0 "a NUL character")
  if (src.splitOn varNS).length > 1 then
    throw (errAt cs 0 s!"the IRI prefix {varNS} is reserved for variables")
  let mut pre : Chunk := {}
  let mut rules : Array Rule := #[]
  let mut i := 0
  let mut name : Option (String × Nat) := none
  let mut fuel := cs.size + 1
  while fuel > 0 do
    fuel := fuel - 1
    let (j, nm) ← skipSpace cs i name
    i := j
    name := nm
    if i ≥ cs.size then break
    let c := cs[i]!
    if c == '@' then
      let e ← scanDirective cs i
      pre := (pre.copy cs i e).put "\n" e
      i := e
    else if c == '{' then
      let start := i
      let some (n, _) := name
        | throw (errAt cs i "a rule needs a name: write # name: NAME on a line before it")
      name := none
      if rules.size ≥ maxRules then throw (errAt cs i s!"more than {maxRules} rules")
      let (bk, e) ← scanBlock cs i
      let (j, _) ← skipSpace cs e none
      unless cs[j]? == some '=' && cs[j+1]? == some '>' do throw (errAt cs j "expected =>")
      let (j, _) ← skipSpace cs (j + 2) none
      unless cs[j]? == some '{' do throw (errAt cs j "expected { after =>")
      let (hk, e) ← scanBlock cs j
      let (j, _) ← skipSpace cs e none
      unless cs[j]? == some '.' do throw (errAt cs j "a rule ends with .")
      i := j + 1
      let body ← parseChunk cs pre bk maxDepth
      let head ← parseChunk cs pre hk maxDepth
      let r ← match mkRule n body head with
        | .ok r => pure r
        | .error e => throw (errAt cs start e)
      if (reservedNames.contains r.name) then
        throw (errAt cs start s!"the rule name {r.name} is reserved")
      if rules.any (·.name == r.name) then
        throw (errAt cs start s!"the rule name {r.name} is used twice")
      rules := rules.push r
    else throw (errAt cs i "expected @prefix, @base or a rule")
  return rules.toList

/-- Check domain rules against the rules of a regime: no domain rule may take the name of one,
since a certificate names the rule of each node. -/
def checkNames (regime : List Rule) (R : List Rule) : Except String Unit :=
  match R.find? fun r => regime.any (·.name == r.name) || reservedNames.contains r.name with
  | some r => .error s!"the domain rule {r.name} has the name of a rule of the regime"
  | none => .ok ()

/-! ## Rendering -/

/-- A pattern in N3: variables as `?v`, constants in N-Triples syntax. -/
def renderPat : Pat → String
  | .var n => "?" ++ n
  | .const t => t.toNTriples
  | .triple s p o => "<<( " ++ renderPat s ++ " " ++ renderPat p ++ " " ++ renderPat o ++ " )>>"

def renderGArg : GArg → String
  | .var n => "?" ++ n
  | .lit l => (Term.lit l).toNTriples

/-- A rule in the N3 subset, with full IRIs: what `parse` reads back to the same rule. -/
def renderRule (r : Rule) : String :=
  let tp (b : TPat) := renderPat b.s ++ " " ++ renderPat b.p ++ " " ++ renderPat b.o ++ " ."
  let gd : Guard → String
    | .valueCompare op a b => renderGArg a ++ " <" ++ mathNS ++ cmpN3 op ++ "> " ++ renderGArg b ++ " ."
    | _ => ""
  "# name: " ++ r.name ++ "\n{ " ++ " ".intercalate (r.body.map tp ++ r.guards.map gd) ++
    " } => { " ++ tp r.head ++ " } .\n"

end LeanRDF.DomainRules
