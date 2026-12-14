module
public import LeanRDF.Entailment.Rule
public import LeanRDF.Entailment.Clash
public import LeanRDF.Parse.NTriples.Serializer

@[expose] public section

/-!
# List rule templates

A rule whose premise is an `rdf:List` has one body pattern per list node, so it is a family of
rules, one per length. A `ListTemplate` is that family as data: patterns before the list, the
list itself, patterns after it (some repeated for every member), and a head. For a length `n`
and a selection (`whole`, `each i` or `pair i j`), `ListTemplate.instance n s` is an ordinary
`Rule`, and `ListClashTemplate.instance n s` an ordinary `ClashRule`, so the checker, its
soundness theorem and the Elpi code generator apply to the instances unchanged.

Indexed variables are spelled `x ++ sep ++ toString k` (`ListBody.ivar`), so `?l#3` with the
default separator `#` (`idxVar`). The list of length `n ≥ 1` is matched node by node down to
`rdf:nil` (`listPats`): a partial list does not denote a sequence, so a rule over one would be
unsound.
-/

namespace LeanRDF

open Vocab

/-- How a template's instances at one length are selected: one instance (`whole`), one per
member (`each`), or one per ordered pair of members (`pair`). -/
inductive SelKind where
  | whole | each | pair
  deriving DecidableEq, Repr

/-- One instance's selection: the members `i` (and `j`) the head or the pair premises name. -/
inductive Selection where
  | whole
  | each (i : Nat)
  | pair (i j : Nat)
  deriving DecidableEq, Repr

/-- The index of an indexed variable in a template pattern: the member or step `k` of a repeated
pattern, `k - 1`, `k + 1`, the selected `i` and `j`, the length `n`, or a number. -/
inductive Ix where
  | k | prev | next | i | j | last
  | num (m : Nat)
  deriving DecidableEq, Repr

/-- A position of a template pattern: a plain variable, an indexed variable, or a constant. -/
inductive LPos where
  | var (n : String)
  | idx (base : String) (ix : Ix)
  | const (t : Term)
  deriving DecidableEq, Repr

/-- A template triple pattern. -/
structure LPat where
  s : LPos
  p : LPos
  o : LPos
  deriving DecidableEq, Repr

/-- A part of the body after the list: one pattern, or patterns repeated for `k = 1..n`. -/
inductive LItem where
  | one (b : LPat)
  | each (bs : List LPat)
  deriving DecidableEq, Repr

/-- The values of the indices of one instance. -/
structure Env where
  n : Nat
  k : Nat := 0
  i : Nat := 0
  j : Nat := 0

/-- The value of an index. -/
def Ix.eval (e : Env) : Ix → Nat
  | .k => e.k
  | .prev => e.k - 1
  | .next => e.k + 1
  | .i => e.i
  | .j => e.j
  | .last => e.n
  | .num m => m

/-- The default spelling of an indexed variable: `x#k`. Names with `#` never occur in a static
rule. -/
def idxVar (x : String) (k : Nat) : String := x ++ "#" ++ toString k

-- @tg: implements:: [[openspec:owl-rl#List rule templates]]
/-- The shape shared by derivation and clash templates: the base names of the list nodes and
members, the separator of indexed names, the patterns before the list, the patterns after it,
and the selection kind. -/
structure ListBody where
  node : String := "l"
  elem : String := "e"
  sep : String := "#"
  fixed : List LPat
  after : List LItem := []
  sel : SelKind
  deriving DecidableEq, Repr

-- @tg: implements:: [[openspec:owl-rl#List rule templates]]
/-- A derivation rule over a list, for every length: a name, the shape and a head. -/
structure ListTemplate extends ListBody where
  name : String
  head : LPat
  deriving DecidableEq, Repr

-- @tg: implements:: [[openspec:owl-rl#List rule templates]]
/-- A clash rule over a list, for every length: a name and the shape. -/
structure ListClashTemplate extends ListBody where
  name : String
  deriving DecidableEq, Repr

namespace ListBody

variable (t : ListBody)

/-- The indexed variable `x` at `k`: `x ++ sep ++ toString k`. -/
def ivar (x : String) (k : Nat) : String := x ++ t.sep ++ toString k

/-- The pattern position of a template position in an instance. -/
def resPos (e : Env) : LPos → Pat
  | .var n => .var n
  | .idx b ix => .var (t.ivar b (ix.eval e))
  | .const c => .const c

/-- The triple pattern of a template pattern in an instance. -/
def res (e : Env) (b : LPat) : TPat := ⟨t.resPos e b.s, t.resPos e b.p, t.resPos e b.o⟩

/-- The node `k` of the list. -/
def nodeP (k : Nat) : Pat := .var (t.ivar t.node k)

/-- The member `k` of the list. -/
def elemP (k : Nat) : Pat := .var (t.ivar t.elem k)

/-- The list from node `m`, `n` nodes long, down to `rdf:nil`: each node's `rdf:first`, then its
`rdf:rest`. -/
def listFrom (m : Nat) : Nat → List TPat
  | 0 => []
  | 1 => [⟨t.nodeP m, .const (.iri rdf.first), t.elemP m⟩,
          ⟨t.nodeP m, .const (.iri rdf.rest), .const (.iri rdf.nil)⟩]
  | n + 2 => ⟨t.nodeP m, .const (.iri rdf.first), t.elemP m⟩ ::
      ⟨t.nodeP m, .const (.iri rdf.rest), t.nodeP (m + 1)⟩ :: listFrom (m + 1) (n + 1)

/-- The list of length `n`, from node 1. -/
def listPats (n : Nat) : List TPat := t.listFrom 1 n

/-- The patterns of an item after the list. -/
def expand (e : Env) : LItem → List TPat
  | .one b => [t.res e b]
  | .each bs => (List.range e.n).flatMap fun k => bs.map (t.res { e with k := k + 1 })

/-- The index values of the instance for length `n` and selection `s`. -/
def env (n : Nat) : Selection → Env
  | .whole => { n }
  | .each i => { n, i }
  | .pair i j => { n, i, j }

/-- The body of the instance for length `n` and selection `s`: the patterns before the list,
the list, and the patterns after it. -/
def body (n : Nat) (s : Selection) : List TPat :=
  t.fixed.map (t.res (env n s)) ++ t.listPats n ++ t.after.flatMap (t.expand (env n s))

end ListBody

/-- The selections of a kind at length `n`; none at length 0, which is not a list a template
reads. -/
def SelKind.selections : SelKind → Nat → List Selection
  | _, 0 => []
  | .whole, _ + 1 => [.whole]
  | .each, n + 1 => (List.range (n + 1)).map fun a => .each (a + 1)
  | .pair, n + 1 => (List.range (n + 1)).flatMap fun a =>
      ((List.range (n + 1)).filter (a < ·)).map fun b => .pair (a + 1) (b + 1)

/-- The suffix of an instance name: `-n`, `-n-i` or `-n-i-j`. -/
def Selection.suffix (n : Nat) : Selection → String
  | .whole => "-" ++ toString n
  | .each i => "-" ++ toString n ++ "-" ++ toString i
  | .pair i j => "-" ++ toString n ++ "-" ++ toString i ++ "-" ++ toString j

namespace ListTemplate

variable (t : ListTemplate)

/-- The selections of the template at length `n`. -/
def selections (n : Nat) : List Selection := t.sel.selections n

/-- The instance for length `n` and selection `s`: a rule named `name-n`, `name-n-i` or
`name-n-i-j`, without guards. -/
def «instance» (n : Nat) (s : Selection) : Rule :=
  { name := t.name ++ s.suffix n, body := t.body n s,
    head := t.res (ListBody.env n s) t.head }

end ListTemplate

namespace ListClashTemplate

variable (t : ListClashTemplate)

/-- The selections of the template at length `n`. -/
def selections (n : Nat) : List Selection := t.sel.selections n

/-- The clash rule for length `n` and selection `s`. -/
def «instance» (n : Nat) (s : Selection) : ClashRule :=
  { name := t.name ++ s.suffix n, body := t.body n s }

end ListClashTemplate

/-! ## Selections -/

theorem SelKind.mem_whole {n : Nat} {s : Selection} (h : s ∈ SelKind.whole.selections n) :
    s = .whole ∧ 0 < n := by
  cases n with
  | zero => simp [SelKind.selections] at h
  | succ n => simp only [SelKind.selections, List.mem_singleton] at h; exact ⟨h, by omega⟩

theorem SelKind.mem_each {n : Nat} {s : Selection} (h : s ∈ SelKind.each.selections n) :
    ∃ i, s = .each i ∧ 1 ≤ i ∧ i ≤ n := by
  cases n with
  | zero => simp [SelKind.selections] at h
  | succ n =>
    simp only [SelKind.selections, List.mem_map, List.mem_range] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact ⟨a + 1, rfl, by omega, by omega⟩

theorem SelKind.mem_pair {n : Nat} {s : Selection} (h : s ∈ SelKind.pair.selections n) :
    ∃ i j, s = .pair i j ∧ 1 ≤ i ∧ i < j ∧ j ≤ n := by
  cases n with
  | zero => simp [SelKind.selections] at h
  | succ n =>
    simp only [SelKind.selections, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_filter, decide_eq_true_eq] at h
    obtain ⟨a, ha, b, ⟨hb, hab⟩, rfl⟩ := h
    exact ⟨a + 1, b + 1, rfl, by omega, by omega, by omega⟩

/-! ## Rendering, for the rules digest -/

/-- An index: `k`, `(k-1)`, `(k+1)`, `i`, `j`, `n` or a number. -/
def Ix.render : Ix → String
  | .k => "k" | .prev => "(k-1)" | .next => "(k+1)" | .i => "i" | .j => "j" | .last => "n"
  | .num m => toString m

/-- A template position: `?x`, `?x#k` (with the template's separator), or a constant in
N-Triples syntax. -/
def LPos.render (sep : String) : LPos → String
  | .var n => "?" ++ n
  | .idx b ix => "?" ++ b ++ sep ++ ix.render
  | .const t => t.toNTriples

/-- A template pattern. -/
def LPat.render (sep : String) (b : LPat) : String :=
  b.s.render sep ++ " " ++ b.p.render sep ++ " " ++ b.o.render sep

/-- An item after the list: a pattern, or `each[ … ]` for patterns repeated per member. -/
def LItem.render (sep : String) : LItem → String
  | .one b => b.render sep
  | .each bs => "each[ " ++ " , ".intercalate (bs.map (LPat.render sep)) ++ " ]"

/-- A selection kind. -/
def SelKind.render : SelKind → String
  | .whole => "whole" | .each => "each" | .pair => "pair"

/-- The shape: selection, naming, the patterns before the list, the list, the items after it. -/
def ListBody.render (t : ListBody) : String :=
  "sel=" ++ t.sel.render ++ " node=" ++ t.node ++ " elem=" ++ t.elem ++ " sep=\"" ++ t.sep ++
    "\" : " ++ " , ".intercalate (t.fixed.map (LPat.render t.sep)) ++ " , LIST[?" ++ t.node ++
    t.sep ++ "1 ; ?" ++ t.elem ++ t.sep ++ "1 .. ?" ++ t.elem ++ t.sep ++ "n] , " ++
    " , ".intercalate (t.after.map (LItem.render t.sep))

/-- A derivation template as one line: `template NAME: shape => head`. -/
def ListTemplate.render (t : ListTemplate) : String :=
  "template " ++ t.name ++ ": " ++ t.toListBody.render ++ " => " ++ t.head.render t.sep ++ "\n"

/-- A clash template as one line: `clash-template NAME: shape`. -/
def ListClashTemplate.render (t : ListClashTemplate) : String :=
  "clash-template " ++ t.name ++ ": " ++ t.toListBody.render ++ "\n"

end LeanRDF
