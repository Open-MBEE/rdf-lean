module
public import Std.Data.HashSet
public import LeanRDF.Semantics.Entails
public import LeanRDF.Semantics.Xsd

@[expose] public section

/-!
# Model presentations

A countermodel cannot be a finite interpretation: `IT` and the literal value maps are injective,
so once `IR` has two elements the carrier is infinite, and the RDF and RDFS conditions quantify
over every `rdf:_n` and every literal. A `Presentation` is a finite description of an infinite
interpretation instead. Its carrier is the free type `CDom`, and every element has a *sort*:
- `base i` has sort `i`;
- a literal has the sort of its override, or the default sort of its kind;
- every triple term has the triple sort.

IR, IP and `IEXT` are read off finite tables over sorts, so a condition over all elements holds
when its sort-level form holds over the finitely many sorts (`LeanRDF.Model.Lift`).
-/

namespace LeanRDF.Model

open Vocab

/-! ## Two lemmas about strings -/

private theorem upper_shift (v : UInt32) (h : v ≥ 'A'.val ∧ v ≤ 'Z'.val) :
    ¬ (v + ('a'.val - 'A'.val) ≥ 'A'.val ∧ v + ('a'.val - 'A'.val) ≤ 'Z'.val) := by
  obtain ⟨h1, h3⟩ := h
  have e1 : ('A'.val : UInt32) = 65 := rfl
  have e2 : ('a'.val : UInt32) = 97 := rfl
  have e3 : ('Z'.val : UInt32) = 90 := rfl
  rw [e1] at h1; rw [e3] at h3; rw [e1, e2, e3]
  simp only [UInt32.le_iff_toNat_le, UInt32.toNat_add] at *
  simp at *
  omega

/-- Lowercasing a character twice is lowercasing it once. -/
theorem char_toLower_toLower (c : Char) : c.toLower.toLower = c.toLower := by
  unfold Char.toLower
  by_cases h : c.val ≥ 'A'.val ∧ c.val ≤ 'Z'.val
  · simp only [h, and_self, dite_true]
    exact dite_eq_right_iff.mpr (fun hc => absurd hc (upper_shift c.val h))
  · simp only [h, dite_false]

/-- Lowercasing a string twice is lowercasing it once. -/
theorem toLower_toLower (s : String) : s.toLower.toLower = s.toLower := by
  apply String.toList_inj.1
  simp only [String.toLower, String.toList_map, List.map_map]
  congr 1
  funext c
  exact char_toLower_toLower c

/-- The IRIs that may be container membership properties: those starting with `rdf:_`. Every
`rdf:_n` is one (`isMemberIri_member`); the converse is not needed. -/
def isMemberIri (i : IRI) : Bool :=
  i.val.toList.take (rdfNS ++ "_").toList.length == (rdfNS ++ "_").toList

theorem isMemberIri_member (n : Nat) : isMemberIri (rdf.member n) = true := by
  unfold isMemberIri
  have hv : (rdf.member n).val = rdfNS ++ "_" ++ toString n := by
    show rdfNS ++ ("_" ++ toString n) = _
    rw [String.append_assoc]
  rw [hv, String.toList_append (s := rdfNS ++ "_"), List.take_left' rfl]
  exact beq_self_eq_true _

/-! ## Lists -/

/-- The first value of a key in an association list belongs to the list. -/
theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β}
    (h : l.lookup a = some b) : (a, b) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons p l ih =>
    obtain ⟨k, v⟩ := p
    simp only [List.lookup] at h
    split at h
    · rename_i hk
      have : a = k := by simpa using hk
      subst this; cases h; exact .head _
    · exact .tail _ (ih h)

/-- A list without repetitions, keeping the last occurrence. -/
def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ dedup xs then dedup xs else x :: dedup xs

theorem mem_dedup {α : Type} [DecidableEq α] {l : List α} : ∀ {a : α}, a ∈ dedup l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons x xs ih =>
    intro a
    unfold dedup
    split
    · rename_i hx
      rw [ih, List.mem_cons]
      exact ⟨.inr, fun h => h.elim (fun e => e ▸ ih.1 hx) id⟩
    · rw [List.mem_cons, ih, List.mem_cons]

/-- `dedup` through a hash set of the elements seen: the same list (`dedupX_eq`), in linear
time. -/
def dedupX {α : Type} [DecidableEq α] [Hashable α] (l : List α) : List α :=
  (l.foldr (fun x (acc : List α × Std.HashSet α) =>
    if acc.2.contains x then acc else (x :: acc.1, acc.2.insert x)) ([], ∅)).1

theorem dedupX_foldr {α : Type} [DecidableEq α] [Hashable α] (l : List α) :
    let r := l.foldr (fun x (acc : List α × Std.HashSet α) =>
      if acc.2.contains x then acc else (x :: acc.1, acc.2.insert x)) ([], ∅)
    r.1 = dedup l ∧ ∀ y, r.2.contains y = true ↔ y ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons x xs ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [List.foldr_cons]
    generalize xs.foldr _ _ = r at h1 h2
    by_cases hx : x ∈ xs
    · have hc : r.2.contains x = true := (h2 x).2 hx
      have hd : x ∈ dedup xs := mem_dedup.2 hx
      simp only [hc, ite_true, dedup, hd, h1, true_and, List.mem_cons]
      intro y
      rw [h2 y]
      exact ⟨.inr, fun h => h.elim (fun e => e ▸ hx) id⟩
    · have hc : r.2.contains x = false := by
        cases h : r.2.contains x
        · rfl
        · exact absurd ((h2 x).1 h) hx
      have hd : x ∉ dedup xs := fun h => hx (mem_dedup.1 h)
      simp only [hc, Bool.false_eq_true, ite_false, dedup, hd, h1, true_and, List.mem_cons,
        Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
      intro y
      rw [h2 y]
      exact ⟨fun h => h.elim (fun e => .inl e.symm) .inr, fun h => h.elim (fun e => .inl e.symm) .inr⟩

theorem dedupX_eq {α : Type} [DecidableEq α] [Hashable α] (l : List α) : dedupX l = dedup l :=
  (dedupX_foldr l).1

/-! ## The carrier and the sorts -/

/-- The carrier of a presented interpretation: the elements of named base sorts, literals
(denoting themselves, tags lowercased), and free triple terms. -/
inductive CDom where
  | base (i : Nat)
  | lit (l : Literal)
  | tt (x y z : CDom)
  deriving DecidableEq, Repr, Inhabited

/-- The kind of a sort: which elements it may hold. -/
inductive SortKind where
  | base | string | lang | dirLang | other | triple
  /-- Values of recognized XSD datatypes (`LeanRDF.Xsd.DType`): integers (of `xsd:integer` or
  `xsd:decimal`), other decimal numbers, booleans and `dateTime`s. Only literals of a datatype
  in `ds` have these kinds (`kindOfLitOver`). -/
  | integer | decimal | boolean | dateTime
  deriving DecidableEq, Repr, Inhabited

/-- The name of a kind, for JSON and reports. -/
def SortKind.name : SortKind → String
  | .base => "base" | .string => "string" | .lang => "lang" | .dirLang => "dirLang"
  | .other => "otherLit" | .triple => "triple"
  | .integer => "integer" | .decimal => "decimal" | .boolean => "boolean" | .dateTime => "dateTime"

def SortKind.ofName? (s : String) : Option SortKind :=
  [SortKind.base, .string, .lang, .dirLang, .other, .triple, .integer, .decimal, .boolean,
    .dateTime].find? (·.name == s)

/-- The kind of a literal's value. -/
def kindOfLit : Literal → SortKind
  | .typed _ dt => if dt = xsd.string then .string else .other
  | .lang _ _ => .lang
  | .dirLang _ _ _ => .dirLang

/-- A literal as a value: its language tag lowercased (RDF 1.2 Semantics §7.1). -/
def normLit : Literal → Literal
  | .typed s dt => .typed s dt
  | .lang s t => .lang s t.toLower
  | .dirLang s t d => .dirLang s t.toLower d

/-- A literal that denotes in every D-interpretation: every literal but an ill-typed
`xsd:string` (RDF 1.2 Semantics §7.1), which no `IL` gives a value. -/
def litDenotes : Literal → Bool
  | .typed s dt => if dt = xsd.string then Xsd.isStringLexical s else true
  | .lang _ _ => true
  | .dirLang _ _ _ => true

/-- A literal is a value when it denotes and its tag is lowercase. -/
def litNormal : Literal → Bool
  | .typed s dt => litDenotes (.typed s dt)
  | .lang _ t => t.toLower == t
  | .dirLang _ t _ => t.toLower == t

theorem litDenotes_normLit (l : Literal) : litDenotes (normLit l) = litDenotes l := by
  cases l <;> rfl

theorem litNormal_normLit {l : Literal} (h : litDenotes l = true) : litNormal (normLit l) = true := by
  cases l with
  | typed s dt => exact h
  | lang => simp [normLit, litNormal, toLower_toLower]
  | dirLang => simp [normLit, litNormal, toLower_toLower]

theorem litDenotes_of_normal {l : Literal} (h : litNormal l = true) : litDenotes l = true := by
  cases l with
  | typed s dt => exact h
  | lang => rfl
  | dirLang => rfl

theorem kindOfLit_normLit (l : Literal) : kindOfLit (normLit l) = kindOfLit l := by
  cases l <;> rfl

theorem ite_of_true {α : Type} {c : Bool} {a b : α} (h : c = true) :
    (if c = true then a else b) = a := by simp [h]

theorem ite_of_false {α : Type} {c : Bool} {a b : α} (h : ¬ c = true) :
    (if c = true then a else b) = b := by simp [h]

/-! ## Literal kinds over recognized datatypes

Over a list `ds` of recognized XSD datatypes, a literal of a datatype in `ds` denotes the
canonical literal of its value (`Literal.vcanon`), and its kind is read from the value. Every
other literal keeps its kind and its denotation. For `ds = []` the definitions below are
`kindOfLit`, `litDenotes`, `litNormal` and `normLit`, by definition. -/

open Xsd in
/-- The kind of a value of a recognized datatype: every integer (of `xsd:integer` or
`xsd:decimal`) has kind `integer`, every other number `decimal`. -/
def kindOfValue : DValue → SortKind
  | .str _ => .string
  | .num q => if q.den = 1 then .integer else .decimal
  | .bool _ => .boolean
  | .dateTime _ => .dateTime

open Xsd in
/-- The kinds of the values in the value space of a recognized datatype; `decimal` covers the
`integer` and `decimal` kinds. -/
def dtypeKinds : DType → List SortKind
  | .string => [.string]
  | .integer => [.integer]
  | .decimal => [.integer, .decimal]
  | .boolean => [.boolean]
  | .dateTime => [.dateTime]

/-- The literal kinds the recognized datatypes `ds` use. -/
def kindsOver (ds : List Xsd.DType) : List SortKind := ds.flatMap dtypeKinds

/-- The kind of a literal over the recognized datatypes `ds`: the kind of its value for a
well-typed literal of a datatype in `ds`, `kindOfLit` otherwise. -/
def kindOfLitOver (ds : List Xsd.DType) (l : Literal) : SortKind :=
  if l.recognized ds then
    match l.dvalue? with
    | some v => kindOfValue v
    | none => kindOfLit l
  else kindOfLit l

/-- A literal that denotes in every interpretation recognizing `ds`: a literal of a datatype in
`ds` when it is well-typed (RDF 1.2 Semantics §7.1), any other literal as `litDenotes`. -/
def litDenotesOver (ds : List Xsd.DType) (l : Literal) : Bool :=
  if l.recognized ds then l.dvalue?.isSome else litDenotes l

/-- A literal is a value over `ds`: a well-typed literal of a datatype in `ds` that is its own
canonical literal, or any other literal that `litNormal` accepts. -/
def litNormalOver (ds : List Xsd.DType) (l : Literal) : Bool :=
  if l.recognized ds then
    match l.dvalue? with
    | some _ => decide (l.vcanon ds = l)
    | none => false
  else litNormal l

/-- A literal as a value over `ds`: its canonical literal, tags lowercased. -/
def normLitOver (ds : List Xsd.DType) (l : Literal) : Literal := (normLit l).vcanon ds

theorem kindOfLitOver_nil : kindOfLitOver [] = kindOfLit := rfl
theorem litNormalOver_nil : litNormalOver [] = litNormal := rfl
theorem litDenotesOver_nil : litDenotesOver [] = litDenotes := rfl
theorem normLitOver_nil : normLitOver [] = normLit := rfl

theorem kindOfValue_mem_of_lexValue {d : Xsd.DType} {lex : String} {v : Xsd.DValue}
    (h : d.lexValue lex = some v) : kindOfValue v ∈ dtypeKinds d := by
  cases d <;> simp only [Xsd.DType.lexValue] at h
  · split at h <;> simp at h; subst h; simp [kindOfValue, dtypeKinds]
  · obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.1 h; simp [kindOfValue, dtypeKinds]
  · obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [kindOfValue, dtypeKinds]; split <;> simp
  · obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 h; simp [kindOfValue, dtypeKinds]
  · obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 h; simp [kindOfValue, dtypeKinds]

/-- A value in the value space of `d` has one of the kinds of `d`. -/
theorem kindOfValue_mem_of_inSpace {d : Xsd.DType} {v : Xsd.DValue} (h : v.InSpace d) :
    kindOfValue v ∈ dtypeKinds d := by
  obtain ⟨lex, h⟩ := h
  rw [Literal.dvalue?_typed] at h
  exact kindOfValue_mem_of_lexValue h

/-- A value in the value space of some recognized datatype whose kind is one of the kinds of `d`
is in the value space of `d`. -/
theorem inSpace_of_kind {d d' : Xsd.DType} {v : Xsd.DValue} (h : v.InSpace d')
    (hk : kindOfValue v ∈ dtypeKinds d) : v.InSpace d := by
  have hk' := kindOfValue_mem_of_inSpace h
  rw [← Xsd.DValue.inSpace_iff] at h ⊢
  cases v with
  | str s => cases d <;> cases d' <;> simp_all [kindOfValue, dtypeKinds, Xsd.DValue.inSpace]
  | bool b => cases d <;> simp_all [kindOfValue, dtypeKinds, Xsd.DValue.inSpace]
  | dateTime t => cases d <;> cases d' <;> simp_all [kindOfValue, dtypeKinds, Xsd.DValue.inSpace]
  | num q =>
    cases d
    · simp [kindOfValue, dtypeKinds] at hk; split at hk <;> simp at hk
    · simp only [kindOfValue, dtypeKinds, List.mem_singleton] at hk
      split at hk
      · rename_i hq; simp [Xsd.DValue.inSpace, hq]
      · cases hk
    · simp only [Xsd.DValue.inSpace]
      cases d' <;> simp only [Xsd.DValue.inSpace, beq_iff_eq, Bool.false_eq_true] at h
      · exact Xsd.decimalPlaces?_isSome (Xsd.DValue.den_one_dvd h)
      · exact h
    · simp [kindOfValue, dtypeKinds] at hk; split at hk <;> simp at hk
    · simp [kindOfValue, dtypeKinds] at hk; split at hk <;> simp at hk

/-- A literal of a datatype in `ds` is typed. -/
theorem typed_of_recognized {ds : List Xsd.DType} {l : Literal} (h : l.recognized ds = true) :
    ∃ lex dt, l = .typed lex dt := by
  cases l with
  | typed lex dt => exact ⟨lex, dt, rfl⟩
  | lang s t => rw [Literal.recognized_lang] at h; cases h
  | dirLang s t d => rw [Literal.recognized_dirLang] at h; cases h

theorem normLit_of_recognized {ds : List Xsd.DType} {l : Literal} (h : l.recognized ds = true) :
    normLit l = l := by
  obtain ⟨lex, dt, rfl⟩ := typed_of_recognized h; rfl

theorem recognized_normLit (ds : List Xsd.DType) (l : Literal) :
    (normLit l).recognized ds = l.recognized ds := by
  cases l <;> rfl

theorem dvalue?_normLit (l : Literal) : (normLit l).dvalue? = l.dvalue? := by
  cases l <;> rfl

/-- The canonical literal of a well-typed literal of `ds` is a value over `ds`. -/
theorem litNormalOver_vcanon {ds : List Xsd.DType} {l : Literal} {v : Xsd.DValue}
    (hl : l.recognized ds = true) (hv : l.dvalue? = some v) :
    litNormalOver ds (l.vcanon ds) = true := by
  unfold litNormalOver
  rw [ite_of_true ((Literal.recognized_vcanon hl)), Literal.dvalue?_vcanon hv]
  simp [Literal.vcanon_vcanon]

theorem litNormalOver_normLitOver {ds : List Xsd.DType} {l : Literal}
    (h : litDenotesOver ds l = true) : litNormalOver ds (normLitOver ds l) = true := by
  unfold normLitOver
  cases hl : l.recognized ds
  · have hn : (normLit l).recognized ds = false := by rw [recognized_normLit, hl]
    rw [Literal.vcanon_of_not_recognized hn]
    unfold litNormalOver litDenotesOver at *
    rw [hl] at h; rw [hn]
    exact litNormal_normLit (by simpa using h)
  · rw [normLit_of_recognized hl]
    unfold litDenotesOver at h
    rw [hl] at h
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (by simpa using h)
    exact litNormalOver_vcanon hl hv

theorem kindOfLitOver_normLitOver {ds : List Xsd.DType} (l : Literal) :
    kindOfLitOver ds (normLitOver ds l) = kindOfLitOver ds l := by
  unfold normLitOver
  cases hl : l.recognized ds
  · have hn : (normLit l).recognized ds = false := by rw [recognized_normLit, hl]
    rw [Literal.vcanon_of_not_recognized hn]
    unfold kindOfLitOver; rw [hn, hl]; exact kindOfLit_normLit l
  · rw [normLit_of_recognized hl]
    cases hv : l.dvalue? with
    | none => rw [Literal.vcanon_of_dvalue?_none hv]
    | some v =>
      unfold kindOfLitOver
      rw [ite_of_true ((Literal.recognized_vcanon hl)), Literal.dvalue?_vcanon hv, hl, hv]; rfl

theorem litDenotesOver_of_normal {ds : List Xsd.DType} {l : Literal}
    (h : litNormalOver ds l = true) : litDenotesOver ds l = true := by
  unfold litNormalOver litDenotesOver at *
  split at h
  · split at h
    · rename_i hl _ _ hv; simp [hl, hv]
    · cases h
  · rename_i hl; simp only [hl, Bool.false_eq_true, ite_false]; exact litDenotes_of_normal h

/-- A value over `ds` is its own value. -/
theorem normLitOver_of_normal {ds : List Xsd.DType} {l : Literal}
    (h : litNormalOver ds l = true) : normLitOver ds l = l := by
  unfold normLitOver
  unfold litNormalOver at h
  split at h
  · rename_i hl
    split at h
    · rw [normLit_of_recognized hl]; simpa using h
    · cases h
  · rename_i hl
    have hl : l.recognized ds = false := by simpa using hl
    rw [Literal.vcanon_of_not_recognized (by rw [recognized_normLit, hl])]
    cases l with
    | typed => rfl
    | lang s t => simp only [litNormal, beq_iff_eq] at h; simp [normLit, h]
    | dirLang s t d => simp only [litNormal, beq_iff_eq] at h; simp [normLit, h]

theorem kindOfLit_ne_base' (l : Literal) : kindOfLit l ≠ .base ∧ kindOfLit l ≠ .triple := by
  cases l <;> simp [kindOfLit] <;> split <;> simp

theorem kindOfValue_ne (v : Xsd.DValue) : kindOfValue v ≠ .base ∧ kindOfValue v ≠ .triple := by
  cases v <;> simp [kindOfValue] <;> split <;> simp

theorem kindOfLitOver_ne (ds : List Xsd.DType) (l : Literal) :
    kindOfLitOver ds l ≠ .base ∧ kindOfLitOver ds l ≠ .triple := by
  unfold kindOfLitOver
  split
  · split
    · exact kindOfValue_ne _
    · exact kindOfLit_ne_base' l
  · exact kindOfLit_ne_base' l

-- @tg: implements:: [[openspec:countermodels#Model presentations]]
/-- A finite presentation of an interpretation. -/
structure Presentation where
  /-- The kind of every sort; sorts are `0 … kinds.size - 1`. -/
  kinds : Array SortKind
  /-- Which sorts are resources. -/
  ir : Array Bool
  /-- Which sorts are properties. -/
  ip : Array Bool
  /-- The listed IRIs and their sorts. -/
  iris : List (IRI × Nat)
  /-- The sort of every other IRI. -/
  defaultIri : Nat
  /-- The sort of every other `rdf:_n`. -/
  defaultCmp : Nat
  /-- The default sorts of the literal kinds. -/
  strSort : Nat
  langSort : Nat
  dirSort : Nat
  otherSort : Nat
  /-- Literals with a sort of their own (values: tags lowercased). -/
  overrides : List (Literal × Nat)
  /-- The default triple sort: the sort of every triple term whose key is not in `tripleSorts`. -/
  tripleSort : Nat
  /-- Triple sorts keyed by the sorts of the three components `(s, p, o)`. -/
  tripleSorts : List ((Nat × Nat × Nat) × Nat) := []
  /-- `IEXT` over sorts: `(p, s, o)`. -/
  ext : List (Nat × Nat × Nat)
  /-- The sorts of the blank nodes of the data. -/
  assign : List (BlankNode × Nat)
  /-- The default sorts of the kinds of recognized XSD values, used only over a list of
  recognized datatypes that has them (`kindsOver`). -/
  intSort : Nat := 0
  decSort : Nat := 0
  boolSort : Nat := 0
  dtSort : Nat := 0
  deriving Repr, BEq, Inhabited

namespace Presentation

variable (P : Presentation)

/-- The number of sorts. -/
def n : Nat := P.kinds.size

def kind (k : Nat) : SortKind := P.kinds[k]?.getD .base
def irB (k : Nat) : Bool := P.ir[k]?.getD false
def ipB (k : Nat) : Bool := P.ip[k]?.getD false

/-- The default sort of a literal kind. -/
def defaultOf : SortKind → Nat
  | .string => P.strSort
  | .lang => P.langSort
  | .dirLang => P.dirSort
  | .integer => P.intSort
  | .decimal => P.decSort
  | .boolean => P.boolSort
  | .dateTime => P.dtSort
  | _ => P.otherSort

/-- The sort of a literal element: its override, or its kind's default; sort 0 for a literal
that no `IL` produces: one whose tag is not lowercase, or an ill-typed `xsd:string`. -/
def sortOfLit (l : Literal) : Nat :=
  if litNormal l then (P.overrides.lookup l).getD (P.defaultOf (kindOfLit l)) else 0

-- @tg: implements:: [[openspec:countermodels#Triple-term sort table]]
/-- The sort of a triple term with component sorts `a`, `b`, `c`: its entry in the table, or the
default triple sort. -/
def ttSort (a b c : Nat) : Nat := (P.tripleSorts.lookup (a, b, c)).getD P.tripleSort

/-- The triple sorts: the default and every table sort. -/
def tripleSortList : List Nat := P.tripleSort :: P.tripleSorts.map (·.2)

/-- The sort of an element. A `base` index out of range, or of a non-base sort, falls back to 0.
A triple term's sort is keyed by the sorts of its components. -/
def sortOf : CDom → Nat
  | .base i => if i < P.n ∧ P.kind i = .base then i else 0
  | .lit l => P.sortOfLit l
  | .tt x y z => P.ttSort (sortOf x) (sortOf y) (sortOf z)

/-- The sort index of an IRI. -/
def iriIdx (i : IRI) : Nat :=
  match P.iris.lookup i with
  | some k => k
  | none => if isMemberIri i then P.defaultCmp else P.defaultIri

/-- The sort indices of IRIs. -/
def iriSorts : List Nat := P.defaultIri :: P.defaultCmp :: P.iris.map (·.2)

/-- The sorts an `rdf:_n` may have: the default, and every listed IRI starting with `rdf:_`. -/
def memberSorts : List Nat :=
  P.defaultCmp :: (P.iris.filter (fun e => isMemberIri e.1)).map (·.2)

/-- The literal sorts: the defaults of the four kinds. -/
def litDefaults : List Nat := [P.strSort, P.langSort, P.dirSort, P.otherSort]

/-! ## Well-formedness -/

/-- Sort 0 is a base resource sort. -/
def ZeroOK : Prop := 0 < P.n ∧ P.kind 0 = .base ∧ P.irB 0 = true

/-- IRIs have base sorts in range that are resources or properties. -/
def IrisOK : Prop :=
  ∀ k ∈ P.iriSorts, k < P.n ∧ P.kind k = .base ∧ (P.irB k = true ∨ P.ipB k = true)

/-- The literal defaults have their kinds and are resources. -/
def LitsOK : Prop :=
  P.kind P.strSort = .string ∧ P.kind P.langSort = .lang ∧ P.kind P.dirSort = .dirLang ∧
    P.kind P.otherSort = .other ∧ ∀ k ∈ P.litDefaults, P.irB k = true

/-- Every triple sort, the default and the table's, has kind `triple` and is a resource. -/
def TripleOK : Prop := ∀ k ∈ P.tripleSortList, P.kind k = .triple ∧ P.irB k = true

/-- The keys of the triple-sort table are in range, and no key is listed twice. -/
def TripleSortsOK : Prop :=
  (∀ e ∈ P.tripleSorts, e.1.1 < P.n ∧ e.1.2.1 < P.n ∧ e.1.2.2 < P.n) ∧
    (P.tripleSorts.map (·.1)).Nodup

/-- Each override is a value, its sort has the literal's kind and is a resource. -/
def OverridesOK : Prop :=
  ∀ e ∈ P.overrides, litNormal e.1 = true ∧ P.kind e.2 = kindOfLit e.1 ∧ P.irB e.2 = true

/-- Every literal sort is a default or the sort of an override. -/
def LitSortsUsed : Prop :=
  ∀ k, k < P.n → P.kind k ≠ .base → P.kind k ≠ .triple →
    k ∈ P.litDefaults ∨ ∃ e ∈ P.overrides, e.2 = k

/-- `IEXT` is well-typed: properties relate resources. -/
def ExtOK : Prop := ∀ e ∈ P.ext, P.ipB e.1 = true ∧ P.irB e.2.1 = true ∧ P.irB e.2.2 = true

/-- Blank nodes have base resource sorts in range. -/
def AssignOK : Prop := ∀ e ∈ P.assign, e.2 < P.n ∧ P.kind e.2 = .base ∧ P.irB e.2 = true

instance : Decidable P.ZeroOK := by unfold ZeroOK; infer_instance
instance : Decidable P.IrisOK := by unfold IrisOK; infer_instance
instance : Decidable P.LitsOK := by unfold LitsOK; infer_instance
instance : Decidable P.TripleOK := by unfold TripleOK; infer_instance
instance : Decidable P.TripleSortsOK := by unfold TripleSortsOK; infer_instance
instance : Decidable P.OverridesOK := by unfold OverridesOK; infer_instance
-- Lean 4.37: `infer_instance` on the unfolded form exceeds `synthInstance.maxSize` (answer size
-- doubles at each implication), so the bounded-quantifier instance is named.
instance : Decidable P.LitSortsUsed := Nat.decidableBallLT _ _
instance : Decidable P.ExtOK := by unfold ExtOK; infer_instance
instance : Decidable P.AssignOK := by unfold AssignOK; infer_instance

/-- The default sorts of the kinds the recognized datatypes `ds` use: one of each kind, and
resources. For `ds = []` there is none. -/
def KindsOK (ds : List Xsd.DType) : Prop :=
  ∀ κ ∈ kindsOver ds, P.kind (P.defaultOf κ) = κ ∧ P.irB (P.defaultOf κ) = true

/-- The literal defaults over `ds`: the four of `LitsOK` and those of `KindsOK`. -/
def LitsOKOver (ds : List Xsd.DType) : Prop := P.LitsOK ∧ P.KindsOK ds

/-- The literal default sorts over `ds`. -/
def litDefaultsOver (ds : List Xsd.DType) : List Nat :=
  P.litDefaults ++ (kindsOver ds).map P.defaultOf

/-- Each override is a value over `ds`, its sort has the literal's kind over `ds` and is a
resource. -/
def OverridesOKOver (ds : List Xsd.DType) : Prop :=
  ∀ e ∈ P.overrides, litNormalOver ds e.1 = true ∧ P.kind e.2 = kindOfLitOver ds e.1 ∧
    P.irB e.2 = true

/-- Every literal sort is a default over `ds` or the sort of an override. -/
def LitSortsUsedOver (ds : List Xsd.DType) : Prop :=
  ∀ k, k < P.n → P.kind k ≠ .base → P.kind k ≠ .triple →
    k ∈ P.litDefaultsOver ds ∨ ∃ e ∈ P.overrides, e.2 = k

instance (ds : List Xsd.DType) : Decidable (P.KindsOK ds) := by unfold KindsOK; infer_instance
instance (ds : List Xsd.DType) : Decidable (P.LitsOKOver ds) := by unfold LitsOKOver; infer_instance
instance (ds : List Xsd.DType) : Decidable (P.OverridesOKOver ds) := by
  unfold OverridesOKOver; infer_instance
instance (ds : List Xsd.DType) : Decidable (P.LitSortsUsedOver ds) := Nat.decidableBallLT _ _

-- @tg: implements:: [[openspec:countermodels#Model presentations]] {note: "well-formedness over ds"}
/-- A well-formed presentation over the recognized datatypes `ds`: kind purity is read with
`kindOfLitOver ds` and `litNormalOver ds`. -/
structure WellFormedOver (ds : List Xsd.DType) : Prop where
  zero : P.ZeroOK
  iris : P.IrisOK
  lits : P.LitsOKOver ds
  triple : P.TripleOK
  tripleSorts : P.TripleSortsOK
  overrides : P.OverridesOKOver ds
  litSorts : P.LitSortsUsedOver ds
  ext : P.ExtOK
  assign : P.AssignOK

/-- A well-formed presentation: well-formed over no recognized XSD datatype. -/
abbrev WellFormed : Prop := P.WellFormedOver []

instance (ds : List Xsd.DType) : Decidable (P.WellFormedOver ds) :=
  decidable_of_iff (P.ZeroOK ∧ P.IrisOK ∧ P.LitsOKOver ds ∧ P.TripleOK ∧ P.TripleSortsOK ∧
      P.OverridesOKOver ds ∧ P.LitSortsUsedOver ds ∧ P.ExtOK ∧ P.AssignOK)
    ⟨fun ⟨a, b, c, d, d', e, f, g, h⟩ => ⟨a, b, c, d, d', e, f, g, h⟩,
     fun h => ⟨h.zero, h.iris, h.lits, h.triple, h.tripleSorts, h.overrides, h.litSorts, h.ext,
       h.assign⟩⟩

/-- The checks of well-formedness with their names, in order. -/
def wfChecks : List (String × Bool) :=
  [("sort 0 is a base resource sort", decide P.ZeroOK),
   ("IRI sorts are in range, base, and resources or properties", decide P.IrisOK),
   ("literal default sorts have their kinds and are resources", decide P.LitsOK),
   ("triple sorts have kind triple and are resources", decide P.TripleOK),
   ("triple-sort keys are in range and listed once", decide P.TripleSortsOK),
   ("overrides are values in resource sorts of their kind", decide P.OverridesOK),
   ("every literal sort is a default or an override sort", decide P.LitSortsUsed),
   ("IEXT relates resources by properties", decide P.ExtOK),
   ("blank nodes have base resource sorts", decide P.AssignOK)]

/-- The first failed check, if any. -/
def failed? (checks : List (String × Bool)) : Option String :=
  (checks.find? (!·.2)).map (·.1)

theorem all_of_failed?_none {checks : List (String × Bool)} (h : failed? checks = none) :
    ∀ c ∈ checks, c.2 = true := by
  intro c hc
  unfold failed? at h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  simpa using h c hc

theorem wellFormed_of {P : Presentation} (h : failed? P.wfChecks = none) : P.WellFormed := by
  have a := all_of_failed?_none h
  simp only [wfChecks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, decide_eq_true_eq] at a
  exact ⟨a.1, a.2.1, ⟨a.2.2.1, nofun⟩, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2.1,
    a.2.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.2⟩

/-- The checks of well-formedness over `ds` with their names, in order. -/
def wfChecksOver (ds : List Xsd.DType) : List (String × Bool) :=
  [("sort 0 is a base resource sort", decide P.ZeroOK),
   ("IRI sorts are in range, base, and resources or properties", decide P.IrisOK),
   ("literal default sorts have their kinds and are resources", decide (P.LitsOKOver ds)),
   ("triple sorts have kind triple and are resources", decide P.TripleOK),
   ("triple-sort keys are in range and listed once", decide P.TripleSortsOK),
   ("overrides are values in resource sorts of their kind", decide (P.OverridesOKOver ds)),
   ("every literal sort is a default or an override sort", decide (P.LitSortsUsedOver ds)),
   ("IEXT relates resources by properties", decide P.ExtOK),
   ("blank nodes have base resource sorts", decide P.AssignOK)]

theorem wellFormedOver_of {P : Presentation} {ds : List Xsd.DType}
    (h : failed? (P.wfChecksOver ds) = none) : P.WellFormedOver ds := by
  have a := all_of_failed?_none h
  simp only [wfChecksOver, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, decide_eq_true_eq] at a
  exact ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2.1,
    a.2.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.2⟩

/-! ## Sorts of elements -/

variable {P}

theorem lt_of_kind_ne {k : Nat} (h : P.kind k ≠ .base) : k < P.n := by
  unfold kind at h
  unfold n
  rcases Nat.lt_or_ge k P.kinds.size with hk | hk
  · exact hk
  · rw [Array.getElem?_eq_none hk] at h
    exact absurd rfl h

theorem sortOf_base_of {k : Nat} (h1 : k < P.n) (h2 : P.kind k = .base) : P.sortOf (.base k) = k := by
  simp [sortOf, h1, h2]

theorem sortOf_base (i : Nat) :
    P.sortOf (.base i) = if i < P.n ∧ P.kind i = .base then i else 0 := rfl

theorem kind_sortOf_base {ds : List Xsd.DType} (hw : P.WellFormedOver ds) (i : Nat) : P.kind (P.sortOf (.base i)) = .base := by
  rw [sortOf_base]
  split
  · rename_i h; exact h.2
  · exact hw.zero.2.1

theorem kind_defaultOf (hw : P.WellFormed) (l : Literal) :
    P.kind (P.defaultOf (kindOfLit l)) = kindOfLit l := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hw.lits.1
  cases l with
  | typed s dt =>
    simp only [kindOfLit]
    split <;> simp [defaultOf, h1, h4]
  | lang => exact h2
  | dirLang => exact h3

theorem kind_sortOfLit (hw : P.WellFormed) {l : Literal} (hl : litNormal l = true) :
    P.kind (P.sortOfLit l) = kindOfLit l := by
  unfold sortOfLit
  simp only [hl, ite_true]
  cases h : P.overrides.lookup l with
  | some k => exact (hw.overrides _ (lookup_mem h)).2.1
  | none => exact kind_defaultOf hw l

theorem sortOfLit_not_normal {l : Literal} (hl : litNormal l = false) : P.sortOfLit l = 0 := by
  simp [sortOfLit, hl]

theorem kindOfLit_ne_base (l : Literal) : kindOfLit l ≠ .base := by
  cases l <;> simp [kindOfLit] <;> split <;> simp

/-- The sort of a triple term is `ttSort` of the sorts of its components. -/
theorem sortOf_tt (x y z : CDom) :
    P.sortOf (.tt x y z) = P.ttSort (P.sortOf x) (P.sortOf y) (P.sortOf z) := rfl

/-- `ttSort` is the default or a table sort. -/
theorem ttSort_mem (a b c : Nat) : P.ttSort a b c ∈ P.tripleSortList := by
  unfold ttSort tripleSortList
  cases h : P.tripleSorts.lookup (a, b, c) with
  | none => exact .head _
  | some k => exact .tail _ (List.mem_map.2 ⟨((a, b, c), k), lookup_mem h, rfl⟩)

theorem kind_ttSort {ds : List Xsd.DType} (hw : P.WellFormedOver ds) (a b c : Nat) : P.kind (P.ttSort a b c) = .triple :=
  (hw.triple _ (ttSort_mem a b c)).1

theorem irB_ttSort {ds : List Xsd.DType} (hw : P.WellFormedOver ds) (a b c : Nat) : P.irB (P.ttSort a b c) = true :=
  (hw.triple _ (ttSort_mem a b c)).2

theorem kind_sortOf_tt {ds : List Xsd.DType} (hw : P.WellFormedOver ds) (x y z : CDom) : P.kind (P.sortOf (.tt x y z)) = .triple :=
  kind_ttSort hw _ _ _

theorem sortOf_lt (hw : P.WellFormed) (x : CDom) : P.sortOf x < P.n := by
  cases x with
  | base i =>
    rw [sortOf_base]; split
    · rename_i h; exact h.1
    · exact hw.zero.1
  | lit l =>
    show P.sortOfLit l < P.n
    cases hl : litNormal l
    · rw [sortOfLit_not_normal hl]; exact hw.zero.1
    · apply lt_of_kind_ne
      rw [kind_sortOfLit hw hl]; exact kindOfLit_ne_base l
  | tt x y z => exact lt_of_kind_ne (by rw [kind_sortOf_tt hw]; simp)

/-! ## Kind purity -/

/-- The elements of `string` sorts are exactly the well-typed `xsd:string` literals. -/
theorem kind_string_iff (hw : P.WellFormed) (x : CDom) :
    P.kind (P.sortOf x) = .string ↔
      ∃ s, Xsd.isStringLexical s = true ∧ x = .lit (.typed s xsd.string) := by
  cases x with
  | base i => simp [kind_sortOf_base hw]
  | tt => simp [kind_sortOf_tt hw]
  | lit l =>
    show P.kind (P.sortOfLit l) = _ ↔ _
    cases l with
    | typed s dt =>
      cases hl : litNormal (.typed s dt)
      · rw [sortOfLit_not_normal hl]
        simp only [hw.zero.2.1, reduceCtorEq, false_iff, not_exists, CDom.lit.injEq,
          Literal.typed.injEq, not_and]
        rintro s' hs' rfl rfl
        simp [litNormal, litDenotes, hs'] at hl
      · rw [kind_sortOfLit hw hl]
        simp only [kindOfLit, CDom.lit.injEq, Literal.typed.injEq]
        by_cases h : dt = xsd.string
        · subst h
          have : Xsd.isStringLexical s = true := by simpa [litNormal, litDenotes] using hl
          simp [this]
        · simp [h]
    | lang s t =>
      cases hl : litNormal (.lang s t)
      · rw [sortOfLit_not_normal hl]; simp [hw.zero.2.1]
      · rw [kind_sortOfLit hw hl]; simp [kindOfLit]
    | dirLang s t d =>
      cases hl : litNormal (.dirLang s t d)
      · rw [sortOfLit_not_normal hl]; simp [hw.zero.2.1]
      · rw [kind_sortOfLit hw hl]; simp [kindOfLit]

/-- The elements of `lang` sorts are exactly the language-tagged values. -/
theorem kind_lang_iff (hw : P.WellFormed) (x : CDom) :
    P.kind (P.sortOf x) = .lang ↔ ∃ s t : String, x = .lit (.lang s t.toLower) := by
  cases x with
  | base i => simp [kind_sortOf_base hw]
  | tt => simp [kind_sortOf_tt hw]
  | lit l =>
    show P.kind (P.sortOfLit l) = _ ↔ _
    cases l with
    | typed s dt =>
      cases hl : litNormal (.typed s dt)
      · rw [sortOfLit_not_normal hl]; simp [hw.zero.2.1]
      · rw [kind_sortOfLit hw hl]; simp only [kindOfLit]; split <;> simp
    | lang s t =>
      cases hl : litNormal (.lang s t)
      · rw [sortOfLit_not_normal hl]
        simp only [hw.zero.2.1, reduceCtorEq, false_iff, not_exists, CDom.lit.injEq,
          Literal.lang.injEq, not_and]
        intro s' t' _ ht
        simp [litNormal, ht, toLower_toLower] at hl
      · rw [kind_sortOfLit hw hl]
        simp only [kindOfLit, true_iff]
        have : t.toLower = t := by simpa [litNormal] using hl
        exact ⟨s, t, by rw [this]⟩
    | dirLang s t d =>
      cases hl : litNormal (.dirLang s t d)
      · rw [sortOfLit_not_normal hl]; simp [hw.zero.2.1]
      · rw [kind_sortOfLit hw hl]; simp [kindOfLit]

/-- The elements of `dirLang` sorts are exactly the directional language-tagged values. -/
theorem kind_dirLang_iff (hw : P.WellFormed) (x : CDom) :
    P.kind (P.sortOf x) = .dirLang ↔ ∃ (s t : String) (d : Direction), x = .lit (.dirLang s t.toLower d) := by
  cases x with
  | base i => simp [kind_sortOf_base hw]
  | tt => simp [kind_sortOf_tt hw]
  | lit l =>
    show P.kind (P.sortOfLit l) = _ ↔ _
    cases l with
    | typed s dt =>
      cases hl : litNormal (.typed s dt)
      · rw [sortOfLit_not_normal hl]; simp [hw.zero.2.1]
      · rw [kind_sortOfLit hw hl]; simp only [kindOfLit]; split <;> simp
    | lang s t =>
      cases hl : litNormal (.lang s t)
      · rw [sortOfLit_not_normal hl]; simp [hw.zero.2.1]
      · rw [kind_sortOfLit hw hl]; simp [kindOfLit]
    | dirLang s t d =>
      cases hl : litNormal (.dirLang s t d)
      · rw [sortOfLit_not_normal hl]
        simp only [hw.zero.2.1, reduceCtorEq, false_iff, not_exists, CDom.lit.injEq,
          Literal.dirLang.injEq, not_and]
        intro s' t' d' _ ht _
        simp [litNormal, ht, toLower_toLower] at hl
      · rw [kind_sortOfLit hw hl]
        simp only [kindOfLit, true_iff]
        have : t.toLower = t := by simpa [litNormal] using hl
        exact ⟨s, t, d, by rw [this]⟩


/-! ## Sorts and kind purity over recognized datatypes -/

section Over

variable (P) (ds : List Xsd.DType)

/-- The sort of a literal element over `ds`: its override, or its kind's default; sort 0 for a
literal that no `IL` produces over `ds`. -/
def sortOfLitOver (l : Literal) : Nat :=
  if litNormalOver ds l then (P.overrides.lookup l).getD (P.defaultOf (kindOfLitOver ds l)) else 0

/-- The sort of an element over `ds`. -/
def sortOfOver : CDom → Nat
  | .base i => if i < P.n ∧ P.kind i = .base then i else 0
  | .lit l => P.sortOfLitOver ds l
  | .tt x y z => P.ttSort (sortOfOver x) (sortOfOver y) (sortOfOver z)

theorem sortOfLitOver_nil : P.sortOfLitOver [] = P.sortOfLit := rfl

theorem sortOfOver_nil : P.sortOfOver [] = P.sortOf := by
  funext x
  induction x with
  | base => rfl
  | lit => rfl
  | tt x y z hx hy hz => simp only [sortOfOver, sortOf, hx, hy, hz]

variable {P} {ds}

theorem sortOfOver_base (i : Nat) : P.sortOfOver ds (.base i) = P.sortOf (.base i) := rfl

theorem sortOfOver_tt (x y z : CDom) :
    P.sortOfOver ds (.tt x y z) =
      P.ttSort (P.sortOfOver ds x) (P.sortOfOver ds y) (P.sortOfOver ds z) := rfl

theorem kind_defaultOfOver (hw : P.WellFormedOver ds) {l : Literal}
    (hl : litNormalOver ds l = true) :
    P.kind (P.defaultOf (kindOfLitOver ds l)) = kindOfLitOver ds l ∧
      P.irB (P.defaultOf (kindOfLitOver ds l)) = true := by
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, hk⟩ := hw.lits
  simp only [litDefaults, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h5
  unfold litNormalOver at hl
  unfold kindOfLitOver
  split
  · rename_i hr
    rw [ite_of_true (hr)] at hl
    split at hl
    · rename_i v hv
      obtain ⟨lex, d, rfl, hd⟩ := Literal.dvalue?_eq_some hv
      obtain ⟨d', hd', e⟩ := Xsd.DType.recognizes_iff.1 hr
      have e := Xsd.DType.iri_inj e
      subst e
      exact hk _ (List.mem_flatMap.2 ⟨_, hd', kindOfValue_mem_of_lexValue hd⟩)
    · cases hl
  · cases l with
    | typed s dt =>
      simp only [kindOfLit]
      split <;> simp [defaultOf, h1, h4, h5]
    | lang => exact ⟨h2, h5.2.1⟩
    | dirLang => exact ⟨h3, h5.2.2.1⟩

theorem kind_sortOfLitOver (hw : P.WellFormedOver ds) {l : Literal}
    (hl : litNormalOver ds l = true) : P.kind (P.sortOfLitOver ds l) = kindOfLitOver ds l := by
  unfold sortOfLitOver
  simp only [hl, ite_true]
  cases h : P.overrides.lookup l with
  | some k => exact (hw.overrides _ (lookup_mem h)).2.1
  | none => exact (kind_defaultOfOver hw hl).1

theorem irB_sortOfLitOver (hw : P.WellFormedOver ds) {l : Literal}
    (hl : litNormalOver ds l = true) : P.irB (P.sortOfLitOver ds l) = true := by
  unfold sortOfLitOver
  simp only [hl, ite_true]
  cases h : P.overrides.lookup l with
  | some k => exact (hw.overrides _ (lookup_mem h)).2.2
  | none => exact (kind_defaultOfOver hw hl).2

theorem sortOfLitOver_not_normal {l : Literal} (hl : litNormalOver ds l = false) :
    P.sortOfLitOver ds l = 0 := by
  simp [sortOfLitOver, hl]

theorem kind_sortOfOver_base (hw : P.WellFormedOver ds) (i : Nat) :
    P.kind (P.sortOfOver ds (.base i)) = .base := by
  rw [sortOfOver_base, sortOf_base]
  split
  · rename_i h; exact h.2
  · exact hw.zero.2.1

theorem kind_sortOfOver_tt (hw : P.WellFormedOver ds) (x y z : CDom) :
    P.kind (P.sortOfOver ds (.tt x y z)) = .triple :=
  (hw.triple _ (ttSort_mem _ _ _)).1

theorem sortOfOver_lt (hw : P.WellFormedOver ds) (x : CDom) : P.sortOfOver ds x < P.n := by
  cases x with
  | base i =>
    rw [sortOfOver_base, sortOf_base]; split
    · rename_i h; exact h.1
    · exact hw.zero.1
  | lit l =>
    show P.sortOfLitOver ds l < P.n
    cases hl : litNormalOver ds l
    · rw [sortOfLitOver_not_normal hl]; exact hw.zero.1
    · apply lt_of_kind_ne
      rw [kind_sortOfLitOver hw hl]; exact (kindOfLitOver_ne ds l).1
  | tt x y z => exact lt_of_kind_ne (by rw [kind_sortOfOver_tt hw]; simp)

/-- An element whose sort has a literal kind is a value over `ds` of that kind. -/
theorem lit_of_kind (hw : P.WellFormedOver ds) {x : CDom}
    (h1 : P.kind (P.sortOfOver ds x) ≠ .base) (h2 : P.kind (P.sortOfOver ds x) ≠ .triple) :
    ∃ l, x = .lit l ∧ litNormalOver ds l = true ∧
      P.kind (P.sortOfOver ds x) = kindOfLitOver ds l := by
  cases x with
  | base i => exact absurd (kind_sortOfOver_base hw i) h1
  | tt => exact absurd (kind_sortOfOver_tt hw _ _ _) h2
  | lit l =>
    cases hl : litNormalOver ds l
    · have : P.sortOfOver ds (.lit l) = 0 := sortOfLitOver_not_normal hl
      rw [this, hw.zero.2.1] at h1; exact absurd rfl h1
    · exact ⟨l, rfl, hl, kind_sortOfLitOver hw hl⟩

/-- A value over `ds` has the sort of its kind. -/
theorem kind_lit_of_normal (hw : P.WellFormedOver ds) {l : Literal}
    (hl : litNormalOver ds l = true) : P.kind (P.sortOfOver ds (.lit l)) = kindOfLitOver ds l :=
  kind_sortOfLitOver hw hl

theorem string_normal (ds : List Xsd.DType) {s : String} (hs : Xsd.isStringLexical s = true) :
    litNormalOver ds (.typed s xsd.string) = true ∧
      kindOfLitOver ds (.typed s xsd.string) = .string := by
  have hv : (Literal.typed s xsd.string).dvalue? = some (.str s) := by
    rw [← Xsd.DType.iri_string, Literal.dvalue?_typed]; simp [Xsd.DType.lexValue, hs]
  unfold litNormalOver kindOfLitOver
  split
  · simp [hv, Literal.vcanon_string, kindOfValue]
  · simp [litNormal, litDenotes, kindOfLit, hs]

/-- The elements of `string` sorts over `ds` are exactly the well-typed `xsd:string` literals. -/
theorem kind_string_iff_over (hw : P.WellFormedOver ds) (x : CDom) :
    P.kind (P.sortOfOver ds x) = .string ↔
      ∃ s, Xsd.isStringLexical s = true ∧ x = .lit (.typed s xsd.string) := by
  constructor
  · intro hk
    obtain ⟨l, rfl, hn, he⟩ := lit_of_kind hw (by rw [hk]; simp) (by rw [hk]; simp)
    rw [hk] at he
    unfold kindOfLitOver at he
    unfold litNormalOver at hn
    split at he
    · rename_i hr
      rw [ite_of_true (hr)] at hn
      split at he
      · rename_i v hv
        obtain ⟨lex, d, rfl, hd⟩ := Literal.dvalue?_eq_some hv
        cases d <;> simp only [Xsd.DType.lexValue] at hd
        · split at hd
          · rename_i hs; cases hd; exact ⟨lex, hs, rfl⟩
          · cases hd
        all_goals first
          | (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hd
             revert he; simp [kindOfValue]; try (split <;> simp))
      · rename_i hv; rw [hv] at hn; cases hn
    · rename_i hr
      rw [ite_of_false (hr)] at hn
      cases l with
      | typed s dt =>
        simp only [kindOfLit] at he
        split at he
        · rename_i hdt; subst hdt
          exact ⟨s, by simpa [litNormal, litDenotes] using hn, rfl⟩
        · cases he
      | lang => cases he
      | dirLang => cases he
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hn, hk⟩ := string_normal ds hs
    rw [kind_lit_of_normal hw hn, hk]

/-- The elements of `lang` sorts over `ds` are exactly the language-tagged values. -/
theorem kind_lang_iff_over (hw : P.WellFormedOver ds) (x : CDom) :
    P.kind (P.sortOfOver ds x) = .lang ↔ ∃ s t : String, x = .lit (.lang s t.toLower) := by
  constructor
  · intro hk
    obtain ⟨l, rfl, hn, he⟩ := lit_of_kind hw (by rw [hk]; simp) (by rw [hk]; simp)
    rw [hk] at he
    cases l with
    | lang s t =>
      unfold litNormalOver at hn
      rw [Literal.recognized_lang] at hn
      have : t.toLower = t := by simpa [litNormal] using hn
      exact ⟨s, t, by rw [this]⟩
    | dirLang s t d =>
      unfold kindOfLitOver at he; rw [Literal.recognized_dirLang] at he; cases he
    | typed s dt =>
      unfold kindOfLitOver at he
      split at he
      · split at he
        · exact absurd he.symm (by rename_i v _; cases v <;> simp [kindOfValue] <;> split <;> simp)
        · simp [kindOfLit] at he; split at he <;> cases he
      · simp [kindOfLit] at he; split at he <;> cases he
  · rintro ⟨s, t, rfl⟩
    have hn : litNormalOver ds (.lang s t.toLower) = true := by
      unfold litNormalOver; rw [Literal.recognized_lang]; simp [litNormal, toLower_toLower]
    rw [kind_lit_of_normal hw hn]
    unfold kindOfLitOver; rw [Literal.recognized_lang]; rfl

/-- The elements of `dirLang` sorts over `ds` are exactly the directional language-tagged
values. -/
theorem kind_dirLang_iff_over (hw : P.WellFormedOver ds) (x : CDom) :
    P.kind (P.sortOfOver ds x) = .dirLang ↔
      ∃ (s t : String) (d : Direction), x = .lit (.dirLang s t.toLower d) := by
  constructor
  · intro hk
    obtain ⟨l, rfl, hn, he⟩ := lit_of_kind hw (by rw [hk]; simp) (by rw [hk]; simp)
    rw [hk] at he
    cases l with
    | dirLang s t d =>
      unfold litNormalOver at hn
      rw [Literal.recognized_dirLang] at hn
      have : t.toLower = t := by simpa [litNormal] using hn
      exact ⟨s, t, d, by rw [this]⟩
    | lang s t =>
      unfold kindOfLitOver at he; rw [Literal.recognized_lang] at he; cases he
    | typed s dt =>
      unfold kindOfLitOver at he
      split at he
      · split at he
        · exact absurd he.symm (by rename_i v _; cases v <;> simp [kindOfValue] <;> split <;> simp)
        · simp [kindOfLit] at he; split at he <;> cases he
      · simp [kindOfLit] at he; split at he <;> cases he
  · rintro ⟨s, t, d, rfl⟩
    have hn : litNormalOver ds (.dirLang s t.toLower d) = true := by
      unfold litNormalOver; rw [Literal.recognized_dirLang]; simp [litNormal, toLower_toLower]
    rw [kind_lit_of_normal hw hn]
    unfold kindOfLitOver; rw [Literal.recognized_dirLang]; rfl

/-- The elements of the sorts of the kinds of a recognized datatype `d ∈ ds` are exactly the
canonical literals of the values in the value space of `d`. -/
theorem kind_value_iff (hw : P.WellFormedOver ds) {d : Xsd.DType} (hd : d ∈ ds) (x : CDom) :
    P.kind (P.sortOfOver ds x) ∈ dtypeKinds d ↔
      ∃ (l : Literal) (v : Xsd.DValue), l.recognized ds = true ∧ l.dvalue? = some v ∧
        v.InSpace d ∧ x = .lit (l.vcanon ds) := by
  constructor
  · intro hk
    have hne : ∀ κ ∈ dtypeKinds d, κ ≠ .base ∧ κ ≠ .triple := by
      cases d <;> simp [dtypeKinds]
    obtain ⟨l, rfl, hn, he⟩ := lit_of_kind hw (hne _ hk).1 (hne _ hk).2
    rw [he] at hk
    unfold litNormalOver at hn
    unfold kindOfLitOver at hk
    split at hk
    · rename_i hr
      rw [ite_of_true (hr)] at hn
      split at hk
      · rename_i v hv
        rw [hv] at hn
        have hc : l.vcanon ds = l := by simpa using hn
        obtain ⟨lex, d', rfl, hd'⟩ := Literal.dvalue?_eq_some hv
        exact ⟨_, v, hr, hv, inSpace_of_kind ⟨lex, hv⟩ hk, by rw [hc]⟩
      · rename_i hv; rw [hv] at hn; cases hn
    · rename_i hr
      rw [ite_of_false (hr)] at hn
      -- only `xsd:string` among the base kinds is a kind of a recognized datatype
      cases l with
      | typed s dt =>
        simp only [kindOfLit] at hk
        split at hk
        · rename_i hdt
          subst hdt
          cases d <;> simp [dtypeKinds] at hk
          exact absurd (Xsd.DType.recognizes_iff.2 ⟨_, hd, rfl⟩) hr
        · cases d <;> simp [dtypeKinds] at hk
      | lang => cases d <;> simp [kindOfLit, dtypeKinds] at hk
      | dirLang => cases d <;> simp [kindOfLit, dtypeKinds] at hk
  · rintro ⟨l, v, hr, hv, hs, rfl⟩
    have hn := litNormalOver_vcanon hr hv
    rw [kind_lit_of_normal hw hn]
    unfold kindOfLitOver
    rw [ite_of_true ((Literal.recognized_vcanon hr)), Literal.dvalue?_vcanon hv]
    exact kindOfValue_mem_of_inSpace hs

end Over

end Presentation

end LeanRDF.Model
