module
public import LeanRDF.Core.Literal
public import LeanRDF.Xsd.Value

@[expose] public section

/-!
# Recognized datatypes

The five XSD datatypes that entailment over recognized datatypes interprets (RDF 1.2 Semantics
§7.1): `xsd:string`, `xsd:integer`, `xsd:decimal`, `xsd:boolean` and `xsd:dateTime`. A literal
of one of them has a value, `Literal.dvalue?`, from the lexical mappings of `LeanRDF.Xsd`;
integers and decimals share `DValue.num`, since the value space of `xsd:integer` is a subset of
that of `xsd:decimal`. Every other datatype, the derived integer types included, has no value
here. `Literal.vcanon ds` replaces a well-typed literal of a datatype in `ds` by the canonical
literal of its value, and identifies exactly the literals with equal values.
-/

namespace LeanRDF.Xsd

/-- The recognized XSD datatypes. -/
inductive DType where
  | string
  | integer
  | decimal
  | boolean
  | dateTime
  deriving DecidableEq, Repr, Inhabited

namespace DType

/-- The local name of a recognized datatype in the XSD namespace. -/
def name : DType → String
  | .string => "string"
  | .integer => "integer"
  | .decimal => "decimal"
  | .boolean => "boolean"
  | .dateTime => "dateTime"

/-- The datatype IRI. -/
def iri (d : DType) : IRI := ⟨Vocab.xsdNS ++ d.name⟩

/-- All five recognized datatypes. -/
def all : List DType := [.string, .integer, .decimal, .boolean, .dateTime]

theorem mem_all (d : DType) : d ∈ all := by cases d <;> decide

theorem iri_string : DType.string.iri = Vocab.xsd.string := rfl

theorem iri_inj {d d' : DType} (h : d.iri = d'.iri) : d = d' := by
  cases d <;> cases d' <;> first | rfl | (revert h; decide)

/-- The recognized datatype with this IRI, if any. -/
def ofIri? (i : IRI) : Option DType := all.find? (·.iri == i)

theorem ofIri?_iri (d : DType) : ofIri? d.iri = some d := by
  cases d <;> decide

theorem ofIri?_eq_some {i : IRI} {d : DType} : ofIri? i = some d ↔ d.iri = i := by
  constructor
  · intro h
    have := List.find?_some h
    simpa using this
  · rintro rfl; exact ofIri?_iri d

/-- Whether a datatype IRI is that of a datatype in `ds`. -/
def recognizes (ds : List DType) (i : IRI) : Bool := ds.any (·.iri == i)

theorem recognizes_iff {ds : List DType} {i : IRI} :
    recognizes ds i = true ↔ ∃ d ∈ ds, d.iri = i := by
  simp [recognizes]

theorem recognizes_mono {ds ds' : List DType} (h : ∀ d ∈ ds, d ∈ ds') {i : IRI}
    (hi : recognizes ds i = true) : recognizes ds' i = true := by
  obtain ⟨d, hd, e⟩ := recognizes_iff.1 hi
  exact recognizes_iff.2 ⟨d, h d hd, e⟩

end DType

/-- A value of a recognized datatype: a string, a number (integers and decimals alike, as exact
rationals), a boolean or a `dateTime`. -/
inductive DValue where
  | str (s : String)
  | num (q : Rat)
  | bool (b : Bool)
  | dateTime (d : DateTime)
  deriving DecidableEq, Repr

/-- The value of a recognized datatype among the values `Literal.value?` gives. -/
def DValue.ofXsd? : DType → XsdValue → Option DValue
  | .string, .string s => some (.str s)
  | .integer, .integer n => some (.num n)
  | .decimal, .decimal q => some (.num q)
  | .boolean, .boolean b => some (.bool b)
  | .dateTime, .dateTime d => some (.dateTime d)
  | _, _ => none

namespace DType

/-- The lexical-to-value mapping of a recognized datatype: the lexical mappings of
`LeanRDF.Xsd` that `Literal.value?` uses for the same IRI (`parseInteger`, `parseDecimal`,
`parseBoolean`, `DateTime.parse`), and for `xsd:string` the identity on its lexical space. -/
def lexValue : DType → String → Option DValue
  | .string, lex => if isStringLexical lex then some (.str lex) else none
  | .integer, lex => (parseInteger lex).map fun (n : Int) => .num (n : Rat)
  | .decimal, lex => (parseDecimal lex).map .num
  | .boolean, lex => (parseBoolean lex).map .bool
  | .dateTime, lex => (DateTime.parse lex).map .dateTime

end DType

-- @tg: implements:: [[openspec:xsd-values#Recognized datatypes and their values]]
-- @tg: implements:: [[openspec:xsd-values#Ill-typed strings have no value]]
/-- The value of a literal of a recognized datatype. The datatype IRI is matched against the five
recognized IRIs first, and only then a lexical mapping is applied, the one `Literal.value?` uses
for that IRI; so the derived integer types, which `value?` maps to integers, have no value here.
An `xsd:string` outside the lexical space (XSD 1.1 Part 2 §3.3.1) has no value, although
`value?` gives every string one. The tests prove that `dvalue?` is `value?` followed by
`DValue.ofXsd?` on the five IRIs, apart from that check. -/
def _root_.LeanRDF.Literal.dvalue? : Literal → Option DValue
  | .typed lex dt =>
    match DType.ofIri? dt with
    | some d => d.lexValue lex
    | none => none
  | .lang _ _ => none
  | .dirLang _ _ _ => none

namespace DValue

/-- `dvalue?` of a literal of a recognized datatype is its lexical mapping. -/
theorem _root_.LeanRDF.Literal.dvalue?_typed (d : DType) (lex : String) :
    (Literal.typed lex d.iri).dvalue? = d.lexValue lex := by
  simp [Literal.dvalue?, DType.ofIri?_iri]

theorem _root_.LeanRDF.Literal.dvalue?_of_ofIri?_none {lex : String} {dt : IRI}
    (h : DType.ofIri? dt = none) : (Literal.typed lex dt).dvalue? = none := by
  simp [Literal.dvalue?, h]

/-- A literal with a value is a typed literal of a recognized datatype. -/
theorem _root_.LeanRDF.Literal.dvalue?_eq_some {l : Literal} {v : DValue} (h : l.dvalue? = some v) :
    ∃ (lex : String) (d : DType), l = .typed lex d.iri ∧ d.lexValue lex = some v := by
  cases l with
  | typed lex dt =>
    cases hd : DType.ofIri? dt with
    | none => rw [Literal.dvalue?_of_ofIri?_none hd] at h; simp at h
    | some d =>
      have e := DType.ofIri?_eq_some.1 hd
      subst e
      exact ⟨lex, d, rfl, by rw [← Literal.dvalue?_typed]; exact h⟩
  | lang => simp [Literal.dvalue?] at h
  | dirLang => simp [Literal.dvalue?] at h

/-- `v` is in the value space of `d`: some lexical form of `d` maps to it. -/
def InSpace (v : DValue) (d : DType) : Prop := ∃ lex, (Literal.typed lex d.iri).dvalue? = some v

/-- A decision procedure for `InSpace`. -/
def inSpace : DValue → DType → Bool
  | .str s, .string => isStringLexical s
  | .num q, .integer => q.den == 1
  | .num q, .decimal => (decimalPlaces? q).isSome
  | .bool _, .boolean => true
  | .dateTime t, .dateTime => DateTime.parse t.canonical == some t
  | _, _ => false

private theorem rat_den_one {q : Rat} (h : q.den = 1) : ((q.num : Int) : Rat) = q :=
  Rat.ext (by simp) (by simp [h])

theorem den_one_dvd {q : Rat} (h : q.den = 1) : q.den ∣ 10 ^ 0 := by simp [h]

theorem decimalPlaces?_den {q : Rat} (h : (decimalPlaces? q).isSome) : ∃ k, q.den ∣ 10 ^ k := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
  have := List.find?_some hk
  exact ⟨k, Nat.dvd_of_mod_eq_zero (by simpa using this)⟩

theorem inSpace_iff {v : DValue} {d : DType} : v.inSpace d = true ↔ v.InSpace d := by
  unfold InSpace
  simp only [Literal.dvalue?_typed]
  cases d <;> cases v <;>
    simp only [inSpace, DType.lexValue, Bool.false_eq_true, false_iff, true_iff, not_exists,
      Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false, num.injEq, bool.injEq, dateTime.injEq, beq_iff_eq]
  case string.str s =>
    constructor
    · intro h; exact ⟨s, by simp [h]⟩
    · rintro ⟨lex, h⟩; split at h <;> simp_all
  case string.num | string.bool | string.dateTime =>
    intro lex h; split at h <;> simp at h
  case integer.num q =>
    constructor
    · intro h
      exact ⟨canonicalInteger q.num, q.num, parseInteger_canonical _, rat_den_one h⟩
    · rintro ⟨lex, n, -, rfl⟩; simp
  case decimal.num q =>
    constructor
    · intro h
      obtain ⟨k, hk⟩ := decimalPlaces?_den h
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (canonicalDecimal?_isSome hk)
      exact ⟨s, q, parseDecimal_canonical q s hs, rfl⟩
    · rintro ⟨lex, q', hq, rfl⟩
      obtain ⟨k, hk⟩ := parseDecimal_den hq
      exact decimalPlaces?_isSome hk
  case boolean.bool b =>
    exact ⟨canonicalBoolean b, b, parseBoolean_canonical b, rfl⟩
  case dateTime.dateTime t =>
    constructor
    · intro h; exact ⟨_, t, h, rfl⟩
    · rintro ⟨lex, t', ht, rfl⟩
      exact DateTime.parse_canonical ht

instance (v : DValue) (d : DType) : Decidable (v.InSpace d) :=
  decidable_of_iff _ inSpace_iff

/-- The canonical literal of a value, given the recognized datatypes `ds`: an integer-valued
number is an `xsd:integer` when `integer ∈ ds` and an `xsd:decimal` otherwise. -/
def canonLit (ds : List DType) : DValue → Literal
  | .str s => .typed s DType.string.iri
  | .num q =>
    if q.den = 1 ∧ DType.integer ∈ ds then .typed (canonicalInteger q.num) DType.integer.iri
    else .typed ((canonicalDecimal? q).getD "") DType.decimal.iri
  | .bool b => .typed (canonicalBoolean b) DType.boolean.iri
  | .dateTime t => .typed t.canonical DType.dateTime.iri

/-- The canonical literal of a value in some value space has that value. -/
theorem canonLit_dvalue? {ds : List DType} {v : DValue} {d : DType} (h : v.InSpace d) :
    (v.canonLit ds).dvalue? = some v := by
  obtain ⟨lex, h⟩ := h
  rw [Literal.dvalue?_typed] at h
  cases v with
  | str s =>
    simp only [canonLit, Literal.dvalue?_typed, DType.lexValue]
    cases d <;> simp only [DType.lexValue] at h
    · split at h <;> simp_all
    all_goals first | (obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 h; cases e) | skip
  | num q =>
    -- the value comes from an integer or a decimal: a finite expansion
    have hk : ∃ k, q.den ∣ 10 ^ k := by
      cases d <;> simp only [DType.lexValue] at h
      · split at h <;> simp at h
      · obtain ⟨n, -, e⟩ := Option.map_eq_some_iff.1 h
        simp only [num.injEq] at e; subst e; exact ⟨0, by simp⟩
      · obtain ⟨q', hq, e⟩ := Option.map_eq_some_iff.1 h
        simp only [num.injEq] at e; subst e; exact parseDecimal_den hq
      · obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 h; cases e
      · obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 h; cases e
    obtain ⟨k, hk⟩ := hk
    simp only [canonLit]
    split
    · rename_i hc
      simp only [Literal.dvalue?_typed, DType.lexValue, parseInteger_canonical, Option.map_some,
        rat_den_one hc.1]
    · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 (canonicalDecimal?_isSome hk)
      simp only [hs, Option.getD_some, Literal.dvalue?_typed, DType.lexValue,
        parseDecimal_canonical q s hs, Option.map_some]
  | bool b =>
    simp only [canonLit, Literal.dvalue?_typed, DType.lexValue, parseBoolean_canonical,
      Option.map_some]
  | dateTime t =>
    simp only [canonLit, Literal.dvalue?_typed, DType.lexValue]
    cases d <;> simp only [DType.lexValue] at h
    · split at h <;> simp at h
    all_goals first
      | (obtain ⟨t', ht, e⟩ := Option.map_eq_some_iff.1 h
         simp only [dateTime.injEq] at e; subst e
         rw [DateTime.parse_canonical ht]; rfl)
      | (obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 h; cases e)

/-- The canonical literal of the value of a literal of a datatype in `ds` has a datatype in
`ds`. -/
theorem canonLit_recognized {ds : List DType} {lex : String} {d : DType} {v : DValue}
    (hd : d ∈ ds) (h : d.lexValue lex = some v) :
    DType.recognizes ds (v.canonLit ds).datatype = true := by
  apply DType.recognizes_iff.2
  cases d <;> simp only [DType.lexValue] at h
  · split at h <;> simp at h; subst h; exact ⟨_, hd, rfl⟩
  · obtain ⟨n, -, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [canonLit, Rat.den_intCast, true_and, hd, ite_true, Literal.datatype]
    exact ⟨_, hd, rfl⟩
  · obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [canonLit]
    split
    · rename_i hc; exact ⟨_, hc.2, rfl⟩
    · exact ⟨_, hd, rfl⟩
  · obtain ⟨b, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨_, hd, rfl⟩
  · obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨_, hd, rfl⟩

end DValue

/-- The datatype of the literal is one of `ds`. -/
def _root_.LeanRDF.Literal.recognized (ds : List DType) (l : Literal) : Bool :=
  DType.recognizes ds l.datatype

-- @tg: implements:: [[openspec:xsd-values#Canonical literals of values]]
/-- The canonical literal of the value of `l` when the datatype of `l` is in `ds` and `l` is
well-typed, and `l` otherwise. For `ds = []` it is `l`, definitionally. -/
def _root_.LeanRDF.Literal.vcanon (ds : List DType) (l : Literal) : Literal :=
  if l.recognized ds then
    match l.dvalue? with
    | some v => v.canonLit ds
    | none => l
  else l

theorem _root_.LeanRDF.Literal.vcanon_nil (l : Literal) : l.vcanon [] = l := rfl

theorem _root_.LeanRDF.Literal.vcanon_of_not_recognized {ds : List DType} {l : Literal}
    (h : l.recognized ds = false) : l.vcanon ds = l := by
  simp [Literal.vcanon, h]

theorem _root_.LeanRDF.Literal.vcanon_of_dvalue?_none {ds : List DType} {l : Literal}
    (h : l.dvalue? = none) : l.vcanon ds = l := by
  simp [Literal.vcanon, h]

theorem _root_.LeanRDF.Literal.vcanon_of_dvalue? {ds : List DType} {l : Literal} {v : DValue}
    (hl : l.recognized ds = true) (h : l.dvalue? = some v) : l.vcanon ds = v.canonLit ds := by
  simp [Literal.vcanon, hl, h]

theorem _root_.LeanRDF.Literal.recognized_lang (ds : List DType) (s t : String) :
    (Literal.lang s t).recognized ds = false := by
  simp only [Literal.recognized, Literal.datatype, Bool.eq_false_iff]
  intro h
  obtain ⟨d, -, e⟩ := DType.recognizes_iff.1 h
  revert e; cases d <;> decide

theorem _root_.LeanRDF.Literal.recognized_dirLang (ds : List DType) (s t : String) (dir : Direction) :
    (Literal.dirLang s t dir).recognized ds = false := by
  simp only [Literal.recognized, Literal.datatype, Bool.eq_false_iff]
  intro h
  obtain ⟨d, -, e⟩ := DType.recognizes_iff.1 h
  revert e; cases d <;> decide

theorem _root_.LeanRDF.Literal.vcanon_lang (ds : List DType) (s t : String) :
    (Literal.lang s t).vcanon ds = .lang s t :=
  Literal.vcanon_of_not_recognized (Literal.recognized_lang ds s t)

theorem _root_.LeanRDF.Literal.vcanon_dirLang (ds : List DType) (s t : String) (dir : Direction) :
    (Literal.dirLang s t dir).vcanon ds = .dirLang s t dir :=
  Literal.vcanon_of_not_recognized (Literal.recognized_dirLang ds s t dir)

/-- An `xsd:string` literal is its own canonical literal. -/
theorem _root_.LeanRDF.Literal.vcanon_string (ds : List DType) (s : String) :
    (Literal.typed s Vocab.xsd.string).vcanon ds = .typed s Vocab.xsd.string := by
  rw [← DType.iri_string]
  cases h : (Literal.typed s DType.string.iri).dvalue? with
  | none => exact Literal.vcanon_of_dvalue?_none h
  | some v =>
    unfold Literal.vcanon
    split
    · rw [h]
      rw [Literal.dvalue?_typed] at h
      simp only [DType.lexValue] at h
      split at h <;> simp at h; subst h; rfl
    · rfl

-- @tg: implements:: [[openspec:xsd-values#Canonical literals of values]]
/-- `vcanon` keeps the value. -/
theorem _root_.LeanRDF.Literal.dvalue?_vcanon {ds : List DType} {l : Literal} {v : DValue}
    (h : l.dvalue? = some v) : (l.vcanon ds).dvalue? = some v := by
  unfold Literal.vcanon
  split
  · rw [h]
    obtain ⟨lex, d, rfl, hv⟩ := Literal.dvalue?_eq_some h
    exact DValue.canonLit_dvalue? (d := d) ⟨lex, h⟩
  · exact h

/-- `vcanon` keeps a literal of `ds` in `ds`. -/
theorem _root_.LeanRDF.Literal.recognized_vcanon {ds : List DType} {l : Literal}
    (hl : l.recognized ds = true) : (l.vcanon ds).recognized ds = true := by
  cases h : l.dvalue? with
  | none => rw [Literal.vcanon_of_dvalue?_none h]; exact hl
  | some v =>
    rw [Literal.vcanon_of_dvalue? hl h]
    obtain ⟨lex, d, rfl, hv⟩ := Literal.dvalue?_eq_some h
    obtain ⟨d', hd', e⟩ := DType.recognizes_iff.1 hl
    cases DType.iri_inj e
    exact DValue.canonLit_recognized hd' hv

/-- `vcanon` is idempotent: a canonical literal is its own canonical literal. -/
theorem _root_.LeanRDF.Literal.vcanon_vcanon {ds : List DType} (l : Literal) :
    (l.vcanon ds).vcanon ds = l.vcanon ds := by
  cases hl : l.recognized ds with
  | false => rw [Literal.vcanon_of_not_recognized hl, Literal.vcanon_of_not_recognized hl]
  | true =>
    cases hv : l.dvalue? with
    | none => rw [Literal.vcanon_of_dvalue?_none hv, Literal.vcanon_of_dvalue?_none hv]
    | some v =>
      rw [Literal.vcanon_of_dvalue? (Literal.recognized_vcanon hl) (Literal.dvalue?_vcanon hv),
        Literal.vcanon_of_dvalue? hl hv]

-- @tg: implements:: [[openspec:xsd-values#Canonical literals of values]]
/-- On well-typed literals of datatypes in `ds`, `vcanon` identifies exactly the literals with
equal values. -/
theorem _root_.LeanRDF.Literal.vcanon_eq_iff {ds : List DType} {l l' : Literal} {v v' : DValue}
    (hl : l.recognized ds = true) (hl' : l'.recognized ds = true)
    (h : l.dvalue? = some v) (h' : l'.dvalue? = some v') :
    l.vcanon ds = l'.vcanon ds ↔ v = v' := by
  constructor
  · intro e
    have a := Literal.dvalue?_vcanon (ds := ds) h
    have b := Literal.dvalue?_vcanon (ds := ds) h'
    rw [e, b] at a
    exact (Option.some.inj a).symm
  · rintro rfl
    rw [Literal.vcanon_of_dvalue? hl h, Literal.vcanon_of_dvalue? hl' h']

end LeanRDF.Xsd
