module
public import LeanRDF.Xsd.Value
public import LeanRDF.Xsd.Recognized

@[expose] public section

/-!
# Comparing XSD values

`XsdValue.compare?` orders values the way SPARQL 1.1's operator mapping (§17.3) and XPath's
`op:numeric-less-than`, `op:numeric-equal`, `fn:compare`, `op:boolean-less-than` and
`op:dateTime-less-than` do. Numbers are promoted along integer → decimal → float → double;
integers and decimals compare exactly as rationals. Incomparable pairs (a string and a number,
`NaN`, an indeterminate `dateTime` pair) give `none`.

`DValue.compare?` orders the values of the five recognized datatypes exactly, without floats:
`DValue.Lt` is the semantic order within a kind, and `DValue.compare?_spec` proves that the
decision procedure agrees with it.
-/

namespace LeanRDF.Xsd

/-- A number after promotion: exact (integer or decimal) or a float. -/
inductive Num
  | exact (q : Rat)
  | approx (f : Float)

/-- Rationals as floats, for comparing with `float` and `double`. -/
def ratToFloat (q : Rat) : Float := Float.ofInt q.num / Float.ofNat q.den

/-- The numeric value of a value, if it is a number. -/
def XsdValue.num? : XsdValue → Option Num
  | .integer n => some (.exact n)
  | .decimal q => some (.exact q)
  | .float f | .double f => some (.approx f)
  | _ => none

/-- Compare two floats; `none` when either is `NaN`. -/
def floatCompare (a b : Float) : Option Ordering :=
  if a.isNaN || b.isNaN then none
  else if a < b then some .lt else if a == b then some .eq else some .gt

/-- Compare two numbers with promotion. -/
def Num.compare? : Num → Num → Option Ordering
  | .exact a, .exact b => some (DateTime.ratCompare a b)
  | .exact a, .approx b => floatCompare (ratToFloat a) b
  | .approx a, .exact b => floatCompare a (ratToFloat b)
  | .approx a, .approx b => floatCompare a b

-- @tg: implements:: [[openspec:xsd-values#Value comparison]]
/-- Compare two values: numbers with promotion, strings by code point, booleans with
`false < true`, `dateTime` on the timeline; `none` for incomparable pairs. -/
def XsdValue.compare? (a b : XsdValue) : Option Ordering :=
  match a.num?, b.num? with
  | some x, some y => x.compare? y
  | _, _ =>
    match a, b with
    | .string x, .string y => some (compare x y)
    | .boolean x, .boolean y => some (compare x y)
    | .dateTime x, .dateTime y => x.compare? y
    | _, _ => none

/-- On integers, `compare?` is the order and equality of `Int`. -/
theorem compare_integer_iff (a b : Int) :
    ((XsdValue.integer a).compare? (.integer b) = some .lt ↔ a < b) ∧
    ((XsdValue.integer a).compare? (.integer b) = some .eq ↔ a = b) := by
  simp only [XsdValue.compare?, XsdValue.num?, Num.compare?, Option.some.injEq,
    ratCompare_lt, ratCompare_eq, Rat.intCast_lt_intCast, Rat.intCast_inj]
  exact ⟨trivial, trivial⟩

/-- On decimals, `compare?` is the order and equality of `Rat`. -/
theorem compare_decimal_iff (a b : Rat) :
    ((XsdValue.decimal a).compare? (.decimal b) = some .lt ↔ a < b) ∧
    ((XsdValue.decimal a).compare? (.decimal b) = some .eq ↔ a = b) := by
  simp only [XsdValue.compare?, XsdValue.num?, Num.compare?, Option.some.injEq,
    ratCompare_lt, ratCompare_eq]
  exact ⟨trivial, trivial⟩

/-- An integer and a decimal compare as rationals. -/
theorem compare_integer_decimal (a : Int) (b : Rat) :
    (XsdValue.integer a).compare? (.decimal b) = some (DateTime.ratCompare a b) := rfl

/-! ## The semantic order of recognized values -/

namespace DValue

/-- The semantic order within a kind (XSD 1.1 Part 2 §3.3): numbers as rationals, `false <
true`, strings by code point, and `dateTime` values in the order of XSD 1.1 §3.3.7.3
(`DateTime.Lt`: on the UTC timeline, when the order does not depend on a missing timezone).
Values of different kinds are unordered. -/
inductive Lt : DValue → DValue → Prop
  | num {a b : Rat} : a < b → Lt (.num a) (.num b)
  | bool : Lt (.bool false) (.bool true)
  | str {a b : String} : a < b → Lt (.str a) (.str b)
  | dateTime {a b : DateTime} : a.Lt b → Lt (.dateTime a) (.dateTime b)

/-- Compare two strings by code point. -/
def strCompare (a b : String) : Ordering := if a < b then .lt else if a = b then .eq else .gt

/-- Compare two booleans, `false < true`. -/
def boolCompare : Bool → Bool → Ordering
  | false, true => .lt
  | true, false => .gt
  | _, _ => .eq

-- @tg: implements:: [[openspec:xsd-values#Semantic value order]]
/-- Decide the semantic order: `some .lt`, `.eq` or `.gt` when the values are ordered or equal,
`none` for values of different kinds and for `dateTime` values that are neither ordered nor
identical (an indeterminate pair, or the same instant with different timezones). -/
def compare? : DValue → DValue → Option Ordering
  | .num a, .num b => some (DateTime.ratCompare a b)
  | .str a, .str b => some (strCompare a b)
  | .bool a, .bool b => some (boolCompare a b)
  | .dateTime a, .dateTime b =>
    if a = b then some .eq
    else
      match DateTime.compare? a b with
      | some .eq => none
      | r => r
  | .num _, .str _ | .num _, .bool _ | .num _, .dateTime _ => none
  | .str _, .num _ | .str _, .bool _ | .str _, .dateTime _ => none
  | .bool _, .num _ | .bool _, .str _ | .bool _, .dateTime _ => none
  | .dateTime _, .num _ | .dateTime _, .str _ | .dateTime _, .bool _ => none

private theorem strCompare_spec (a b : String) :
    (strCompare a b = .lt ↔ a < b) ∧ (strCompare a b = .eq ↔ a = b) ∧
      (strCompare a b = .gt ↔ b < a) := by
  unfold strCompare
  by_cases h : a < b
  · have h1 : a ≠ b := fun e => by subst e; exact Std.lt_irrefl h
    have h2 : ¬ b < a := Std.Asymm.asymm _ _ h
    simp [h, h1, h2]
  · by_cases e : a = b
    · subst e; simp [h]
    · have : b < a := Std.lt_of_le_of_ne h (Ne.symm e)
      simp [h, e, this]

theorem Lt.irrefl : ∀ (a : DValue), ¬ Lt a a
  | .num _, .num h => Rat.lt_irrefl h
  | .str _, .str h => Std.lt_irrefl h
  | .dateTime d, .dateTime h => DateTime.Lt.irrefl d h

-- @tg: implements:: [[openspec:xsd-values#Semantic value order]]
/-- `compare?` decides the semantic order: `lt` exactly when `a` is before `b`, `eq` exactly when
the values are equal, `gt` exactly when `b` is before `a`. -/
theorem compare?_spec (a b : DValue) :
    (compare? a b = some .lt ↔ Lt a b) ∧ (compare? a b = some .eq ↔ a = b) ∧
      (compare? a b = some .gt ↔ Lt b a) := by
  cases a <;> cases b
  case str.str a b =>
    obtain ⟨h1, h2, h3⟩ := strCompare_spec a b
    simp only [compare?, Option.some.injEq, DValue.str.injEq]
    exact ⟨h1.trans ⟨.str, fun h => by cases h; assumption⟩, h2,
      h3.trans ⟨.str, fun h => by cases h; assumption⟩⟩
  case num.num a b =>
    simp only [compare?, Option.some.injEq, DValue.num.injEq]
    exact ⟨(ratCompare_lt a b).trans ⟨.num, fun h => by cases h; assumption⟩, ratCompare_eq a b,
      (ratCompare_gt a b).trans ⟨.num, fun h => by cases h; assumption⟩⟩
  case bool.bool a b =>
    simp only [compare?, Option.some.injEq, DValue.bool.injEq]
    cases a <;> cases b <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intro h <;>
      first | exact .bool | rfl | (cases h; done) | (simp [boolCompare] at h)
  case dateTime.dateTime a b =>
    obtain ⟨h1, -, h3⟩ := DateTime.compare?_spec a b
    simp only [compare?, DValue.dateTime.injEq]
    by_cases e : a = b
    · subst e
      simp only [ite_true, Option.some.injEq, reduceCtorEq, false_iff]
      exact ⟨fun h => by cases h; exact DateTime.Lt.irrefl _ (by assumption), trivial,
        fun h => by cases h; exact DateTime.Lt.irrefl _ (by assumption)⟩
    · simp only [e, ite_false, iff_false]
      refine ⟨?_, ?_, ?_⟩
      · split
        · rename_i hc; rw [hc] at h1; simp only [Option.some.injEq, reduceCtorEq, false_iff] at h1
          exact ⟨fun h => (nomatch h), fun h => by cases h; exact absurd (by assumption) h1⟩
        · exact h1.trans ⟨.dateTime, fun h => by cases h; assumption⟩
      · split
        · simp
        · rename_i r hc; intro h; rw [h] at hc; exact hc rfl
      · split
        · rename_i hc; rw [hc] at h3; simp only [Option.some.injEq, reduceCtorEq, false_iff] at h3
          exact ⟨fun h => (nomatch h), fun h => by cases h; exact absurd (by assumption) h3⟩
        · exact h3.trans ⟨.dateTime, fun h => by cases h; assumption⟩
  all_goals exact ⟨⟨fun h => by simp [compare?] at h, fun h => by cases h⟩,
    ⟨fun h => by simp [compare?] at h, fun h => by cases h⟩,
    ⟨fun h => by simp [compare?] at h, fun h => by cases h⟩⟩

end DValue

end LeanRDF.Xsd
