import LeanRDF

/-! Scenarios of the `xsd-values` capability. -/

namespace LeanRDF.Tests.XsdValues

open Xsd

private def lit (lex local_ : String) : Literal := .typed lex ⟨Xsd.ns ++ local_⟩

private def intOf (l : Literal) : Option Int :=
  match l.value? with | some (.integer n) => some n | _ => none

private def dblOf (l : Literal) : Option Float :=
  match l.value? with | some (.double f) => some f | _ => none

private def cmp (a b : Literal) : Option Ordering := do (← a.value?).compare? (← b.value?)

-- @tg: verifies:: [[openspec:xsd-values#Lexical-to-value mapping#Equal values from different lexical forms]] {level: unit}
#guard intOf (lit "01" "integer") == some 1 && intOf (lit "+1" "integer") == some 1 &&
  intOf (lit "1" "integer") == some 1 && intOf (lit " 7 " "int") == some 7

-- @tg: verifies:: [[openspec:xsd-values#Lexical-to-value mapping#Ill-typed literals have no value]] {level: unit}
#guard (lit "abc" "integer").value?.isNone && (lit "300" "byte").value?.isNone &&
  (lit "1.5" "integer").value?.isNone && (lit "-1" "nonNegativeInteger").value?.isNone &&
  (Literal.lang "x" "en").value?.isNone && (lit "1" "gYear").value?.isNone

-- @tg: verifies:: [[openspec:xsd-values#Lexical-to-value mapping#Special doubles]] {level: unit}
#guard (dblOf (lit "INF" "double")).any (fun f => f.isInf && f > 0) &&
  (dblOf (lit "-INF" "double")).any (fun f => f.isInf && f < 0) &&
  dblOf (lit "1.5e3" "double") == some 1500.0 && (dblOf (lit "NaN" "double")).any Float.isNaN &&
  (lit "1.5x" "double").value?.isNone && (lit "." "double").value?.isNone

-- @tg: verifies:: [[openspec:xsd-values#Canonical forms#Canonical decimal]] {level: unit}
#guard ((lit "01.50" "decimal").value?.bind XsdValue.canonical?) == some "1.5" &&
  ((lit "-0.050" "decimal").value?.bind XsdValue.canonical?) == some "-0.05" &&
  ((lit "3.0" "decimal").value?.bind XsdValue.canonical?) == some "3" &&
  canonicalDecimal? (mkRat 1 3) == none

#guard canonicalInteger (-42) == "-42" && canonicalInteger 0 == "0" &&
  canonicalDouble 1500.0 == "1.5E3" && canonicalDouble 0.1 == "1.0E-1" &&
  canonicalDouble (-2.0) == "-2.0E0" && canonicalDouble 0.0 == "0.0E0"

-- @tg: verifies:: [[openspec:xsd-values#Canonical forms#Round-trip theorems]] {level: unit}
/-- info: 'LeanRDF.Xsd.parseInteger_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parseInteger_canonical
/-- info: 'LeanRDF.Xsd.parseDecimal_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parseDecimal_canonical
/-- info: 'LeanRDF.Xsd.parseBoolean_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parseBoolean_canonical

-- @tg: verifies:: [[openspec:xsd-values#Value comparison#Promotion]] {level: unit}
#guard cmp (lit "2" "integer") (lit "1.5" "decimal") == some .gt &&
  cmp (lit "2" "integer") (lit "2.0E0" "double") == some .eq &&
  cmp (lit "1.25" "decimal") (lit "1.250" "decimal") == some .eq &&
  cmp (lit "1" "float") (lit "2" "double") == some .lt

-- @tg: verifies:: [[openspec:xsd-values#Value comparison#Incomparable values]] {level: unit}
#guard cmp (lit "a" "string") (lit "1" "integer") == none &&
  cmp (lit "NaN" "double") (lit "1" "integer") == none &&
  cmp (lit "NaN" "double") (lit "NaN" "double") == none &&
  cmp (lit "a" "string") (lit "b" "string") == some .lt &&
  cmp (lit "false" "boolean") (lit "1" "boolean") == some .lt

-- @tg: verifies:: [[openspec:xsd-values#Value comparison#Comparison theorems]] {level: unit}
/-- info: 'LeanRDF.Xsd.compare_integer_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compare_integer_iff
/-- info: 'LeanRDF.Xsd.compare_decimal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms compare_decimal_iff

private def dt (s : String) : Literal := lit s "dateTime"

-- @tg: verifies:: [[openspec:xsd-values#dateTime comparison#Timezones normalize]] {level: unit}
#guard cmp (dt "2026-01-01T10:00:00+02:00") (dt "2026-01-01T08:00:00Z") == some .eq &&
  cmp (dt "2025-12-31T23:59:59Z") (dt "2026-01-01T00:00:00Z") == some .lt &&
  cmp (dt "2026-01-01T24:00:00") (dt "2026-01-02T00:00:00") == some .eq

-- @tg: verifies:: [[openspec:xsd-values#dateTime comparison#Indeterminate order]] {level: unit}
#guard cmp (dt "2026-01-01T10:00:00") (dt "2026-01-01T10:00:00Z") == none &&
  cmp (dt "2026-01-01T10:00:00") (dt "2026-01-03T10:00:00Z") == some .lt

#guard (dt "2026-02-29T00:00:00").value?.isNone && (dt "2024-02-29T00:00:00").value?.isSome &&
  (dt "2026-01-01T10:00:00+15:00").value?.isNone && (dt "26-01-01T10:00:00").value?.isNone

-- The canonical form keeps the timezone (XSD 1.1 §3.3.7.2, `dateTimeCanonicalMap`).
#guard ((dt "2026-01-01T10:00:00.50+02:00").value?.bind XsdValue.canonical?) ==
  some "2026-01-01T10:00:00.5+02:00" &&
  ((dt "2026-01-01T10:00:00-00:00").value?.bind XsdValue.canonical?) == some "2026-01-01T10:00:00Z" &&
  ((dt "2026-12-31T24:00:00").value?.bind XsdValue.canonical?) == some "2027-01-01T00:00:00" &&
  ((dt "-0045-01-01T00:00:00.125-14:00").value?.bind XsdValue.canonical?) ==
    some "-0045-01-01T00:00:00.125-14:00"

/-! ## Recognized datatypes -/

private def L (lex : String) (d : DType) : Literal := .typed lex d.iri

-- @tg: verifies:: [[openspec:xsd-values#Recognized datatypes and their values#Integers and decimals share values]] {level: unit}
#guard (L "1" .integer).dvalue? == some (.num 1) && (L "01" .integer).dvalue? == some (.num 1) &&
  (L "1.0" .decimal).dvalue? == some (.num 1) &&
  (DValue.num 1).inSpace .integer && (DValue.num 1).inSpace .decimal

example : (DValue.num 1).InSpace .integer ∧ (DValue.num 1).InSpace .decimal := by decide +kernel

-- @tg: verifies:: [[openspec:xsd-values#Recognized datatypes and their values#Unrecognized and ill-typed literals have no value]] {level: unit}
#guard (lit "1.5E0" "double").dvalue?.isNone && (L "c" .integer).dvalue?.isNone &&
  (L "a\x00b" .string).dvalue?.isNone && (Literal.lang "x" "en").dvalue?.isNone

-- @tg: verifies:: [[openspec:xsd-values#Recognized datatypes and their values#Derived integer types are not recognized]] {level: unit}
#guard (lit "1" "int").value?.isSome && (lit "01" "long").value?.isSome &&
  (lit "1" "int").dvalue?.isNone && (lit "01" "long").dvalue?.isNone

-- @tg: verifies:: [[openspec:xsd-values#Recognized datatypes and their values#A non-integer is not in the integer space]] {level: unit}
example : ¬ (DValue.num (3 / 2)).InSpace .integer ∧ (DValue.num (3 / 2)).InSpace .decimal := by
  decide +kernel

-- @tg: verifies:: [[openspec:xsd-values#Ill-typed strings have no value#A string with U+0000 has no value]] {level: unit}
theorem string_u0000 :
    (L "a\x00b" .string).dvalue? = none ∧ (L "ab" .string).dvalue? = some (.str "ab") := by
  simp [L, Literal.dvalue?_typed, DType.lexValue, isStringLexical, isXmlChar]

/-- `dvalue?` is `Literal.value?` followed by `DValue.ofXsd?` on the five IRIs, apart from the
lexical check on `xsd:string`: the same lexical mappings give the values. -/
theorem dvalue?_eq_value? (d : DType) (lex : String) :
    (Literal.typed lex d.iri).dvalue? =
      if d = .string ∧ isStringLexical lex = false then none
      else (Literal.typed lex d.iri).value?.bind (DValue.ofXsd? d) := by
  have h : localName? d.iri = some d.name := by cases d <;> decide +kernel
  rw [Literal.dvalue?_typed]
  cases d <;> simp only [DType.lexValue, Literal.value?, h, DType.name] <;>
    cases hs : isStringLexical lex <;>
    simp [DValue.ofXsd?, integerTypes, Option.map, Option.bind] <;>
    (try split) <;> simp_all [DValue.ofXsd?]

/-! ## Canonical literals -/

-- @tg: verifies:: [[openspec:xsd-values#Canonical literals of values#Non-canonical forms are normalized]] {level: unit}
#guard (L "042" .integer).vcanon [.integer, .decimal] == L "42" .integer &&
  (L "1.0" .decimal).vcanon [.integer, .decimal] == L "1" .integer &&
  (L "2026-01-01T24:00:00Z" .dateTime).vcanon [.integer, .decimal] ==
    L "2026-01-01T24:00:00Z" .dateTime &&
  (L "1.0" .decimal).vcanon [.decimal] == L "1" .decimal &&
  (L "01.50" .decimal).vcanon [.integer, .decimal] == L "1.5" .decimal

-- @tg: verifies:: [[openspec:xsd-values#Canonical literals of values#Equal values give equal canonical literals]] {level: unit}
#guard (L "2026-01-01T24:00:00Z" .dateTime).vcanon [.dateTime] ==
    (L "2026-01-02T00:00:00Z" .dateTime).vcanon [.dateTime] &&
  (L "2026-01-01T24:00:00Z" .dateTime).vcanon [.dateTime] == L "2026-01-02T00:00:00Z" .dateTime

-- @tg: verifies:: [[openspec:xsd-values#Canonical literals of values#Unrecognized literals are left alone]] {level: unit}
#guard (lit "01" "int").vcanon DType.all == lit "01" "int"

-- @tg: verifies:: [[openspec:xsd-values#Canonical literals of values#Round-trip theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Literal.dvalue?_vcanon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Literal.dvalue?_vcanon
/-- info: 'LeanRDF.Literal.vcanon_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Literal.vcanon_eq_iff
/-- info: 'LeanRDF.Xsd.DateTime.parse_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DateTime.parse_canonical

/-! ## Semantic value order -/

private def dv (l : Literal) : Option DValue := l.dvalue?
private def dcmp (a b : Literal) : Option Ordering := do (← dv a).compare? (← dv b)

-- @tg: verifies:: [[openspec:xsd-values#Semantic value order#Numbers compare across integer and decimal]] {level: unit}
#guard dv (lit "2" "integer") == some (.num 2) && dv (lit "1.5" "decimal") == some (.num (3/2))
#guard dcmp (lit "2" "integer") (lit "1.5" "decimal") == some .gt
#guard dcmp (lit "18.0" "decimal") (lit "018" "integer") == some .eq
example : DValue.Lt (.num (3/2)) (.num 2) :=
  ((DValue.compare?_spec (.num 2) (.num (3/2))).2.2).1 (by decide +kernel)

-- @tg: verifies:: [[openspec:xsd-values#Semantic value order#Indeterminate dateTime pairs are incomparable]] {level: unit}
#guard dcmp (dt "2026-01-01T10:00:00") (dt "2026-01-01T10:00:00Z") == none
#guard dcmp (dt "2026-01-01T10:00:00") (dt "2026-01-03T10:00:00Z") == some .lt
-- the same instant with different timezones: XSD-equal, but not the same value
#guard dcmp (dt "2026-01-01T10:00:00+02:00") (dt "2026-01-01T08:00:00Z") == none
#guard dcmp (dt "2026-01-01T10:00:00+02:00") (dt "2026-01-01T10:00:00+02:00") == some .eq
example : ∀ x y, dv (dt "2026-01-01T10:00:00") = some x → dv (dt "2026-01-01T10:00:00Z") = some y →
    ¬ x.Lt y ∧ ¬ y.Lt x := by
  intro x y hx hy
  have hc : x.compare? y = none := by
    -- native: string-op
    have : dcmp (dt "2026-01-01T10:00:00") (dt "2026-01-01T10:00:00Z") = none := by native_decide
    simpa [dcmp, hx, hy] using this
  obtain ⟨h1, -, h3⟩ := DValue.compare?_spec x y
  exact ⟨fun h => (by rw [← h1, hc] at h; cases h), fun h => (by rw [← h3, hc] at h; cases h)⟩

-- @tg: verifies:: [[openspec:xsd-values#Semantic value order#Values of different kinds are incomparable]] {level: unit}
#guard DValue.compare? (.num 1) (.bool true) == none
#guard dcmp (lit "1" "integer") (lit "true" "boolean") == none &&
  dcmp (lit "a" "string") (lit "1" "integer") == none
#guard dcmp (lit "a" "string") (lit "b" "string") == some .lt &&
  dcmp (lit "false" "boolean") (lit "true" "boolean") == some .lt
example : ¬ DValue.Lt (.num 1) (.bool true) := fun h => nomatch h

-- @tg: verifies:: [[openspec:xsd-values#Semantic value order#Order theorems are axiom-clean]] {level: unit}
/-- info: 'LeanRDF.Xsd.DValue.compare?_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DValue.compare?_spec
/-- info: 'LeanRDF.Xsd.DateTime.compare?_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms DateTime.compare?_spec

end LeanRDF.Tests.XsdValues
