module
public import LeanRDF.Xsd.Lexical

@[expose] public section

/-!
# `xsd:dateTime`

The `xsd:dateTime` value space of XML Schema 1.1 Part 2 §3.3.7: a date and time of day with an
optional timezone offset. Values are compared on the UTC timeline (§3.3.7.3 and §E.3.3); a value
without a timezone is compared with one that has a timezone only when the order does not depend on
the missing offset, which can range over −14:00 to +14:00.
-/

namespace LeanRDF.Xsd

/-- An `xsd:dateTime` value: `tz` is the offset in minutes, `none` when absent. `24:00:00` is
read as `00:00:00` of the next day. -/
structure DateTime where
  year : Int
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Rat
  tz : Option Int
  deriving DecidableEq, Repr

namespace DateTime

/-- Leap years of the proleptic Gregorian calendar. -/
def isLeap (y : Int) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

/-- The number of days in a month. -/
def daysIn (y : Int) (m : Nat) : Nat :=
  match m with
  | 2 => if isLeap y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- Days since 1970-01-01 of a proleptic Gregorian date (the civil-from-days inverse). -/
def daysFromCivil (y : Int) (m d : Nat) : Int :=
  let y := if m ≤ 2 then y - 1 else y
  let era := y / 400
  let yoe := y - era * 400
  let mp : Int := if m > 2 then m - 3 else m + 9
  let doy := (153 * mp + 2) / 5 + d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- The position on the timeline in seconds, a missing timezone read as UTC. -/
def timeline (v : DateTime) : Rat :=
  ((daysFromCivil v.year v.month v.day * 86400 + v.hour * 3600 + v.minute * 60 - v.tz.getD 0 * 60
    : Int) : Rat) + v.second

/-- Compare two rationals. -/
def ratCompare (a b : Rat) : Ordering := if a < b then .lt else if a = b then .eq else .gt

-- @tg: implements:: [[openspec:xsd-values#dateTime comparison]]
/-- Compare two `dateTime` values (XSD 1.1 §3.3.7.3, §E.3.3): `none` when the order is
indeterminate because exactly one value lacks a timezone. -/
def compare? (a b : DateTime) : Option Ordering :=
  let w : Rat := 14 * 3600
  match a.tz, b.tz with
  | some _, none =>
    -- b may lie anywhere in [b - 14h, b + 14h] on the timeline
    if a.timeline < b.timeline - w then some .lt
    else if a.timeline > b.timeline + w then some .gt else none
  | none, some _ =>
    if a.timeline + w < b.timeline then some .lt
    else if a.timeline - w > b.timeline then some .gt else none
  | _, _ => some (ratCompare a.timeline b.timeline)

private def digitsN (l : List Char) (n : Nat) : Option (Nat × List Char) :=
  let ds := l.take n
  if ds.length = n then (parseDigits ds).map (·, l.drop n) else none

private def expectC (c : Char) : List Char → Option (List Char)
  | x :: l => if x == c then some l else none
  | [] => none

/-- An optional leading `-`. -/
private def negSplit : List Char → Bool × List Char
  | '-' :: r => (true, r)
  | r => (false, r)

/-- The year: an optional `-`, then at least four digits, without a leading zero beyond four. -/
private def yearPart (l : List Char) : Option (Int × List Char) :=
  let (neg, l) := negSplit l
  let yds := l.takeWhile Char.isDigit
  if yds.length < 4 || (yds.length > 4 && yds.head? == some '0') then none
  else (parseDigits yds).map fun (y : Nat) => (if neg then -(y : Int) else y, l.drop yds.length)

/-- The optional fractional seconds: `.` and at least one digit. -/
private def fracPart : List Char → Option (Rat × List Char)
  | '.' :: r =>
    let fs := r.takeWhile Char.isDigit
    if fs.isEmpty then none
    else (parseDigits fs).map fun (n : Nat) => (mkRat (n : Int) (10 ^ fs.length), r.drop fs.length)
  | r => some ((0 : Rat), r)

/-- The optional timezone: `Z`, or a sign and `hh:mm` up to `14:00`, in minutes. -/
private def tzPart : List Char → Option (Option Int)
  | [] => some none
  | ['Z'] => some (some 0)
  | c :: r =>
    if c != '+' && c != '-' then none else do
    let (th, r) ← digitsN r 2
    let r ← expectC ':' r
    let (tm, r) ← digitsN r 2
    if !r.isEmpty || tm > 59 || th > 14 || (th == 14 && tm != 0) then none
    else
      let off : Int := th * 60 + tm
      some (some (if c == '-' then -off else off))

/-- Check the fields and build the value; `24:00:00` becomes `00:00:00` of the next day. -/
private def build (year : Int) (mo d h mi sec : Nat) (frac : Rat) (tz : Option Int) :
    Option DateTime :=
  if mo < 1 || mo > 12 || d < 1 || d > daysIn year mo || mi > 59 || sec > 59 then none
  else if h > 24 || (h == 24 && (mi != 0 || sec != 0 || frac != 0)) then none
  else
    let v : DateTime := { year, month := mo, day := d, hour := h, minute := mi,
                          second := (sec : Rat) + frac, tz }
    if h == 24 then
      -- 24:00:00 is the first instant of the next day
      let (y', m', d') :=
        if d < daysIn year mo then (year, mo, d + 1)
        else if mo < 12 then (year, mo + 1, 1) else (year + 1, 1, 1)
      some { v with year := y', month := m', day := d', hour := 0 }
    else some v

/-- The `xsd:dateTime` lexical mapping on characters, after whitespace is removed. -/
@[no_expose] def parseChars (l : List Char) : Option DateTime := do
  let (year, l) ← yearPart l
  let l ← expectC '-' l
  let (mo, l) ← digitsN l 2
  let l ← expectC '-' l
  let (d, l) ← digitsN l 2
  let l ← expectC 'T' l
  let (h, l) ← digitsN l 2
  let l ← expectC ':' l
  let (mi, l) ← digitsN l 2
  let l ← expectC ':' l
  let (sec, l) ← digitsN l 2
  let (frac, l) ← fracPart l
  let tz ← tzPart l
  build year mo d h mi sec frac tz

/-- The `xsd:dateTime` lexical mapping (XSD 1.1 §3.3.7.2):
`-?YYYY-MM-DDThh:mm:ss(.s+)?(Z|(+|-)hh:mm)?`. -/
@[no_expose] def parse (s : String) : Option DateTime := parseChars (trimWS s.toList)

/-- Two digits of `n < 100`. -/
def pad2Chars (n : Nat) : List Char := [digitChar (n / 10 % 10), digitChar (n % 10)]

/-- The year: a `-` for negative years, at least four digits, no other leading zeros. -/
def yearChars (y : Int) : List Char :=
  (if y < 0 then ['-'] else []) ++
    (List.replicate (4 - (digitsOf y.natAbs).length) '0' ++ digitsOf y.natAbs)

/-- The fractional seconds of `0 ≤ f < 1`: `.` and the fewest digits, nothing for `0` or for an
infinite expansion. -/
def fracChars (f : Rat) : List Char :=
  match decimalPlaces? f with
  | some k =>
    if k = 0 then []
    else
      let ds := digitsOf (f.num.natAbs * (10 ^ k / f.den))
      '.' :: (List.replicate (k - ds.length) '0' ++ ds)
  | none => []

/-- The timezone: nothing, `Z` for UTC, or a sign and `hh:mm`. -/
def tzChars : Option Int → List Char
  | none => []
  | some off =>
    if off = 0 then ['Z']
    else (if off < 0 then '-' else '+') ::
      (pad2Chars (off.natAbs / 60) ++ ':' :: pad2Chars (off.natAbs % 60))

/-- The canonical lexical form on characters. -/
def canonicalChars (v : DateTime) : List Char :=
  let whole := v.second.floor.toNat
  yearChars v.year ++ '-' :: (pad2Chars v.month ++ '-' :: (pad2Chars v.day ++ 'T' ::
    (pad2Chars v.hour ++ ':' :: (pad2Chars v.minute ++ ':' :: (pad2Chars whole ++
      (fracChars (v.second - (whole : Rat)) ++ tzChars v.tz))))))

/-- The canonical lexical form (XSD 1.1 §3.3.7.2, `dateTimeCanonicalMap`): the fields as they
are, the seconds without trailing zeros, and the timezone kept, written `Z` when it is zero. -/
@[no_expose] def canonical (v : DateTime) : String := String.ofList (canonicalChars v)

/-! ## The order, transcribed -/

theorem _root_.LeanRDF.Xsd.ratCompare_gt (a b : Rat) : DateTime.ratCompare a b = .gt ↔ b < a := by
  unfold DateTime.ratCompare
  by_cases h : a < b
  · simp only [h, ite_true, reduceCtorEq, false_iff]; grind
  · by_cases e : a = b
    · subst e; simp [Rat.lt_irrefl]
    · simp only [h, e, ite_false, true_iff]; grind

theorem _root_.LeanRDF.Xsd.ratCompare_eq (a b : Rat) : DateTime.ratCompare a b = .eq ↔ a = b := by
  unfold DateTime.ratCompare
  by_cases h : a < b
  · simp only [h, ite_true, reduceCtorEq, false_iff]
    intro e; subst e; exact Rat.lt_irrefl h
  · by_cases e : a = b <;> simp [h, e]

theorem _root_.LeanRDF.Xsd.ratCompare_lt (a b : Rat) : DateTime.ratCompare a b = .lt ↔ a < b := by
  unfold DateTime.ratCompare
  by_cases h : a < b
  · simp [h]
  · by_cases e : a = b <;> simp [h, e]

/-- The value with the timezone offset `off` (in minutes) in place of a missing one; a value
with a timezone is left alone. -/
def withTz (v : DateTime) (off : Int) : DateTime :=
  match v.tz with
  | some _ => v
  | none => { v with tz := some off }

/-- The order of XSD 1.1 Part 2 §3.3.7.3 and §E.3.3, transcribed: `a` is before `b` when it is
before `b` on the UTC timeline for every offset in −14:00 … +14:00 that a missing timezone may
take (the same for both values when both lack one). -/
def Lt (a b : DateTime) : Prop :=
  ∀ off : Int, -840 ≤ off → off ≤ 840 → (a.withTz off).timeline < (b.withTz off).timeline

/-- Equality on the timeline (XSD 1.1 §3.3.7.3), for every offset a missing timezone may take. -/
def TimeEq (a b : DateTime) : Prop :=
  ∀ off : Int, -840 ≤ off → off ≤ 840 → (a.withTz off).timeline = (b.withTz off).timeline

theorem timeline_withTz_some {v : DateTime} {z : Int} (h : v.tz = some z) (off : Int) :
    (v.withTz off).timeline = v.timeline := by
  simp [withTz, h]

theorem timeline_withTz_none {v : DateTime} (h : v.tz = none) (off : Int) :
    (v.withTz off).timeline = v.timeline - ((off * 60 : Int) : Rat) := by
  simp only [withTz, h, timeline, Option.getD_some, Option.getD_none]
  grind

private theorem off60_le {off : Int} (h : off ≤ 840) : ((off * 60 : Int) : Rat) ≤ 50400 := by
  have := (Rat.intCast_le_intCast (a := off * 60) (b := 50400)).2 (by omega)
  simpa using this

private theorem off60_ge {off : Int} (h : -840 ≤ off) : -50400 ≤ ((off * 60 : Int) : Rat) := by
  have := (Rat.intCast_le_intCast (a := -50400) (b := off * 60)).2 (by omega)
  simpa using this

private theorem c840 : ((840 * 60 : Int) : Rat) = 50400 := by
  have : (840 * 60 : Int) = 50400 := by decide
  rw [this]; rfl

private theorem cm840 : ((-840 * 60 : Int) : Rat) = -50400 := by
  have : (-840 * 60 : Int) = -50400 := by decide
  rw [this]; rfl

private theorem c0 : ((0 * 60 : Int) : Rat) = 0 := by
  have : (0 * 60 : Int) = 0 := by decide
  rw [this]; rfl

private theorem c1 : ((1 * 60 : Int) : Rat) = 60 := by
  have : (1 * 60 : Int) = 60 := by decide
  rw [this]; rfl

-- @tg: implements:: [[openspec:xsd-values#Semantic value order]] {note: "the dateTime order"}
/-- `compare?` decides the transcribed XSD 1.1 order: `lt` exactly when `a` is before `b` for
every offset a missing timezone may take, `eq` when they are equal for every such offset, `gt`
when `b` is before `a`, and `none` otherwise (an indeterminate pair). -/
theorem compare?_spec (a b : DateTime) :
    (compare? a b = some .lt ↔ Lt a b) ∧ (compare? a b = some .eq ↔ TimeEq a b) ∧
      (compare? a b = some .gt ↔ Lt b a) := by
  have w : ((14 * 3600 : Rat)) = 50400 := by grind
  unfold compare?
  cases ha : a.tz <;> cases hb : b.tz
  · -- neither has a timezone
    simp only [Lt, TimeEq, timeline_withTz_none ha, timeline_withTz_none hb, ratCompare_lt,
      ratCompare_eq, ratCompare_gt, Option.some.injEq]
    refine ⟨⟨fun h o _ _ => by grind, fun h => by have := h 0 (by decide) (by decide); grind⟩,
      ⟨fun h o _ _ => by grind, fun h => by have := h 0 (by decide) (by decide); grind⟩,
      ⟨fun h o _ _ => by grind, fun h => by have := h 0 (by decide) (by decide); grind⟩⟩
  · -- only `b` has one
    rename_i zb
    simp only [Lt, TimeEq, timeline_withTz_none ha, timeline_withTz_some hb, w]
    generalize a.timeline = A; generalize b.timeline = B
    have h1 := @off60_le; have h2 := @off60_ge
    have e1 := c840; have e2 := cm840; have e3 := c0; have e4 := c1
    refine ⟨⟨fun h o hl hh => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h o hl hh => ?_, fun h => ?_⟩⟩
    · have := h2 hl; split at h <;> grind
    · have := h (-840) (by decide) (by decide); grind
    · split at h <;> (try split at h) <;> simp_all
    · have := h 0 (by decide) (by decide); have := h 1 (by decide) (by decide); grind
    · have := h1 hh; split at h <;> (try split at h) <;> grind
    · have := h 840 (by decide) (by decide)
      have hn : ¬ A + 50400 < B := by grind
      simp [hn]; grind
  · rename_i za
    simp only [Lt, TimeEq, timeline_withTz_some ha, timeline_withTz_none hb, w]
    generalize a.timeline = A; generalize b.timeline = B
    have h1 := @off60_le; have h2 := @off60_ge
    have e1 := c840; have e2 := cm840; have e3 := c0; have e4 := c1
    refine ⟨⟨fun h o hl hh => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h o hl hh => ?_, fun h => ?_⟩⟩
    · have := h1 hh; split at h <;> grind
    · have := h 840 (by decide) (by decide); grind
    · split at h <;> (try split at h) <;> simp_all
    · have := h 0 (by decide) (by decide); have := h 1 (by decide) (by decide); grind
    · have := h2 hl; split at h <;> (try split at h) <;> grind
    · have := h (-840) (by decide) (by decide)
      have hn : ¬ A < B - 50400 := by grind
      simp [hn]; grind
  · rename_i za zb
    simp only [Lt, TimeEq, timeline_withTz_some ha, timeline_withTz_some hb, ratCompare_lt,
      ratCompare_eq, ratCompare_gt, Option.some.injEq]
    refine ⟨⟨fun h o _ _ => h, fun h => h 0 (by decide) (by decide)⟩,
      ⟨fun h o _ _ => h, fun h => h 0 (by decide) (by decide)⟩,
      ⟨fun h o _ _ => h, fun h => h 0 (by decide) (by decide)⟩⟩

theorem Lt.irrefl (a : DateTime) : ¬ Lt a a := fun h =>
  Rat.lt_irrefl (h 0 (by decide) (by decide))

/-! ## The round trip -/

/-- The fields of a value that `parse` returns: in range, whole seconds below 60 plus a
fraction with a finite expansion, and a timezone of at most 14 hours. -/
structure Valid (v : DateTime) : Prop where
  month : 1 ≤ v.month ∧ v.month ≤ 12
  day : 1 ≤ v.day ∧ v.day ≤ daysIn v.year v.month
  hour : v.hour ≤ 23
  minute : v.minute ≤ 59
  second : ∃ (s n k : Nat), s ≤ 59 ∧ n < 10 ^ k ∧ v.second = (s : Rat) + mkRat n (10 ^ k)
  tz : ∀ off, v.tz = some off → off.natAbs / 60 < 14 ∨ off.natAbs = 14 * 60

theorem daysIn_ge (y : Int) (m : Nat) : 28 ≤ daysIn y m := by
  unfold daysIn; split <;> (try split) <;> omega

theorem daysIn_le (y : Int) (m : Nat) : daysIn y m ≤ 31 := by
  unfold daysIn; split <;> (try split) <;> omega

private theorem digit_toNat_le {c : Char} (h : c.isDigit = true) : c.toNat - 48 ≤ 9 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have h2 := h.2
  have : c.val.toNat ≤ 57 := by
    rw [UInt32.le_iff_toNat_le] at h2; exact h2
  show c.val.toNat - 48 ≤ 9
  omega

private theorem foldl_none (l : List Char) : l.foldl digitStep none = none := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

private theorem foldl_lt : ∀ (l : List Char) (a n : Nat), l.foldl digitStep (some a) = some n →
    n < (a + 1) * 10 ^ l.length
  | [], a, n, h => by simp at h; subst h; simp
  | c :: l, a, n, h => by
    simp only [List.foldl_cons, digitStep, Option.bind_some] at h
    split at h
    · rename_i hc
      have ih := foldl_lt l _ n h
      have hd := digit_toNat_le hc
      have : (a * 10 + (c.toNat - 48) + 1) * 10 ^ l.length ≤ (a + 1) * 10 ^ (l.length + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm (10 ^ l.length) 10, ← Nat.mul_assoc]
        exact Nat.mul_le_mul_right _ (by omega)
      simp only [List.length_cons]; omega
    · rw [foldl_none] at h; simp at h

/-- A parsed digit list is below `10 ^ length`. -/
theorem parseDigits_lt {l : List Char} {n : Nat} (h : parseDigits l = some n) :
    n < 10 ^ l.length := by
  have := foldl_lt l 0 n h; simpa using this

private theorem digitsN_lt {l r : List Char} {n : Nat} (h : digitsN l 2 = some (n, r)) : n < 100 := by
  unfold digitsN at h
  simp only at h
  split at h
  · rename_i hl
    obtain ⟨m, hm, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    have := parseDigits_lt hm; rw [hl] at this; simpa using this
  · simp at h

private theorem tzPart_valid {l : List Char} {tz : Option Int} (h : tzPart l = some tz) :
    ∀ off, tz = some off → off.natAbs / 60 < 14 ∨ off.natAbs = 14 * 60 := by
  intro off hoff
  subst hoff
  unfold tzPart at h
  split at h
  · simp at h
  · simp at h; subst h; simp
  · split at h
    · simp at h
    · simp only [bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨th, r1⟩, -, r2, -, ⟨tm, r3⟩, -, h⟩ := h
      simp only at h
      split at h
      · simp at h
      rename_i hc
      simp only [Option.some.injEq] at h
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
        ne_eq, not_or, not_and, Decidable.not_not] at hc
      obtain ⟨⟨⟨-, h1⟩, h2⟩, h3⟩ := hc
      split at h <;> (subst h; omega)

private theorem fracPart_valid {l r : List Char} {f : Rat} (h : fracPart l = some (f, r)) :
    ∃ n k : Nat, n < 10 ^ k ∧ f = mkRat n (10 ^ k) := by
  unfold fracPart at h
  split at h
  · simp only at h
    split at h
    · simp at h
    · obtain ⟨n, hn, e⟩ := Option.map_eq_some_iff.1 h
      cases e
      exact ⟨n, _, parseDigits_lt hn, rfl⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h; exact ⟨0, 0, by decide, by simp⟩

private theorem build_valid {year : Int} {mo d h mi sec : Nat} {frac : Rat} {tz : Option Int}
    {v : DateTime} (hb : build year mo d h mi sec frac tz = some v)
    (hf : ∃ n k : Nat, n < 10 ^ k ∧ frac = mkRat n (10 ^ k))
    (htz : ∀ off, tz = some off → off.natAbs / 60 < 14 ∨ off.natAbs = 14 * 60) : Valid v := by
  unfold build at hb
  by_cases c1 : (mo < 1 || mo > 12 || d < 1 || d > daysIn year mo || mi > 59 || sec > 59) = true
  · simp only [c1, ↓reduceIte, reduceCtorEq] at hb
  simp only [c1, Bool.false_eq_true, ↓reduceIte] at hb
  by_cases c2 : (h > 24 || (h == 24 && (mi != 0 || sec != 0 || frac != 0))) = true
  · simp only [c2, ↓reduceIte, reduceCtorEq] at hb
  simp only [c2, Bool.false_eq_true, ↓reduceIte] at hb
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at c1
  obtain ⟨⟨⟨⟨⟨c1a, c1b⟩, c1c⟩, c1d⟩, c1e⟩, c1f⟩ := c1
  obtain ⟨n, k, hn, rfl⟩ := hf
  have hdg := daysIn_ge year mo
  have hsec : ∃ (s n' k' : Nat), s ≤ 59 ∧ n' < 10 ^ k' ∧
      (sec : Rat) + mkRat n (10 ^ k) = (s : Rat) + mkRat n' (10 ^ k') := ⟨sec, n, k, c1f, hn, rfl⟩
  by_cases h24 : h = 24
  · subst h24
    simp only [beq_self_eq_true, ↓reduceIte] at hb
    by_cases e1 : d < daysIn year mo
    · simp only [e1, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      exact ⟨⟨c1a, c1b⟩, ⟨by dsimp only; omega, by dsimp only; omega⟩, by simp, c1e, hsec, htz⟩
    simp only [e1, ↓reduceIte] at hb
    by_cases e2 : mo < 12
    · simp only [e2, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      have := daysIn_ge year (mo + 1)
      exact ⟨⟨by dsimp only; omega, by dsimp only; omega⟩, ⟨by simp, by dsimp only; omega⟩, by simp, c1e, hsec, htz⟩
    · simp only [e2, ↓reduceIte, Option.some.injEq] at hb
      subst hb
      have := daysIn_ge (year + 1) 1
      exact ⟨⟨by simp, by simp⟩, ⟨by simp, by dsimp only; omega⟩, by simp, c1e, hsec, htz⟩
  · have h23 : h ≤ 23 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq, not_or,
        Nat.not_lt] at c2
      omega
    have : (h == 24) = false := by simpa using h24
    simp only [this, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hb
    subst hb
    exact ⟨⟨c1a, c1b⟩, ⟨c1c, c1d⟩, h23, c1e, hsec, htz⟩

/-- Every value `parse` returns is valid. -/
theorem parse_valid {s : String} {v : DateTime} (h : parse s = some v) : v.Valid := by
  unfold parse parseChars at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, ⟨f, r⟩, hf, tz, htz, hb⟩ := h
  exact build_valid hb (fracPart_valid hf) (tzPart_valid htz)

/-! ### Reading the canonical form back -/

private theorem takeWhile_digits : ∀ {a : List Char} {r : List Char},
    (∀ c ∈ a, c.isDigit = true) → (∀ c, r.head? = some c → c.isDigit = false) →
    (a ++ r).takeWhile Char.isDigit = a
  | [], [], _, _ => rfl
  | [], c :: r, _, hr => by simp [hr c rfl]
  | c :: a, r, ha, hr => by
    simp only [List.cons_append, List.takeWhile_cons, ha c (List.mem_cons_self ..), ite_true]
    rw [takeWhile_digits (fun x hx => ha x (List.mem_cons_of_mem _ hx)) hr]

private theorem parseDigits_pad2 {n : Nat} (h : n < 100) : parseDigits (pad2Chars n) = some n := by
  have e : pad2Chars n = ([] ++ [digitChar (n / 10 % 10)]) ++ [digitChar (n % 10)] := rfl
  rw [e, parseDigits_append_digit _ _ (Nat.mod_lt _ (by decide)),
    parseDigits_append_digit _ _ (Nat.mod_lt _ (by decide))]
  show some ((0 * 10 + n / 10 % 10) * 10 + n % 10) = some n
  congr 1; omega

private theorem pad2_digits (n : Nat) : ∀ c ∈ pad2Chars n, c.isDigit = true := by
  intro c hc
  simp only [pad2Chars, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> exact isDigit_digitChar _

private theorem digitsN_pad2 {n : Nat} (h : n < 100) (r : List Char) :
    digitsN (pad2Chars n ++ r) 2 = some (n, r) := by
  unfold digitsN
  have hl : (pad2Chars n).length = 2 := rfl
  simp only [List.take_left' hl, List.drop_left' hl, hl, ite_true, parseDigits_pad2 h,
    Option.map_some]

private theorem expectC_cons (c : Char) (r : List Char) : expectC c (c :: r) = some r := by
  simp [expectC]

private theorem negSplit_digit {c : Char} (r : List Char) (h : c.isDigit = true) :
    negSplit (c :: r) = (false, c :: r) := by
  have hc : c ≠ '-' := by intro e; subst e; revert h; decide
  unfold negSplit
  split
  · rename_i e; simp only [List.cons.injEq] at e; exact absurd e.1 hc
  · rfl

private theorem digitChar_ne_zero {n : Nat} (h1 : 1 ≤ n) (h2 : n < 10) : digitChar n ≠ '0' := by
  have : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem digitsOf_head : ∀ (n : Nat), 1 ≤ n → ∃ c r, digitsOf n = c :: r ∧ c ≠ '0'
  | n, h => by
    rw [digitsOf]
    by_cases h10 : n < 10
    · simp only [h10, ite_true]
      exact ⟨_, _, rfl, digitChar_ne_zero h h10⟩
    · simp only [h10, ite_false]
      obtain ⟨c, r, e, hc⟩ := digitsOf_head (n / 10) (by omega)
      exact ⟨c, r ++ _, by rw [e]; rfl, hc⟩
termination_by n => n
decreasing_by omega

private theorem yearChars_digits (y : Int) :
    ∀ c ∈ List.replicate (4 - (digitsOf y.natAbs).length) '0' ++ digitsOf y.natAbs,
      c.isDigit = true := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · rw [(List.mem_replicate.1 hc).2]; rfl
  · exact digitsOf_isDigit _ c hc

private theorem yearPart_body {y : Int} (r : List Char) :
    let Y := List.replicate (4 - (digitsOf y.natAbs).length) '0' ++ digitsOf y.natAbs
    (Y ++ '-' :: r).takeWhile Char.isDigit = Y ∧
      ¬ (Y.length < 4 ∨ (Y.length > 4 ∧ Y.head? = some '0')) ∧
      parseDigits Y = some y.natAbs := by
  intro Y
  refine ⟨takeWhile_digits (yearChars_digits y) (by intro c hc; simp at hc; subst hc; rfl), ?_, ?_⟩
  · intro h
    have hlen : Y.length = 4 - (digitsOf y.natAbs).length + (digitsOf y.natAbs).length := by
      simp [Y]
    rcases h with h | ⟨h1, h2⟩
    · omega
    · have hL : 4 < (digitsOf y.natAbs).length := by omega
      have hz : 4 - (digitsOf y.natAbs).length = 0 := by omega
      have hY : Y = digitsOf y.natAbs := by simp [Y, hz]
      have hn : 1 ≤ y.natAbs := by
        rcases Nat.eq_zero_or_pos y.natAbs with e | e
        · rw [e] at hL; simp [digitsOf] at hL
        · exact e
      obtain ⟨c, r', e, hc⟩ := digitsOf_head _ hn
      rw [hY, e] at h2; simp at h2; exact hc h2
  · simp only [Y]; rw [parseDigits_zeros, parseDigits_digitsOf]

private theorem negSplit_minus (r : List Char) : negSplit ('-' :: r) = (true, r) := rfl

private theorem yearPart_of {X Y r : List Char} {neg : Bool} {n : Nat}
    (hX : negSplit X = (neg, Y ++ '-' :: r))
    (h1 : (Y ++ '-' :: r).takeWhile Char.isDigit = Y)
    (h2 : ¬ (Y.length < 4 ∨ (Y.length > 4 ∧ Y.head? = some '0')))
    (h3 : parseDigits Y = some n) :
    yearPart X = some (if neg then -(n : Int) else n, '-' :: r) := by
  unfold yearPart
  rw [hX]
  simp only [h1]
  have h2' : (decide (Y.length < 4) || (decide (Y.length > 4) && Y.head? == some '0')) = false := by
    rcases not_or.1 h2 with ⟨a, b⟩
    cases e1 : decide (Y.length < 4) <;> cases e2 : decide (Y.length > 4) <;>
      cases e3 : (Y.head? == some '0') <;> simp_all <;> omega
  rw [h2']
  simp only [Bool.false_eq_true, ↓reduceIte, h3, Option.map_some, List.drop_left]

private theorem yearPart_yearChars (y : Int) (r : List Char) :
    yearPart (yearChars y ++ '-' :: r) = some (y, '-' :: r) := by
  obtain ⟨h1, h2, h3⟩ := yearPart_body (y := y) r
  have hdig := yearChars_digits y
  have hne : List.replicate (4 - (digitsOf y.natAbs).length) '0' ++ digitsOf y.natAbs ≠ [] := by
    simp [digitsOf_ne_nil]
  unfold yearChars
  generalize List.replicate (4 - (digitsOf y.natAbs).length) '0' ++ digitsOf y.natAbs = Y
    at h1 h2 h3 hdig hne ⊢
  by_cases hy : y < 0
  · simp only [hy, ite_true, List.cons_append]
    rw [yearPart_of (X := '-' :: ([] ++ Y ++ '-' :: r))
      (by simp only [List.nil_append]; exact negSplit_minus _) h1 h2 h3]
    simp only [ite_true, Option.some.injEq, Prod.mk.injEq, and_true]; omega
  · simp only [hy, ite_false, List.nil_append]
    obtain ⟨c, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    have hc : c.isDigit = true := hdig c (List.mem_cons_self ..)
    rw [yearPart_of (X := c :: l ++ '-' :: r)
      (by rw [List.cons_append]; exact negSplit_digit _ hc) h1 h2 h3]
    simp only [Bool.false_eq_true, ite_false, Option.some.injEq, Prod.mk.injEq, and_true]; omega

private theorem digitsOf_length_le : ∀ {n k : Nat}, n < 10 ^ k → 1 ≤ k → (digitsOf n).length ≤ k
  | n, k, h, hk => by
    rw [digitsOf]
    by_cases h10 : n < 10
    · simp only [h10, ite_true, List.length_singleton]; exact hk
    · simp only [h10, ite_false, List.length_append, List.length_singleton]
      have hk2 : 2 ≤ k := by
        rcases Nat.lt_or_ge k 2 with e | e
        · have : k = 1 := by omega
          subst this; simp at h; omega
        · exact e
      have h' : n / 10 < 10 ^ (k - 1) := by
        have e : 10 ^ k = 10 ^ (k - 1) * 10 := by
          rw [← Nat.pow_succ]; congr 1; omega
        rw [e] at h
        exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
      have := digitsOf_length_le (n := n / 10) h' (by omega)
      omega
termination_by n => n
decreasing_by omega

private theorem frac_facts {n k : Nat} (h : n < 10 ^ k) :
    0 ≤ (mkRat (n : Int) (10 ^ k)).num ∧
      (mkRat (n : Int) (10 ^ k)).num < (mkRat (n : Int) (10 ^ k)).den ∧
      (mkRat (n : Int) (10 ^ k)).den ∣ 10 ^ k := by
  generalize hf : mkRat (n : Int) (10 ^ k) = f
  have hk : (10 ^ k : Nat) ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
  have hq : f.num * ((10 ^ k : Nat) : Int) = (n : Int) * (f.den : Int) :=
    (Rat.mkRat_eq_iff f.den_nz hk).1 (by rw [Rat.mkRat_self, hf])
  have hdpos : (0 : Int) < f.den := by have := f.den_pos; omega
  have hkpos : (0 : Int) < ((10 ^ k : Nat) : Int) := by omega
  have h0 : 0 ≤ f.num := by
    rcases Int.lt_or_le f.num 0 with e | e
    · have := Int.mul_neg_of_neg_of_pos e hkpos
      have : 0 ≤ (n : Int) * (f.den : Int) := Int.mul_nonneg (by omega) (by omega)
      omega
    · exact e
  refine ⟨h0, ?_, hf ▸ den_mkRat_dvd _ _ hk⟩
  apply Int.lt_of_mul_lt_mul_right (a := ((10 ^ k : Nat) : Int)) _ (by omega)
  rw [hq, Int.mul_comm (f.den : Int)]
  exact Int.mul_lt_mul_of_pos_right (by omega) hdpos

private theorem floor_frac {s : Nat} {f : Rat} (h0 : 0 ≤ f.num) (h1 : f.num < f.den) :
    ((s : Rat) + f).floor.toNat = s ∧ (s : Rat) + f - ((((s : Rat) + f).floor.toNat : Nat) : Rat) = f := by
  have hf : f.floor = 0 := by rw [Rat.floor_def]; exact Int.ediv_eq_zero_of_lt h0 h1
  have hfl : ((s : Rat) + f).floor = (s : Int) := by
    rw [Rat.add_comm, ← Rat.intCast_natCast, Rat.floor_add_intCast, hf, Int.zero_add]
  have ht : ((s : Rat) + f).floor.toNat = s := by rw [hfl]; simp
  refine ⟨ht, ?_⟩
  rw [ht, Rat.add_comm, Rat.add_sub_cancel]

private theorem fracPart_of_not_dot {T : List Char} (h : T.head? ≠ some '.') :
    fracPart T = some (0, T) := by
  unfold fracPart
  split
  · simp at h
  · rfl

private theorem fracPart_fracChars {f : Rat} {k : Nat} (h0 : 0 ≤ f.num) (h1 : f.num < f.den)
    (hd : f.den ∣ 10 ^ k) {T : List Char} (hT : ∀ c, T.head? = some c → c.isDigit = false)
    (hT' : T.head? ≠ some '.') :
    fracPart (fracChars f ++ T) = some (f, T) := by
  unfold fracChars
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (decimalPlaces?_isSome hd)
  rw [hj]
  have hmod : 10 ^ j % f.den = 0 := by
    have := List.find?_some hj; simpa using this
  by_cases hj0 : j = 0
  · subst hj0
    simp only [ite_true, List.nil_append]
    have hden : f.den = 1 := by
      have : f.den ∣ 1 := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
      exact Nat.dvd_one.1 this
    have hnum : f.num = 0 := by omega
    have hf : f = 0 := by rw [← Rat.mkRat_self f, hnum]; simp
    rw [fracPart_of_not_dot hT', hf]
  · simp only [hj0, ite_false]
    have hdm : f.den * (10 ^ j / f.den) = 10 ^ j := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
    have hm0 : 0 < 10 ^ j / f.den := by
      rcases Nat.eq_zero_or_pos (10 ^ j / f.den) with e | e
      · rw [e, Nat.mul_zero] at hdm; exact absurd hdm.symm (Nat.ne_of_gt (Nat.pow_pos (by decide)))
      · exact e
    have hnat : f.num.natAbs < f.den := by omega
    generalize hN : f.num.natAbs * (10 ^ j / f.den) = N
    have hNlt : N < 10 ^ j := by
      have := Nat.mul_lt_mul_of_pos_right hnat hm0
      rw [hdm] at this; omega
    have hL : (digitsOf N).length ≤ j := digitsOf_length_le hNlt (by omega)
    generalize hP : List.replicate (j - (digitsOf N).length) '0' ++ digitsOf N = P
    have hPd : ∀ c ∈ P, c.isDigit = true := by
      rw [← hP]; intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · rw [(List.mem_replicate.1 hc).2]; rfl
      · exact digitsOf_isDigit _ c hc
    have hPl : P.length = j := by rw [← hP]; simp; omega
    have hPv : parseDigits P = some N := by rw [← hP, parseDigits_zeros, parseDigits_digitsOf]
    have hPe : P.isEmpty = false := by
      cases P with
      | nil => simp at hPl; omega
      | cons => rfl
    unfold fracPart
    simp only [List.cons_append]
    rw [takeWhile_digits hPd hT]
    simp only [hPe, Bool.false_eq_true, ite_false, hPv, Option.map_some, hPl, List.drop_left',
      Option.some.injEq, Prod.mk.injEq, and_true]
    -- mkRat N (10 ^ j) = f
    have hNi : ((N : Nat) : Int) = f.num * ((10 ^ j / f.den : Nat) : Int) := by
      rw [← hN, Int.natCast_mul]
      congr 1; omega
    have key : mkRat (f.num * ((10 ^ j / f.den : Nat) : Int)) (f.den * (10 ^ j / f.den)) = f := by
      rw [Rat.mkRat_mul_right (Nat.ne_of_gt hm0), Rat.mkRat_self]
    rw [hdm] at key
    rw [hNi]; exact key

private theorem tzPart_sign {c : Char} (hc : c = '+' ∨ c = '-') {th tm : Nat} (hth : th ≤ 14)
    (htm : tm ≤ 59) (h14 : th = 14 → tm = 0) :
    tzPart (c :: (pad2Chars th ++ ':' :: pad2Chars tm)) =
      some (some (if c == '-' then -((th : Int) * 60 + tm) else (th : Int) * 60 + tm)) := by
  have hc' : (c != '+' && c != '-') = false := by rcases hc with rfl | rfl <;> rfl
  unfold tzPart
  split
  · rename_i h; simp at h
  · rename_i h; simp [pad2Chars] at h
  · rename_i c' r' _ h
    simp only [List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [hc', Bool.false_eq_true, ite_false, bind]
    rw [digitsN_pad2 (by omega)]
    simp only [Option.bind_some, expectC_cons]
    have e : pad2Chars tm = pad2Chars tm ++ [] := by simp
    rw [e, digitsN_pad2 (by omega)]
    simp only [Option.bind_some, List.isEmpty_nil, Bool.not_true, Bool.false_or]
    have : (decide (tm > 59) || decide (th > 14) || (th == 14 && tm != 0)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff,
        beq_eq_false_iff_ne, bne_eq_false_iff_eq]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      by_cases h : th = 14
      · exact .inr (h14 h)
      · exact .inl h
    simp only [this, Bool.false_eq_true, ite_false]

private theorem tzPart_tzChars {tz : Option Int}
    (h : ∀ off, tz = some off → off.natAbs / 60 < 14 ∨ off.natAbs = 14 * 60) :
    tzPart (tzChars tz) = some tz := by
  cases tz with
  | none => rfl
  | some off =>
    unfold tzChars
    by_cases h0 : off = 0
    · subst h0; rfl
    · simp only [h0, ite_false]
      have hb := h off rfl
      rw [tzPart_sign (by split <;> simp) (th := off.natAbs / 60) (tm := off.natAbs % 60)
        (by omega) (by omega) (by omega)]
      congr 2
      split <;> rename_i hneg
      · simp only [beq_self_eq_true, ite_true]; omega
      · simp only [show ('+' == '-') = false from rfl, Bool.false_eq_true, ite_false]; omega

private theorem build_of_valid {v : DateTime} (hv : v.Valid) {s : Nat} {f : Rat} (hs : s ≤ 59)
    (hsec : v.second = (s : Rat) + f) :
    build v.year v.month v.day v.hour v.minute s f v.tz = some v := by
  obtain ⟨⟨hm1, hm2⟩, ⟨hd1, hd2⟩, hh, hmi, -, -⟩ := hv
  unfold build
  have c1 : (decide (v.month < 1) || decide (v.month > 12) || decide (v.day < 1) ||
      decide (v.day > daysIn v.year v.month) || decide (v.minute > 59) || decide (s > 59)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have c2 : (decide (v.hour > 24) || (v.hour == 24 && (v.minute != 0 || s != 0 || f != 0))) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.and_eq_false_iff,
      beq_eq_false_iff_ne]; omega
  have c3 : (v.hour == 24) = false := by simp only [beq_eq_false_iff_ne]; omega
  have c4 : decide (v.hour > 24) = false := by simp only [decide_eq_false_iff_not]; omega
  simp only [c1, c3, c4, Bool.false_eq_true, Bool.false_and, Bool.or_false, ite_false]
  rw [← hsec]

private theorem noWS_digits {l : List Char} (h : ∀ c ∈ l, c.isDigit = true) :
    ∀ c ∈ l, isWS c = false := fun c hc => digit_not_ws (h c hc)

private theorem canonicalChars_noWS (v : DateTime) : ∀ c ∈ canonicalChars v, isWS c = false := by
  have hy : ∀ c ∈ yearChars v.year, isWS c = false := by
    intro c hc
    unfold yearChars at hc
    rcases List.mem_append.1 hc with hc | hc
    · split at hc <;> simp at hc; subst hc; rfl
    · exact digit_not_ws (yearChars_digits _ c hc)
  have hp : ∀ n, ∀ c ∈ pad2Chars n, isWS c = false := fun n => noWS_digits (pad2_digits n)
  have hf : ∀ q, ∀ c ∈ fracChars q, isWS c = false := by
    intro q c hc
    unfold fracChars at hc
    split at hc
    · split at hc
      · simp at hc
      · rcases List.mem_cons.1 hc with rfl | hc
        · rfl
        rcases List.mem_append.1 hc with hc | hc
        · rw [(List.mem_replicate.1 hc).2]; rfl
        · exact digit_not_ws (digitsOf_isDigit _ c hc)
    · simp at hc
  have ht : ∀ c ∈ tzChars v.tz, isWS c = false := by
    intro c hc
    unfold tzChars at hc
    split at hc
    · simp at hc
    · split at hc
      · simp at hc; subst hc; rfl
      · rcases List.mem_cons.1 hc with rfl | hc
        · split <;> rfl
        rcases List.mem_append.1 hc with hc | hc
        · exact hp _ c hc
        rcases List.mem_cons.1 hc with rfl | hc
        · rfl
        · exact hp _ c hc
  intro c hc
  unfold canonicalChars at hc
  simp only [List.mem_append, List.mem_cons] at hc
  rcases hc with hc | rfl | hc | rfl | hc | rfl | hc | rfl | hc | rfl | hc | hc | hc
  all_goals first | rfl | exact hy c hc | exact hp _ c hc | exact hf _ c hc | exact ht c hc

private theorem tzChars_head (tz : Option Int) :
    (∀ c, (tzChars tz).head? = some c → c.isDigit = false) ∧ (tzChars tz).head? ≠ some '.' := by
  unfold tzChars
  split
  · simp
  · split
    · simp
    · constructor
      · intro c hc; simp at hc; subst hc; split <;> rfl
      · simp; split <;> decide

-- @tg: implements:: [[openspec:xsd-values#Canonical literals of values]] {note: "dateTime round trip"}
/-- Parsing the canonical form of a parsed `dateTime` gives the value back, the `24:00:00` case
included. -/
theorem parse_canonical {s : String} {d : DateTime} (h : parse s = some d) :
    parse d.canonical = some d := by
  have hv := parse_valid h
  obtain ⟨sec, n, k, hs, hn, hsec⟩ := hv.second
  obtain ⟨h0, h1, hd⟩ := frac_facts hn
  obtain ⟨hw, hfr⟩ := floor_frac (s := sec) h0 h1
  obtain ⟨hT, hT'⟩ := tzChars_head d.tz
  have hm := hv.month; have hdy := hv.day; have hh := hv.hour; have hmi := hv.minute
  have hdg := daysIn_le d.year d.month
  unfold parse canonical
  rw [String.toList_ofList, trimWS_of_noWS (canonicalChars_noWS d)]
  unfold canonicalChars
  simp only [hsec]
  rw [hfr, hw]
  unfold parseChars
  rw [yearPart_yearChars]
  simp only [bind, Option.bind_some, expectC_cons]
  rw [digitsN_pad2 (by omega)]
  simp only [Option.bind_some, expectC_cons]
  rw [digitsN_pad2 (by omega)]
  simp only [Option.bind_some, expectC_cons]
  rw [digitsN_pad2 (by omega)]
  simp only [Option.bind_some, expectC_cons]
  rw [digitsN_pad2 (by omega)]
  simp only [Option.bind_some, expectC_cons]
  rw [digitsN_pad2 (by omega)]
  simp only [Option.bind_some]
  rw [fracPart_fracChars h0 h1 hd hT hT']
  simp only [Option.bind_some]
  rw [tzPart_tzChars hv.tz]
  simp only [Option.bind_some]
  exact build_of_valid hv hs hsec

end DateTime

end LeanRDF.Xsd
