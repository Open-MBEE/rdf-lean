module

@[expose] public section

/-!
# BCP 47 language tags

Well-formedness of language tags by the `Language-Tag` production of BCP 47 (RFC 5646) §2.1,
which RDF 1.2 Concepts §3.4 requires of the tag of a language-tagged string:

```
Language-Tag  = langtag / privateuse / grandfathered
langtag       = language ["-" script] ["-" region] *("-" variant) *("-" extension) ["-" privateuse]
language      = 2*3ALPHA ["-" extlang] / 4ALPHA / 5*8ALPHA
extlang       = 3ALPHA *2("-" 3ALPHA)
script        = 4ALPHA
region        = 2ALPHA / 3DIGIT
variant       = 5*8alphanum / (DIGIT 3alphanum)
extension     = singleton 1*("-" (2*8alphanum))
singleton     = DIGIT / %x41-57 / %x59-5A / %x61-77 / %x79-7A   ; alphanum but "x"
privateuse    = "x" 1*("-" (1*8alphanum))
grandfathered = irregular / regular
```

Tags compare case-insensitively (§2.1.1), so a tag is lowercased and split at `-` into
subtags. `langtag` and `privateuse` are a regular language over subtags: `trans` lists, for
each position in the production, the subtag shapes that may come next and the position they
lead to, and `Run` is the inductive acceptance of a list of subtags. `WellFormed` is a
grandfathered tag or an accepted run from `start`. The decider `isWellFormed` tries every
transition, and `isWellFormed_iff` proves it equal to `WellFormed`.

Validity (§2.2.9: registered subtags, no duplicate variants or singletons) is not checked;
RDF 1.2 asks for well-formedness only.
-/

namespace LeanRDF.Bcp47

/-! ## Subtag shapes -/

/-- `ALPHA`, ASCII only. -/
def isAlphaC (c : Char) : Bool := c.isAlpha

/-- `DIGIT`. -/
def isDigitC (c : Char) : Bool := c.isDigit

/-- `alphanum`, ASCII only. -/
def isAlnumC (c : Char) : Bool := c.isAlpha || c.isDigit

/-- `a*bALPHA`. -/
def alpha (a b : Nat) (s : String) : Bool :=
  decide (a ≤ s.length) && decide (s.length ≤ b) && s.all isAlphaC

/-- `a*balphanum`. -/
def alnum (a b : Nat) (s : String) : Bool :=
  decide (a ≤ s.length) && decide (s.length ≤ b) && s.all isAlnumC

/-- `script = 4ALPHA`. -/
def script (s : String) : Bool := alpha 4 4 s

/-- `region = 2ALPHA / 3DIGIT`. -/
def region (s : String) : Bool := alpha 2 2 s || (s.length == 3 && s.all isDigitC)

/-- `variant = 5*8alphanum / (DIGIT 3alphanum)`. -/
def variant (s : String) : Bool :=
  alnum 5 8 s || (s.length == 4 && isDigitC s.front && s.all isAlnumC)

/-- `singleton`: one `alphanum` other than `x` (the tag is lowercased). -/
def singleton (s : String) : Bool := alnum 1 1 s && s != "x"

/-- The `x` that starts `privateuse`. -/
def isX (s : String) : Bool := s == "x"

/-! ## Positions in the production -/

/-- A position in `langtag` or `privateuse`, after the subtags read so far. -/
inductive St where
  /-- Nothing read. -/
  | start
  /-- `2*3ALPHA` language, before any `extlang`. -/
  | lang23
  /-- After one, two or three `extlang` subtags. -/
  | ext1 | ext2 | ext3
  /-- `4ALPHA` or `5*8ALPHA` language. -/
  | lang
  | script | region | variant
  /-- After a `singleton`, before its first `2*8alphanum`. -/
  | extNeed
  /-- After at least one subtag of an `extension`. -/
  | extHave
  /-- After the `x` of `privateuse`, before its first subtag. -/
  | puNeed
  /-- After at least one subtag of `privateuse`. -/
  | puHave
  deriving DecidableEq, Repr

/-- What may follow a complete `language`, `script`, `region` or `variant`, by the order of
`langtag`: `*("-" variant) *("-" extension) ["-" privateuse]`. -/
def afterVariant : List ((String → Bool) × St) :=
  [(variant, .variant), (singleton, .extNeed), (isX, .puNeed)]

/-- After `region`: as after a variant. After `script`: a region too. -/
def afterScript : List ((String → Bool) × St) := (region, .region) :: afterVariant

/-- After `language`: a script too. -/
def afterLang : List ((String → Bool) × St) := (script, .script) :: afterScript

/-- The transitions: the subtag shapes that may come next at each position. -/
def trans : St → List ((String → Bool) × St)
  | .start => [(alpha 2 3, .lang23), (alpha 4 8, .lang), (isX, .puNeed)]
  | .lang23 => (alpha 3 3, .ext1) :: afterLang
  | .ext1 => (alpha 3 3, .ext2) :: afterLang
  | .ext2 => (alpha 3 3, .ext3) :: afterLang
  | .ext3 => afterLang
  | .lang => afterLang
  | .script => afterScript
  | .region => afterVariant
  | .variant => afterVariant
  | .extNeed => [(alnum 2 8, .extHave)]
  | .extHave => [(alnum 2 8, .extHave), (singleton, .extNeed), (isX, .puNeed)]
  | .puNeed => [(alnum 1 8, .puHave)]
  | .puHave => [(alnum 1 8, .puHave)]

/-- The positions where a tag may end: after a complete `language` or later part, and after a
`privateuse` or `extension` with at least one subtag. -/
def final : St → Bool
  | .start | .extNeed | .puNeed => false
  | _ => true

/-- Acceptance of a list of subtags from a position. -/
inductive Run : St → List String → Prop
  | nil {q : St} : final q = true → Run q []
  | cons {q q' : St} {g : String → Bool} {t : String} {ts : List String} :
      (g, q') ∈ trans q → g t = true → Run q' ts → Run q (t :: ts)

/-- `irregular` and `regular` of §2.1, lowercased. -/
def grandfathered : List String :=
  ["en-gb-oed", "i-ami", "i-bnn", "i-default", "i-enochian", "i-hak", "i-klingon", "i-lux",
   "i-mingo", "i-navajo", "i-pwn", "i-tao", "i-tay", "i-tsu", "sgn-be-fr", "sgn-be-nl",
   "sgn-ch-de",
   "art-lojban", "cel-gaulish", "no-bok", "no-nyn", "zh-guoyu", "zh-hakka", "zh-min",
   "zh-min-nan", "zh-xiang"]

/-- The subtags of a tag, lowercased. -/
def subtags (s : String) : List String := s.toLower.splitOn "-"

-- @tg: implements:: [[openspec:rdf-core#Language tag conformance]]
/-- A well-formed language tag (BCP 47 §2.1): grandfathered, or `langtag` or `privateuse`. -/
def WellFormed (s : String) : Prop := s.toLower ∈ grandfathered ∨ Run .start (subtags s)

/-! ## The decider -/

/-- Acceptance by trying every transition. -/
def runB : St → List String → Bool
  | q, [] => final q
  | q, t :: ts => (trans q).any fun e => e.1 t && runB e.2 ts

/-- Decide well-formedness. -/
def isWellFormed (s : String) : Bool := grandfathered.contains s.toLower || runB .start (subtags s)

theorem runB_iff : ∀ (q : St) (ts : List String), runB q ts = true ↔ Run q ts
  | q, [] => ⟨fun h => .nil h, fun | .nil h => h⟩
  | q, t :: ts => by
    simp only [runB, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨g, q'⟩, hm, hg, hr⟩
      exact .cons hm hg ((runB_iff q' ts).1 hr)
    · rintro (_ | ⟨hm, hg, hr⟩)
      exact ⟨_, hm, hg, (runB_iff _ ts).2 hr⟩

theorem isWellFormed_iff (s : String) : isWellFormed s = true ↔ WellFormed s := by
  simp only [isWellFormed, WellFormed, Bool.or_eq_true, List.contains_iff_mem, runB_iff]

instance : DecidablePred WellFormed := fun s => decidable_of_iff _ (isWellFormed_iff s)

end LeanRDF.Bcp47
