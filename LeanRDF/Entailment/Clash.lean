module
public import LeanRDF.Entailment.Soundness

@[expose] public section

/-!
# Clash rules

A clash rule is a Horn rule with no head: its body can never be true in an interpretation of
the class it is sound in, so a graph that derives an instance of the body has no model there.
The OWL 2 RL rules with conclusion `false` (OWL 2 Profiles §4.3) are clash rules, in
`leanrdf-owl`; this file has the kind, its soundness, and the one datatype clash over the
recognized datatypes: an `xsd:string` literal outside the lexical space of `xsd:string`.

Clash rules are a separate kind, not `Rule` values with a sentinel head, so `Rule`, `Derives`,
`Rule.SoundIn` and every soundness theorem stay as they were.
-/

namespace LeanRDF

open Vocab

-- @tg: implements:: [[openspec:inconsistency#Clash rules]]
/-- A rule with conclusion `false`: a name, body patterns and guards. -/
structure ClashRule where
  name : String
  body : List TPat
  guards : List Guard := []
  deriving Repr

/-- A clash rule is sound in a class `C` of interpretations when, in every interpretation of
`C`, under every blank-node mapping and every substitution whose guards hold, not every body
instance is true. -/
def ClashRule.SoundIn (C : SimpleInterp → Prop) (r : ClashRule) : Prop :=
  ∀ (I : SimpleInterp), C I → ∀ (A : BlankNode → I.Dom) (σ : Subst),
    (∀ gd ∈ r.guards, gd.Holds σ) → ¬ ∀ b ∈ r.body, I.Holds A (b.apply σ)

/-- Soundness carries over to a smaller class of interpretations. -/
theorem ClashRule.SoundIn.mono {C C' : SimpleInterp → Prop} (h : ∀ I, C' I → C I)
    {r : ClashRule} (hr : r.SoundIn C) : r.SoundIn C' :=
  fun I hI => hr I (h I hI)

/-! ## The datatype clash -/

/-- Ill-typed `xsd:string` literals denote nothing (RDF 1.2 Semantics §7.1: `IL` is undefined
on an ill-typed literal of a recognized datatype). Every D-interpretation has this property
(`DInterp.isWellTyped`, from `DInterp.strVal_lex`); it is stated over `SimpleInterp` because the
clash rules are sound in classes of simple interpretations. -/
def SimpleInterp.WellTypedStrings (I : SimpleInterp) : Prop :=
  ∀ s, Xsd.isStringLexical s = false → I.IL (.typed s xsd.string) = none

/-- A D-interpretation in which ill-typed `xsd:string` literals denote nothing. -/
def DInterp.IsWellTyped (I : DInterp) : Prop := I.toSimpleInterp.WellTypedStrings

/-- Every D-interpretation leaves ill-typed `xsd:string` literals without a value. -/
theorem DInterp.isWellTyped (I : DInterp) : I.IsWellTyped := fun s hs => by
  show I.IL (.typed s xsd.string) = none
  rw [I.IL_str, I.strVal_lex s hs]

/-- The interpretations of the RDFS clash rules: the core RDFS conditions and well-typed
strings. -/
def RDFSClashCore (I : SimpleInterp) : Prop := RDFSCore I ∧ I.WellTypedStrings

/-- Every RDFS interpretation is an interpretation of the RDFS clash rules. -/
theorem DInterp.IsRDFS.toClashCore {I : DInterp} (h : I.IsRDFS) : RDFSClashCore I.toSimpleInterp :=
  ⟨h.toCore, I.isWellTyped⟩

-- @tg: implements:: [[openspec:inconsistency#Datatype clash]]
/-- An ill-typed `xsd:string` literal in object position: `?s ?p ?o` with `?o` ill-typed. -/
def dClashString : ClashRule :=
  { name := "d-clash-string", body := [⟨.var "s", .var "p", .var "o"⟩],
    guards := [.illTypedString "o"] }

theorem dClashString_sound : dClashString.SoundIn RDFSClashCore := by
  intro I hI A σ hg hb
  obtain ⟨s, hs, hlex⟩ := hg (.illTypedString "o") (.head _)
  obtain ⟨_, _, o, _, _, ho, _⟩ := hb _ (.head _)
  simp only [TPat.apply, Pat.apply, hs, SimpleInterp.denote] at ho
  rw [hI.2 s hlex] at ho
  cases ho

/-- The clash rules of the RDFS regime. -/
def rdfsClashRules : List ClashRule := [dClashString]

theorem rdfsClashRules_sound : ∀ r ∈ rdfsClashRules, r.SoundIn RDFSClashCore := by
  intro r hr
  simp only [rdfsClashRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr; exact dClashString_sound

/-! ## Ill-typed literals over recognized datatypes -/

/-- Ill-typed literals of datatypes in `ds` denote nothing (RDF 1.2 Semantics §7.1): the part of
the conditions of `XsdInterp ds` that the clash rules over `ds` rely on. -/
def SimpleInterp.IllTypedNone (ds : List Xsd.DType) (I : SimpleInterp) : Prop :=
  ∀ l : Literal, l.recognized ds = true → l.dvalue? = none → I.IL l = none

theorem XsdCore.illTypedNone {ds : List Xsd.DType} {I : SimpleInterp} (h : XsdCore ds I) :
    I.IllTypedNone ds := h.IL_none

theorem XsdInterp.illTypedNone {ds : List Xsd.DType} (I : XsdInterp ds) :
    I.toSimpleInterp.IllTypedNone ds := I.IL_xsd_none

/-- A term containing an ill-typed literal of a datatype in `ds` denotes nothing when such
literals do not: a triple term denotes only when its components do. -/
theorem SimpleInterp.denote_illTyped {ds : List Xsd.DType} {I : SimpleInterp}
    (hI : I.IllTypedNone ds) (A : BlankNode → I.Dom) {t : Term} (h : t.IllTypedIn ds) :
    I.denote A t = none := by
  induction h with
  | lit hr hv => exact hI _ hr hv
  | s _ ih =>
    cases hd : I.denote A (.triple _ _ _) with
    | none => rfl
    | some v =>
      obtain ⟨x, -, -, hx, -⟩ := I.denote_triple.mp hd
      rw [ih] at hx; cases hx
  | p _ ih =>
    cases hd : I.denote A (.triple _ _ _) with
    | none => rfl
    | some v =>
      obtain ⟨-, y, -, -, hy, -⟩ := I.denote_triple.mp hd
      rw [ih] at hy; cases hy
  | o _ ih =>
    cases hd : I.denote A (.triple _ _ _) with
    | none => rfl
    | some v =>
      obtain ⟨-, -, z, -, -, hz, -⟩ := I.denote_triple.mp hd
      rw [ih] at hz; cases hz

/-- `d-clash-s`: a triple whose subject contains an ill-typed literal of a datatype in `ds`. -/
def dClashS (ds : List Xsd.DType) : ClashRule :=
  { name := "d-clash-s", body := [⟨.var "s", .var "p", .var "o"⟩], guards := [.containsIllTyped ds "s"] }

/-- `d-clash-p`: a triple whose predicate contains an ill-typed literal of a datatype in `ds`. -/
def dClashP (ds : List Xsd.DType) : ClashRule :=
  { name := "d-clash-p", body := [⟨.var "s", .var "p", .var "o"⟩], guards := [.containsIllTyped ds "p"] }

/-- `d-clash-o`: a triple whose object contains an ill-typed literal of a datatype in `ds`. -/
def dClashO (ds : List Xsd.DType) : ClashRule :=
  { name := "d-clash-o", body := [⟨.var "s", .var "p", .var "o"⟩], guards := [.containsIllTyped ds "o"] }

-- @tg: implements:: [[openspec:inconsistency#Ill-typed literal clashes]]
/-- The clash rules of ill-typed literals over `ds`, at any depth: `d-clash-s`, `d-clash-p` and
`d-clash-o`. The datatypes are written in `DType` order, so the order of `ds` does not matter. -/
def dClashRulesOver (ds : List Xsd.DType) : List ClashRule :=
  let ds := Xsd.DType.canon ds
  [dClashS ds, dClashP ds, dClashO ds]

-- @tg: implements:: [[openspec:inconsistency#Ill-typed literal clashes]]
/-- The clash rules over `ds` are sound in every interpretation where ill-typed literals of `ds`
denote nothing:
a triple with a term that does not denote is false. -/
theorem dClashRulesOver_sound {C : SimpleInterp → Prop} {ds : List Xsd.DType}
    (hC : ∀ I, C I → I.IllTypedNone ds) : ∀ r ∈ dClashRulesOver ds, r.SoundIn C := by
  have hc : ∀ I, C I → I.IllTypedNone (Xsd.DType.canon ds) := fun I hI l hl =>
    hC I hI l (by
      simpa only [Literal.recognized, Xsd.DType.recognizes, List.any_eq, Xsd.DType.mem_canon] using hl)
  intro r hr
  simp only [dClashRulesOver, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl <;> intro I hI A σ hg hb <;>
    obtain ⟨s, p, o, hs, hp, ho, -⟩ := hb _ (.head _) <;>
    have hX := hc I hI
  · simp only [TPat.apply, Pat.apply] at hs
    rw [SimpleInterp.denote_illTyped hX A (hg _ (.head _))] at hs; cases hs
  · simp only [TPat.apply, Pat.apply] at hp
    rw [SimpleInterp.denote_illTyped hX A (hg _ (.head _))] at hp; cases hp
  · simp only [TPat.apply, Pat.apply] at ho
    rw [SimpleInterp.denote_illTyped hX A (hg _ (.head _))] at ho; cases ho

/-- The clash rules over `ds` are sound under `XsdCore ds`. -/
theorem dClashRulesOver_sound_core {ds : List Xsd.DType} :
    ∀ r ∈ dClashRulesOver ds, r.SoundIn (XsdCore ds) :=
  dClashRulesOver_sound fun _ h => h.illTypedNone

end LeanRDF
