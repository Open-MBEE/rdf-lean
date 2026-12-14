module
public import LeanRDF.Model.Presentation

@[expose] public section

/-!
# The interpretation of a presentation

`Presentation.interp` is a `SimpleInterp` over `CDom`, and `Presentation.dinterp` a `DInterp`:
- `IS` sends an IRI to the base element of its sort;
- `IL l` is the literal itself, tags lowercased, and undefined on an ill-typed `xsd:string`;
- `IT` is the free constructor `tt`, whose sort is keyed by the sorts of its components;
- IR, IP and `IEXT` are read off the sort tables through `sortOf`.

Truth of a triple depends only on the sorts of the elements (`holds_iff`), which makes it
decidable over the finite tables.
-/

namespace LeanRDF.Model

open Vocab

namespace Presentation

variable {P : Presentation}

/-- The interpretation of an IRI: the base element of its sort. -/
def IS (P : Presentation) (i : IRI) : CDom := .base (P.iriIdx i)

theorem iriIdx_mem (P : Presentation) (i : IRI) : P.iriIdx i ∈ P.iriSorts := by
  unfold iriIdx iriSorts
  split
  · rename_i k h
    exact .tail _ (.tail _ (List.mem_map.2 ⟨(i, k), lookup_mem h, rfl⟩))
  · split
    · exact .tail _ (.head _)
    · exact .head _

theorem sortOf_IS {ds : List Xsd.DType} (hw : P.WellFormedOver ds) (i : IRI) : P.sortOf (P.IS i) = P.iriIdx i := by
  obtain ⟨h1, h2, -⟩ := hw.iris _ (P.iriIdx_mem i)
  exact sortOf_base_of h1 h2

-- @tg: implements:: [[openspec:countermodels#Presentation interpretations]]
/-- The simple interpretation of a well-formed presentation. An ill-typed `xsd:string` literal
denotes nothing (RDF 1.2 Semantics §7.1); every other literal denotes itself, tags lowercased. -/
def interp (P : Presentation) (hw : P.WellFormed) : SimpleInterp where
  Dom := CDom
  IR x := P.irB (P.sortOf x) = true
  IP x := P.ipB (P.sortOf x) = true
  IEXT p x y := (P.sortOf p, P.sortOf x, P.sortOf y) ∈ P.ext
  IS := P.IS
  IL l := if litDenotes l then some (.lit (normLit l)) else none
  IR_nonempty := ⟨.base 0, by
    show P.irB (P.sortOf (.base 0)) = true
    rw [sortOf_base_of hw.zero.1 hw.zero.2.1]; exact hw.zero.2.2⟩
  IEXT_wt p x y h := hw.ext _ h
  IS_wt i := by
    show P.irB (P.sortOf (P.IS i)) = true ∨ P.ipB (P.sortOf (P.IS i)) = true
    rw [sortOf_IS hw]; exact (hw.iris _ (P.iriIdx_mem i)).2.2
  IL_wt l x h := by
    have hd : litDenotes l = true := by
      cases hl : litDenotes l
      · simp [hl] at h
      · rfl
    simp only [hd, ite_true, Option.some.injEq] at h
    subst h
    show P.irB (P.sortOfLit (normLit l)) = true
    unfold sortOfLit
    rw [ite_eq_left (litNormal_normLit hd)]
    cases hl : P.overrides.lookup (normLit l) with
    | some k => exact (hw.overrides _ (lookup_mem hl)).2.2
    | none =>
      have hdf := hw.lits.1.2.2.2.2
      simp only [litDefaults, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq] at hdf
      show P.irB (P.defaultOf (kindOfLit (normLit l))) = true
      cases l <;> simp only [kindOfLit, normLit] <;> (try split) <;> simp [defaultOf, hdf]
  IT := .tt
  IT_wt x y z _ _ _ := irB_ttSort hw (P.sortOf x) (P.sortOf y) (P.sortOf z)
  IT_inj x y z x' y' z' _ _ _ _ _ _ h := by cases h; exact ⟨rfl, rfl, rfl⟩

/-- The D-interpretation of a well-formed presentation: literal values are the literals, and
`strVal` is defined exactly on the lexical space of `xsd:string`. -/
def dinterp (P : Presentation) (hw : P.WellFormed) : DInterp where
  toSimpleInterp := P.interp hw
  langVal s t := .lit (.lang s t)
  langVal_inj s t s' t' h := by cases h; exact ⟨rfl, rfl⟩
  IL_lang _ _ := rfl
  dirLangVal s t d := .lit (.dirLang s t d)
  dirLangVal_inj s t d s' t' d' h := by cases h; exact ⟨rfl, rfl, rfl⟩
  IL_dirLang _ _ _ := rfl
  strVal s := if Xsd.isStringLexical s then some (.lit (.typed s xsd.string)) else none
  strVal_inj s s' v h h' := by
    by_cases hs : Xsd.isStringLexical s = true <;> by_cases hs' : Xsd.isStringLexical s' = true <;>
      simp only [hs, hs', ite_true, reduceCtorEq, Bool.false_eq_true, ite_false] at h h'
    rw [← h'] at h
    cases h; rfl
  IL_str s := by
    show (if litDenotes (.typed s xsd.string) then _ else _) = _
    by_cases hs : Xsd.isStringLexical s = true <;> simp [litDenotes, normLit, hs] <;> rfl
  strVal_lex s hs := by simp [hs]
  strVal_lex_some s hs := by simp only [hs, ite_true]; rfl

/-! ## Truth over sorts -/

/-- The sort of a term's denotation under a sort assignment of blank nodes, or `none` when a
triple term does not denote. -/
def sden (P : Presentation) (σ : BlankNode → Nat) : Term → Option Nat
  | .iri i => some (P.sortOf (P.IS i))
  | .bnode b => some (σ b)
  | .lit l => if litDenotes l then some (P.sortOfLit (normLit l)) else none
  | .triple s p o =>
    match P.sden σ s, P.sden σ p, P.sden σ o with
    | some a, some b, some c =>
      if P.irB a && P.ipB b && P.irB c then some (P.ttSort a b c) else none
    | _, _, _ => none

/-- A triple holds under a sort assignment. -/
def sHolds (P : Presentation) (σ : BlankNode → Nat) (t : Triple) : Bool :=
  match P.sden σ t.s, P.sden σ t.p, P.sden σ t.o with
  | some a, some b, some c => P.ipB b && P.ext.contains (b, a, c)
  | _, _, _ => false

theorem den_some (hw : P.WellFormed) {A : BlankNode → CDom} :
    ∀ {t : Term} {x : CDom}, (P.interp hw).denote A t = some x →
      P.sden (fun b => P.sortOf (A b)) t = some (P.sortOf x)
  | .iri i, x, h => by cases h; rfl
  | .bnode b, x, h => by cases h; rfl
  | .lit l, x, h => by
    show (if litDenotes l then _ else _) = _
    have h : (if litDenotes l then some (CDom.lit (normLit l)) else none) = some x := h
    split at h
    · cases h; simp [*]; rfl
    · cases h
  | .triple s p o, x, h => by
    obtain ⟨a, b, c, hs, hp, ho, ha, hb, hc, rfl⟩ := (P.interp hw).denote_triple.mp h
    have es := den_some hw hs
    have ep := den_some hw hp
    have eo := den_some hw ho
    simp only [sden, es, ep, eo]
    have ha : P.irB (P.sortOf a) = true := ha
    have hb : P.ipB (P.sortOf b) = true := hb
    have hc : P.irB (P.sortOf c) = true := hc
    simp [ha, hb, hc]; rfl

theorem sden_some (hw : P.WellFormed) {A : BlankNode → CDom} :
    ∀ {t : Term} {k : Nat}, P.sden (fun b => P.sortOf (A b)) t = some k →
      ∃ x, (P.interp hw).denote A t = some x ∧ P.sortOf x = k
  | .iri i, k, h => by cases h; exact ⟨_, rfl, rfl⟩
  | .bnode b, k, h => by cases h; exact ⟨_, rfl, rfl⟩
  | .lit l, k, h => by
    simp only [sden] at h
    split at h
    · rename_i hd
      cases h
      exact ⟨.lit (normLit l), show (if litDenotes l then _ else _) = _ by simp only [hd]; rfl, rfl⟩
    · cases h
  | .triple s p o, k, h => by
    simp only [sden] at h
    split at h
    · rename_i a b c hs hp ho
      split at h
      · rename_i hf
        cases h
        simp only [Bool.and_eq_true] at hf
        obtain ⟨⟨ha, hb⟩, hc⟩ := hf
        obtain ⟨x, hx, rfl⟩ := sden_some hw hs
        obtain ⟨y, hy, rfl⟩ := sden_some hw hp
        obtain ⟨z, hz, rfl⟩ := sden_some hw ho
        exact ⟨.tt x y z, (P.interp hw).denote_triple.mpr ⟨x, y, z, hx, hy, hz, ha, hb, hc, rfl⟩, rfl⟩
      · cases h
    · cases h

/-- A triple is true exactly when it holds over the sorts. -/
theorem holds_iff (hw : P.WellFormed) (A : BlankNode → CDom) (t : Triple) :
    (P.interp hw).Holds A t ↔ P.sHolds (fun b => P.sortOf (A b)) t = true := by
  constructor
  · rintro ⟨s, p, o, hs, hp, ho, hP, hE⟩
    simp only [sHolds, den_some hw hs, den_some hw hp, den_some hw ho, Bool.and_eq_true,
      List.contains_iff_mem]
    exact ⟨hP, hE⟩
  · intro h
    unfold sHolds at h
    split at h
    · rename_i a b c hs hp ho
      simp only [Bool.and_eq_true, List.contains_iff_mem] at h
      obtain ⟨x, hx, rfl⟩ := sden_some hw hs
      obtain ⟨y, hy, rfl⟩ := sden_some hw hp
      obtain ⟨z, hz, rfl⟩ := sden_some hw ho
      exact ⟨x, y, z, hx, hy, hz, h.1, h.2⟩
    · cases h


/-! ## The interpretation over recognized datatypes -/

section Over

variable {ds : List Xsd.DType}

-- @tg: implements:: [[openspec:countermodels#Countermodels over recognized datatypes]] {note: "the interpretation"}
/-- The simple interpretation of a presentation well-formed over `ds`. A well-typed literal of a
datatype in `ds` denotes its canonical literal, an ill-typed one nothing (RDF 1.2 Semantics
§7.1); every other literal denotes as in `interp`. Sorts are read with `sortOfOver ds`. -/
def interpOver (P : Presentation) (ds : List Xsd.DType) (hw : P.WellFormedOver ds) :
    SimpleInterp where
  Dom := CDom
  IR x := P.irB (P.sortOfOver ds x) = true
  IP x := P.ipB (P.sortOfOver ds x) = true
  IEXT p x y := (P.sortOfOver ds p, P.sortOfOver ds x, P.sortOfOver ds y) ∈ P.ext
  IS := P.IS
  IL l := if litDenotesOver ds l then some (.lit (normLitOver ds l)) else none
  IR_nonempty := ⟨.base 0, by
    show P.irB (P.sortOf (.base 0)) = true
    rw [sortOf_base_of hw.zero.1 hw.zero.2.1]; exact hw.zero.2.2⟩
  IEXT_wt p x y h := hw.ext _ h
  IS_wt i := by
    show P.irB (P.sortOf (P.IS i)) = true ∨ P.ipB (P.sortOf (P.IS i)) = true
    rw [sortOf_IS hw]; exact (hw.iris _ (P.iriIdx_mem i)).2.2
  IL_wt l x h := by
    have hd : litDenotesOver ds l = true := by
      cases hl : litDenotesOver ds l
      · simp [hl] at h
      · rfl
    simp only [hd, ite_true, Option.some.injEq] at h
    subst h
    exact irB_sortOfLitOver hw (litNormalOver_normLitOver hd)
  IT := .tt
  IT_wt x y z _ _ _ := irB_ttSort hw (P.sortOfOver ds x) (P.sortOfOver ds y) (P.sortOfOver ds z)
  IT_inj x y z x' y' z' _ _ _ _ _ _ h := by cases h; exact ⟨rfl, rfl, rfl⟩

/-- A well-typed literal of a datatype in `ds` denotes its canonical literal. -/
theorem IL_interpOver {P : Presentation} (hw : P.WellFormedOver ds) {l : Literal}
    {v : Xsd.DValue} (hr : l.recognized ds = true) (hv : l.dvalue? = some v) :
    (P.interpOver ds hw).IL l = some (.lit (l.vcanon ds)) := by
  show (if litDenotesOver ds l then _ else _) = _
  have hd : litDenotesOver ds l = true := by simp [litDenotesOver, hr, hv]
  rw [hd]
  simp [normLitOver, normLit_of_recognized hr]; rfl

theorem litDenotesOver_lang (ds : List Xsd.DType) (s t : String) :
    litDenotesOver ds (.lang s t) = true := by
  simp [litDenotesOver, Literal.recognized_lang, litDenotes]

theorem litDenotesOver_dirLang (ds : List Xsd.DType) (s t : String) (d : Direction) :
    litDenotesOver ds (.dirLang s t d) = true := by
  simp [litDenotesOver, Literal.recognized_dirLang, litDenotes]

theorem IL_interpOver_string {P : Presentation} (hw : P.WellFormedOver ds) (s : String) :
    (P.interpOver ds hw).IL (.typed s xsd.string) =
      if Xsd.isStringLexical s then some (.lit (.typed s xsd.string)) else none := by
  show (if litDenotesOver ds _ then _ else _) = _
  have hv : (Literal.typed s xsd.string).dvalue? =
      if Xsd.isStringLexical s then some (.str s) else none := by
    rw [← Xsd.DType.iri_string, Literal.dvalue?_typed]; rfl
  have hd : litDenotesOver ds (.typed s xsd.string) = Xsd.isStringLexical s := by
    unfold litDenotesOver
    split
    · rw [hv]; cases Xsd.isStringLexical s <;> rfl
    · rfl
  rw [hd]
  simp only [normLitOver, normLit, Literal.vcanon_string]; rfl

-- @tg: implements:: [[openspec:countermodels#Countermodels over recognized datatypes]] {note: "dinterpOver"}
/-- The interpretation of a presentation well-formed over `ds`, recognizing `ds`: literal values
are canonical literals. -/
def dinterpOver (P : Presentation) (ds : List Xsd.DType) (hw : P.WellFormedOver ds) :
    XsdInterp ds where
  toSimpleInterp := P.interpOver ds hw
  langVal s t := .lit (.lang s t)
  langVal_inj s t s' t' h := by cases h; exact ⟨rfl, rfl⟩
  IL_lang s t := by
    show (if litDenotesOver ds _ then _ else _) = _
    rw [litDenotesOver_lang]
    simp [normLitOver, normLit, Literal.vcanon_lang]; rfl
  dirLangVal s t d := .lit (.dirLang s t d)
  dirLangVal_inj s t d s' t' d' h := by cases h; exact ⟨rfl, rfl, rfl⟩
  IL_dirLang s t d := by
    show (if litDenotesOver ds _ then _ else _) = _
    rw [litDenotesOver_dirLang]
    simp [normLitOver, normLit, Literal.vcanon_dirLang]; rfl
  strVal s := if Xsd.isStringLexical s then some (.lit (.typed s xsd.string)) else none
  strVal_inj s s' v h h' := by
    by_cases hs : Xsd.isStringLexical s = true <;> by_cases hs' : Xsd.isStringLexical s' = true <;>
      simp only [hs, hs', ite_true, reduceCtorEq, Bool.false_eq_true, ite_false] at h h'
    rw [← h'] at h
    cases h; rfl
  IL_str s := IL_interpOver_string hw s
  strVal_lex s hs := by simp [hs]
  strVal_lex_some s hs := by simp only [hs, ite_true]; rfl
  IL_xsd_none l hr hv := by
    show (if litDenotesOver ds l then _ else _) = _
    simp [litDenotesOver, hr, hv]; rfl
  IL_xsd_some l v hr hv := ⟨_, IL_interpOver hw hr hv⟩
  IL_xsd_eq l l' v v' hr hr' hv hv' := by
    show (P.interpOver ds hw).IL l = (P.interpOver ds hw).IL l' ↔ _
    rw [IL_interpOver hw hr hv, IL_interpOver hw hr' hv']
    show some (CDom.lit _) = some (CDom.lit _) ↔ _
    rw [Option.some.injEq, CDom.lit.injEq]
    exact Literal.vcanon_eq_iff hr hr' hv hv'

/-! ### Truth over sorts -/

/-- The sort of a term's denotation over `ds` under a sort assignment of blank nodes. -/
def sdenOver (P : Presentation) (ds : List Xsd.DType) (σ : BlankNode → Nat) : Term → Option Nat
  | .iri i => some (P.sortOf (P.IS i))
  | .bnode b => some (σ b)
  | .lit l => if litDenotesOver ds l then some (P.sortOfLitOver ds (normLitOver ds l)) else none
  | .triple s p o =>
    match P.sdenOver ds σ s, P.sdenOver ds σ p, P.sdenOver ds σ o with
    | some a, some b, some c =>
      if P.irB a && P.ipB b && P.irB c then some (P.ttSort a b c) else none
    | _, _, _ => none

/-- A triple holds over `ds` under a sort assignment. -/
def sHoldsOver (P : Presentation) (ds : List Xsd.DType) (σ : BlankNode → Nat) (t : Triple) : Bool :=
  match P.sdenOver ds σ t.s, P.sdenOver ds σ t.p, P.sdenOver ds σ t.o with
  | some a, some b, some c => P.ipB b && P.ext.contains (b, a, c)
  | _, _, _ => false

theorem den_someOver {P : Presentation} (hw : P.WellFormedOver ds) {A : BlankNode → CDom} :
    ∀ {t : Term} {x : CDom}, (P.interpOver ds hw).denote A t = some x →
      P.sdenOver ds (fun b => P.sortOfOver ds (A b)) t = some (P.sortOfOver ds x)
  | .iri i, x, h => by cases h; rfl
  | .bnode b, x, h => by cases h; rfl
  | .lit l, x, h => by
    show (if litDenotesOver ds l then _ else _) = _
    have h : (if litDenotesOver ds l then some (CDom.lit (normLitOver ds l)) else none) =
      some x := h
    split at h
    · cases h; simp [*]; rfl
    · cases h
  | .triple s p o, x, h => by
    obtain ⟨a, b, c, hs, hp, ho, ha, hb, hc, rfl⟩ := (P.interpOver ds hw).denote_triple.mp h
    have es := den_someOver hw hs
    have ep := den_someOver hw hp
    have eo := den_someOver hw ho
    simp only [sdenOver, es, ep, eo]
    have ha : P.irB (P.sortOfOver ds a) = true := ha
    have hb : P.ipB (P.sortOfOver ds b) = true := hb
    have hc : P.irB (P.sortOfOver ds c) = true := hc
    simp [ha, hb, hc]; rfl

theorem sden_someOver {P : Presentation} (hw : P.WellFormedOver ds) {A : BlankNode → CDom} :
    ∀ {t : Term} {k : Nat}, P.sdenOver ds (fun b => P.sortOfOver ds (A b)) t = some k →
      ∃ x, (P.interpOver ds hw).denote A t = some x ∧ P.sortOfOver ds x = k
  | .iri i, k, h => by cases h; exact ⟨_, rfl, rfl⟩
  | .bnode b, k, h => by cases h; exact ⟨_, rfl, rfl⟩
  | .lit l, k, h => by
    simp only [sdenOver] at h
    split at h
    · rename_i hd
      cases h
      exact ⟨.lit (normLitOver ds l),
        show (if litDenotesOver ds l then _ else _) = _ by simp only [hd]; rfl, rfl⟩
    · cases h
  | .triple s p o, k, h => by
    simp only [sdenOver] at h
    split at h
    · rename_i a b c hs hp ho
      split at h
      · rename_i hf
        cases h
        simp only [Bool.and_eq_true] at hf
        obtain ⟨⟨ha, hb⟩, hc⟩ := hf
        obtain ⟨x, hx, rfl⟩ := sden_someOver hw hs
        obtain ⟨y, hy, rfl⟩ := sden_someOver hw hp
        obtain ⟨z, hz, rfl⟩ := sden_someOver hw ho
        exact ⟨.tt x y z,
          (P.interpOver ds hw).denote_triple.mpr ⟨x, y, z, hx, hy, hz, ha, hb, hc, rfl⟩, rfl⟩
      · cases h
    · cases h

/-- A triple is true over `ds` exactly when it holds over the sorts. -/
theorem holds_iffOver {P : Presentation} (hw : P.WellFormedOver ds) (A : BlankNode → CDom)
    (t : Triple) :
    (P.interpOver ds hw).Holds A t ↔ P.sHoldsOver ds (fun b => P.sortOfOver ds (A b)) t = true := by
  constructor
  · rintro ⟨s, p, o, hs, hp, ho, hP, hE⟩
    simp only [sHoldsOver, den_someOver hw hs, den_someOver hw hp, den_someOver hw ho,
      Bool.and_eq_true, List.contains_iff_mem]
    exact ⟨hP, hE⟩
  · intro h
    unfold sHoldsOver at h
    split at h
    · rename_i a b c hs hp ho
      simp only [Bool.and_eq_true, List.contains_iff_mem] at h
      obtain ⟨x, hx, rfl⟩ := sden_someOver hw hs
      obtain ⟨y, hy, rfl⟩ := sden_someOver hw hp
      obtain ⟨z, hz, rfl⟩ := sden_someOver hw ho
      exact ⟨x, y, z, hx, hy, hz, h.1, h.2⟩
    · cases h

end Over

/-! ## Blank nodes of terms -/

/-- The blank nodes of a term, at any depth. -/
def termBNodes : Term → List BlankNode
  | .bnode b => [b]
  | .triple s p o => termBNodes s ++ termBNodes p ++ termBNodes o
  | _ => []

/-- The blank nodes of a triple. -/
def tripleBNodes (t : Triple) : List BlankNode := termBNodes t.s ++ termBNodes t.p ++ termBNodes t.o

theorem sden_congr (P : Presentation) {σ σ' : BlankNode → Nat} :
    ∀ {t : Term}, (∀ b ∈ termBNodes t, σ b = σ' b) → P.sden σ t = P.sden σ' t
  | .iri _, _ => rfl
  | .lit _, _ => rfl
  | .bnode b, h => by simp [sden, h b (by simp [termBNodes])]
  | .triple s p o, h => by
    simp only [termBNodes, List.mem_append] at h
    simp only [sden, sden_congr P (fun b hb => h b (.inl (.inl hb))),
      sden_congr P (fun b hb => h b (.inl (.inr hb))), sden_congr P (fun b hb => h b (.inr hb))]

theorem sHolds_congr (P : Presentation) {σ σ' : BlankNode → Nat} {t : Triple}
    (h : ∀ b ∈ tripleBNodes t, σ b = σ' b) : P.sHolds σ t = P.sHolds σ' t := by
  simp only [tripleBNodes, List.mem_append] at h
  simp only [sHolds, sden_congr P (fun b hb => h b (.inl (.inl hb))),
    sden_congr P (fun b hb => h b (.inl (.inr hb))), sden_congr P (fun b hb => h b (.inr hb))]

end Presentation

end LeanRDF.Model
