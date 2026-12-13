import Tests.Semantics.SmallModel

/-!
# The XSD semantics is not vacuous

The small-model family with recognized datatypes `ds` is an `XsdInterp ds`: a well-typed literal
of `ds` denotes its canonical literal, so two such literals denote the same element exactly when
their values are equal. With the five datatypes recognized and the classes `xsd:integer`,
`xsd:decimal`, `xsd:boolean` and `xsd:dateTime` given their value spaces as custom extensions,
the model is an RDFS `XsdInterp` over all five; it satisfies a graph with literals of each, and
a variant with one custom property shows that `"1"^^xsd:integer` does not entail
`"2"^^xsd:integer`. All proofs are kernel proofs, without `native_decide`.
-/

namespace LeanRDF.Tests.XsdModel

open Vocab Xsd SmallModel

/-! ## The family is an `XsdInterp` -/

theorem litDenD_of_some {ds : List DType} {l : Literal} {v : DValue}
    (hl : l.recognized ds = true) (hv : l.dvalue? = some v) : litDenD ds l = true := by
  obtain ⟨lex, d, rfl, h⟩ := Literal.dvalue?_eq_some hv
  simp only [litDenD]
  split
  · rename_i e
    have : d = .string := DType.iri_inj e
    subst this
    simp only [DType.lexValue] at h
    split at h <;> simp_all
  · simp only [Literal.recognized, Literal.datatype] at hl
    simp [hl, hv]

theorem litDenD_of_none {ds : List DType} {l : Literal}
    (hl : l.recognized ds = true) (hv : l.dvalue? = none) : litDenD ds l = false := by
  cases l with
  | typed lex dt =>
    simp only [litDenD]
    split
    · rename_i e
      subst e
      rw [← DType.iri_string, Literal.dvalue?_typed] at hv
      simp only [DType.lexValue] at hv
      split at hv <;> simp_all
    · simp only [Literal.recognized, Literal.datatype] at hl
      simp [hl, hv]
  | lang s t => simp [Literal.recognized_lang] at hl
  | dirLang s t d => simp [Literal.recognized_dirLang] at hl

theorem litVal_canonLit (ds : List DType) (v : DValue) :
    litVal (v.canonLit ds) = v.canonLit ds := by
  cases v <;> simp only [DValue.canonLit] <;> (try split) <;> rfl

theorem ilOf_value {ds : List DType} {l : Literal} {v : DValue}
    (hl : l.recognized ds = true) (hv : l.dvalue? = some v) :
    ilOf ds l = some (.lit (v.canonLit ds)) := by
  simp only [ilOf, litDenD_of_some hl hv, ite_true, Literal.vcanon_of_dvalue? hl hv,
    litVal_canonLit]

-- @tg: implements:: [[openspec:rdf-semantics#XSD semantics is not vacuous]]
/-- Every model of the family is an `XsdInterp` for its recognized datatypes. -/
def toXsd (P : Params) : XsdInterp P.ds where
  toDInterp := interp P
  IL_xsd_none l hl hv := by
    show ilOf P.ds l = none
    simp [ilOf, litDenD_of_none hl hv]
  IL_xsd_some l v hl hv := ⟨_, ilOf_value hl hv⟩
  IL_xsd_eq l l' v v' hl hl' hv hv' := by
    show ilOf P.ds l = ilOf P.ds l' ↔ v = v'
    rw [ilOf_value hl hv, ilOf_value hl' hv', Option.some.injEq, Term.lit.injEq,
      ← Literal.vcanon_of_dvalue? hl hv, ← Literal.vcanon_of_dvalue? hl' hv']
    exact Literal.vcanon_eq_iff hl hl' hv hv'

/-! ## The model over the five datatypes -/

/-- The value space of `d` in the model over all five datatypes. -/
def VS (d : DType) (x : Term) : Prop :=
  ∃ (l : Literal) (v : DValue), l.recognized DType.all = true ∧ l.dvalue? = some v ∧
    v.InSpace d ∧ ilOf DType.all l = some x

/-- The classes with their value spaces as custom extensions: the recognized datatypes but
`xsd:string`, whose extension the family fixes already. -/
def xsdClasses : List IRI :=
  [DType.integer.iri, DType.decimal.iri, DType.boolean.iri, DType.dateTime.iri]

def isXsdClass : Term → Bool
  | .iri c => xsdClasses.contains c
  | _ => false

/-- The parameters over the five datatypes, given the custom properties. -/
def xsdP (isCustomProp : Term → Bool) (propExt : Term → Term → Term → Prop)
    (hProp : isCustomProp (.iri rdfs.member) = false ∧ isCustomProp (.iri rdfs.seeAlso) = false) :
    Params where
  isCustom := isXsdClass
  custExt c x := ∃ d : DType, c = .iri d.iri ∧ VS d x
  isCustomProp := isCustomProp
  propExt := propExt
  hClass := by decide
  hProp := hProp
  ds := DType.all

section
variable {cp : Term → Bool} {pe : Term → Term → Term → Prop}
  {hp : cp (.iri rdfs.member) = false ∧ cp (.iri rdfs.seeAlso) = false}

theorem vs_string (x : Term) :
    VS .string x ↔ ∃ s, Xsd.isStringLexical s = true ∧ x = .lit (.typed s xsd.string) := by
  constructor
  · rintro ⟨l, v, hl, hv, ⟨lex, hlex⟩, hx⟩
    rw [ilOf_value hl hv] at hx
    rw [Literal.dvalue?_typed] at hlex
    simp only [DType.lexValue] at hlex
    split at hlex
    · rename_i hs
      simp only [Option.some.injEq] at hlex hx
      subst hlex hx
      exact ⟨lex, hs, rfl⟩
    · simp at hlex
  · rintro ⟨s, hs, rfl⟩
    have hv : (Literal.typed s DType.string.iri).dvalue? = some (.str s) := by
      rw [Literal.dvalue?_typed]; simp [DType.lexValue, hs]
    refine ⟨.typed s DType.string.iri, .str s, DType.recognizes_iff.2 ⟨_, DType.mem_all _, rfl⟩,
      hv, ⟨s, hv⟩, ?_⟩
    rw [ilOf_value (DType.recognizes_iff.2 ⟨_, DType.mem_all _, rfl⟩) hv]; rfl

theorem isCustom_xsd (d : DType) (hd : d ≠ .string) :
    (xsdP cp pe hp).isCustom (.iri d.iri) = true := by
  show isXsdClass (.iri d.iri) = true
  cases d
  · exact absurd rfl hd
  all_goals decide

theorem typed_class (d : DType) (x : Term) :
    Ty (xsdP cp pe hp) x (.iri d.iri) ↔ VS d x := by
  cases d
  case string => rw [DType.iri_string, Ty_string, vs_string]
  all_goals
    rw [Ty_custom _ (by decide) (by decide) (by decide) (isCustom_xsd _ (by decide))]
    constructor
    · rintro ⟨d', e, h⟩
      simp only [Term.iri.injEq] at e
      cases DType.iri_inj e.symm
      exact h
    · intro h; exact ⟨_, rfl, h⟩

/-- The model over the five datatypes is an RDFS interpretation recognizing them. -/
theorem isRDFS_xsd : (toXsd (xsdP cp pe hp)).IsRDFS := by
  refine ⟨isRDFS _, ⟨fun d _ x => ?_⟩, ⟨fun d _ => ?_⟩⟩
  · exact (Eq.to_iff (IEXT_type (xsdP cp pe hp) x (.iri d.iri))).trans (typed_class d x)
  · exact (Eq.to_iff (IEXT_type (xsdP cp pe hp) (.iri d.iri) (.iri rdfs.Datatype))).2
      (Ty_vocab _ (by decide) _)

end

/-- No custom property. -/
def P5 : Params := xsdP (fun _ => false) (fun _ _ _ => False) ⟨rfl, rfl⟩

/-- The RDFS `XsdInterp` over the five datatypes. -/
abbrev I5 : XsdInterp DType.all := toXsd P5

private def ex (n : String) : IRI := ⟨"http://example.org/" ++ n⟩

private def lInt (s : String) : Literal := .typed s DType.integer.iri

/-- A literal that denotes, in object position of a non-vocabulary property, makes its triple
true in `P5`. -/
theorem holds_lit (A : BlankNode → Term) (s p : IRI) (l : Literal)
    (hp : Term.iri p ≠ .iri rdf.type ∧ Term.iri p ≠ .iri rdfs.subClassOf ∧
      Term.iri p ≠ .iri rdfs.subPropertyOf ∧ Term.iri p ≠ .iri rdfs.domain ∧
      Term.iri p ≠ .iri rdfs.range)
    (hl : litDenD DType.all l = true) : I5.Holds A ⟨.iri s, .iri p, .lit l⟩ := by
  refine SimpleInterp.Holds.intro (I := I5.toSimpleInterp) (o := .lit (litVal (l.vcanon DType.all)))
    rfl rfl ?_ ?_
  · show ilOf DType.all l = _; rw [ilOf, ite_eq_left_of_eq_true _ _ (eq_true hl)]; rfl
  · show IEXT P5 (.iri p) (.iri s) _
    rw [IEXT_other _ hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2]
    exact gen_univ _ rfl _ _

-- @tg: verifies:: [[openspec:rdf-semantics#XSD semantics is not vacuous#An XSD model exists]] {level: unit}
/-- `ex:a ex:age "42"^^xsd:integer . ex:a ex:ok "true"^^xsd:boolean .
ex:a ex:at "2026-01-01T00:00:00Z"^^xsd:dateTime .` holds in the RDFS model over the five
datatypes. -/
theorem xsd_model_exists :
    I5.IsRDFS ∧ I5.Satisfies (Graph.ofList
      [⟨.iri (ex "a"), .iri (ex "age"), .lit (lInt "42")⟩,
       ⟨.iri (ex "a"), .iri (ex "ok"), .lit (.typed "true" DType.boolean.iri)⟩,
       ⟨.iri (ex "a"), .iri (ex "at"), .lit (.typed "2026-01-01T00:00:00Z" DType.dateTime.iri)⟩]) := by
  refine ⟨isRDFS_xsd, fun _ => .iri default, fun _ => trivial, fun t ht => ?_⟩
  simp only [Graph.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact holds_lit _ _ _ _ (by decide) (by decide +kernel)
  · exact holds_lit _ _ _ _ (by decide) (by decide +kernel)
  · exact holds_lit _ _ _ _ (by decide) (by decide +kernel)

/-- A graph with a literal of each of the five datatypes holds in the model too. -/
theorem xsd_model_five :
    I5.Satisfies (Graph.ofList
      [⟨.iri (ex "a"), .iri (ex "name"), .lit (.typed "ann" xsd.string)⟩,
       ⟨.iri (ex "a"), .iri (ex "age"), .lit (lInt "42")⟩,
       ⟨.iri (ex "a"), .iri (ex "score"), .lit (.typed "1.5" DType.decimal.iri)⟩,
       ⟨.iri (ex "a"), .iri (ex "ok"), .lit (.typed "true" DType.boolean.iri)⟩,
       ⟨.iri (ex "a"), .iri (ex "at"), .lit (.typed "2026-01-01T00:00:00Z" DType.dateTime.iri)⟩]) := by
  refine ⟨fun _ => .iri default, fun _ => trivial, fun t ht => ?_⟩
  simp only [Graph.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact holds_lit _ _ _ _ (by decide)
      (by simp [litDenD, Xsd.isStringLexical, Xsd.isXmlChar])
  all_goals exact holds_lit _ _ _ _ (by decide) (by decide +kernel)

theorem dvalue_one : (lInt "1").dvalue? = some (.num 1) := by decide +kernel
theorem dvalue_two : (lInt "2").dvalue? = some (.num 2) := by decide +kernel

theorem recognized_int (s : String) : (lInt s).recognized DType.all = true :=
  DType.recognizes_iff.2 ⟨_, DType.mem_all _, rfl⟩

/-- `"1"^^xsd:integer` and `"2"^^xsd:integer` denote different elements. -/
theorem one_ne_two : I5.IL (lInt "1") ≠ I5.IL (lInt "2") := by
  intro h
  have := (I5.IL_xsd_eq _ _ _ _ (recognized_int _) (recognized_int _) dvalue_one dvalue_two).1 h
  simp only [DValue.num.injEq] at this
  exact absurd this (by decide)

/-! ## A non-entailment -/

/-- `ex:p` relates `ex:a` to the value of `"1"^^xsd:integer` only. -/
def pExt (p u v : Term) : Prop :=
  p = .iri (ex "p") ∧ u = .iri (ex "a") ∧ ilOf DType.all (lInt "1") = some v

/-- The model with the custom property `ex:p`. -/
def Pp : Params :=
  xsdP (fun t => t == .iri (ex "p")) pExt ⟨by decide, by decide⟩

abbrev Ip : XsdInterp DType.all := toXsd Pp

theorem iext_p (u v : Term) : IEXT Pp (.iri (ex "p")) u v ↔ pExt (.iri (ex "p")) u v := by
  rw [IEXT_other _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  show (if (Term.iri (ex "p") == .iri (ex "p")) = true then _ else True) ↔ _
  simp only [beq_self_eq_true, ite_true]; exact Iff.rfl

-- @tg: verifies:: [[openspec:rdf-semantics#XSD semantics is not vacuous#Different values are not entailed]] {level: unit}
/-- `{ex:a ex:p "1"^^xsd:integer}` does not RDFS-entail `{ex:a ex:p "2"^^xsd:integer}` over the
five datatypes. -/
theorem not_entails_two :
    ¬ (Graph.singleton ⟨.iri (ex "a"), .iri (ex "p"), .lit (lInt "1")⟩).RDFSEntailsOver DType.all
      (Graph.singleton ⟨.iri (ex "a"), .iri (ex "p"), .lit (lInt "2")⟩) := by
  intro e
  have hg : Ip.Satisfies (Graph.singleton ⟨.iri (ex "a"), .iri (ex "p"), .lit (lInt "1")⟩) := by
    refine ⟨fun _ => .iri default, fun _ => trivial, fun t ht => ?_⟩
    rw [Graph.mem_singleton] at ht; subst ht
    obtain ⟨x, hx⟩ := Ip.IL_xsd_some _ _ (recognized_int _) dvalue_one
    exact SimpleInterp.Holds.intro (I := Ip.toSimpleInterp) rfl rfl hx
      ((iext_p _ _).2 ⟨rfl, rfl, hx⟩)
  obtain ⟨A, -, hh⟩ := e Ip isRDFS_xsd hg
  obtain ⟨s, p, o, hs, hp, ho, -, hext⟩ := hh _ (Graph.mem_singleton.2 rfl)
  simp only [SimpleInterp.denote_iri, Option.some.injEq] at hs hp
  subst hs hp
  obtain ⟨-, -, h1⟩ := (iext_p _ _).1 hext
  have h2 : Ip.IL (lInt "2") = some o := ho
  have := (Ip.IL_xsd_eq _ _ _ _ (recognized_int _) (recognized_int _) dvalue_one dvalue_two).1
    (h1.trans h2.symm)
  simp only [DValue.num.injEq] at this
  exact absurd this (by decide)

/-! ## Other scenarios -/

-- @tg: verifies:: [[openspec:rdf-semantics#XSD semantics is not vacuous#Ill-typed strings do not empty the class]] {level: unit}
/-- `"a\u0000b"^^xsd:string` denotes nothing in the model over the five datatypes, which is still
an RDFS `XsdInterp`, with the `DInterp.strVal_lex` field: entailment over a `ds` containing
`string` is not vacuous. -/
theorem ill_typed_string :
    I5.IL (.typed "a\x00b" xsd.string) = none ∧ I5.IsRDFS ∧
      ∀ s, Xsd.isStringLexical s = false → I5.strVal s = none := by
  have hv : (Literal.typed "a\x00b" xsd.string).dvalue? = none := by
    rw [← DType.iri_string, Literal.dvalue?_typed]
    simp [DType.lexValue, Xsd.isStringLexical, Xsd.isXmlChar]
  exact ⟨I5.IL_xsd_none _ (by decide) hv, isRDFS_xsd, I5.strVal_lex⟩

-- @tg: verifies:: [[openspec:rdf-semantics#XSD semantics is not vacuous#The base small model is unchanged]] {level: unit}
/-- With `ds = []` the family is, definitionally, the model before recognized datatypes: `IL`
is the old one, and the classes and properties do not depend on `ds`. -/
example (P : Params) :
    (interp { P with ds := [] }).IL = fun l => if litDen l then some (.lit (litVal l)) else none :=
  rfl

example (P : Params) : (interp { P with ds := [] }).toSimpleInterp.IEXT = IEXT P := rfl

-- @tg: verifies:: [[openspec:rdf-semantics#XSD interpretations#Unrecognized datatypes are unconstrained]] {level: unit}
/-- `"c"^^xsd:integer` is not a literal of `[decimal]`, so no field constrains it: the model over
`[decimal]` gives it a denotation. -/
theorem unrecognized_unconstrained :
    (Literal.typed "c" DType.integer.iri).recognized [.decimal] = false ∧
      (toXsd { P5 with ds := [.decimal] }).IL (.typed "c" DType.integer.iri) =
        some (.lit (.typed "c" DType.integer.iri)) := by
  refine ⟨by decide, ?_⟩
  exact (by decide +kernel : ilOf [.decimal] (.typed "c" DType.integer.iri) =
    some (.lit (.typed "c" DType.integer.iri)))

end LeanRDF.Tests.XsdModel
