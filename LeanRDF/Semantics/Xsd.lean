module
public import LeanRDF.Semantics.Entails
public import LeanRDF.Xsd.Recognized

@[expose] public section

/-!
# Entailment over recognized XSD datatypes

D-, RDF- and RDFS-entailment recognizing a list `ds` of the five XSD datatypes of
`LeanRDF.Xsd.DType`, beside the base relations over `{xsd:string, rdf:langString,
rdf:dirLangString}` (RDF 1.2 Semantics §7.1, §7.2, §8, §9). `XsdInterp ds` extends `DInterp`
with the value conditions of §7.1 for literals of `ds`, stated as a relation on literals: an
ill-typed one denotes nothing, a well-typed one denotes, and two well-typed ones denote the same
element exactly when their values are equal. `DInterp` and the base relations do not change;
each base relation implies its `Over` form, and the `Over` forms are monotone in `ds`.
`Graph.vnorm ds` replaces every literal of `ds` by its canonical literal and preserves
satisfaction.
-/

namespace LeanRDF

open Vocab Xsd

/-- The value space of `d` in an interpretation: the denotations of the well-typed literals of
datatypes in `ds` whose values are in the value space of `d`. -/
def SimpleInterp.ValueSpace (I : SimpleInterp) (ds : List DType) (d : DType) (x : I.Dom) : Prop :=
  ∃ (l : Literal) (v : DValue), l.recognized ds = true ∧ l.dvalue? = some v ∧ v.InSpace d ∧
    I.IL l = some x

-- @tg: implements:: [[openspec:rdf-semantics#XSD interpretations]]
/-- A D-interpretation that also recognizes the XSD datatypes `ds` (RDF 1.2 Semantics §7.1),
for the literals whose datatypes are in `ds`: an ill-typed one has no denotation, a well-typed
one denotes, and two well-typed ones denote the same element exactly when their values are
equal. `DInterp` and its fields are unchanged; for other literals nothing is added. -/
structure XsdInterp (ds : List DType) extends DInterp where
  /-- §7.1: `L2V(I(d))` is undefined outside the lexical space, so the literal denotes nothing. -/
  IL_xsd_none : ∀ l : Literal, l.recognized ds = true → l.dvalue? = none → IL l = none
  /-- §7.1: a well-typed literal denotes. -/
  IL_xsd_some : ∀ (l : Literal) (v : DValue), l.recognized ds = true → l.dvalue? = some v →
    ∃ x, IL l = some x
  /-- §7.1: `IL(E) = L2V(I(d))(sss)`: two well-typed literals denote the same element exactly
  when their values are equal. -/
  IL_xsd_eq : ∀ (l l' : Literal) (v v' : DValue), l.recognized ds = true →
    l'.recognized ds = true → l.dvalue? = some v → l'.dvalue? = some v' →
    (IL l = IL l' ↔ v = v')

-- @tg: implements:: [[openspec:rdf-semantics#XSD semantic conditions]]
/-- The RDF condition of §8 for the datatypes of `ds`: `ICEXT(I(d))` is the value space of `d`. -/
structure XsdRDFConditions {ds : List DType} (I : XsdInterp ds) : Prop where
  typed_class : ∀ d ∈ ds, ∀ x, I.InClass x (I.IS d.iri) ↔ I.ValueSpace ds d x

-- @tg: implements:: [[openspec:rdf-semantics#XSD semantic conditions]]
/-- The RDFS condition of §9 for the datatypes of `ds`: `I(d) ∈ ICEXT(I(rdfs:Datatype))`. -/
structure XsdRDFSConditions {ds : List DType} (I : XsdInterp ds) : Prop where
  datatypes : ∀ d ∈ ds, I.InClass (I.IS d.iri) (I.IS rdfs.Datatype)

namespace XsdInterp

variable {ds : List DType}

/-- An RDF interpretation recognizing `ds` as well (RDF 1.2 Semantics §8). -/
def IsRDF (I : XsdInterp ds) : Prop := I.toDInterp.IsRDF ∧ XsdRDFConditions I

/-- An RDFS interpretation recognizing `ds` as well (RDF 1.2 Semantics §9). -/
def IsRDFS (I : XsdInterp ds) : Prop :=
  I.toDInterp.IsRDFS ∧ XsdRDFConditions I ∧ XsdRDFSConditions I

theorem IsRDFS.toRDF {I : XsdInterp ds} (h : I.IsRDFS) : I.IsRDF := ⟨h.1.1, h.2.1⟩

end XsdInterp

-- @tg: implements:: [[openspec:rdf-semantics#XSD semantic conditions]]
/-- The value and class conditions for `ds` on a simple interpretation, which rules over
recognized datatypes rely on. -/
structure XsdCore (ds : List DType) (I : SimpleInterp) : Prop where
  IL_none : ∀ l : Literal, l.recognized ds = true → l.dvalue? = none → I.IL l = none
  IL_some : ∀ (l : Literal) (v : DValue), l.recognized ds = true → l.dvalue? = some v →
    ∃ x, I.IL l = some x
  IL_eq : ∀ (l l' : Literal) (v v' : DValue), l.recognized ds = true →
    l'.recognized ds = true → l.dvalue? = some v → l'.dvalue? = some v' →
    (I.IL l = I.IL l' ↔ v = v')
  typed_class : ∀ d ∈ ds, ∀ x, I.InClass x (I.IS d.iri) ↔ I.ValueSpace ds d x

/-- Every RDF interpretation recognizing `ds` satisfies the core conditions. -/
theorem XsdInterp.IsRDF.toCore {ds : List DType} {I : XsdInterp ds} (h : I.IsRDF) :
    XsdCore ds I.toSimpleInterp :=
  ⟨I.IL_xsd_none, I.IL_xsd_some, I.IL_xsd_eq, h.2.typed_class⟩

/-- Every RDFS interpretation recognizing `ds` satisfies the core conditions. -/
theorem XsdInterp.IsRDFS.toCore {ds : List DType} {I : XsdInterp ds} (h : I.IsRDFS) :
    XsdCore ds I.toSimpleInterp :=
  h.toRDF.toCore

/-! ## Fewer recognized datatypes -/

namespace XsdInterp

variable {ds ds' : List DType}

/-- An interpretation recognizing `ds'` recognizes every `ds ⊆ ds'`. -/
def restrict (hs : ds ⊆ ds') (I : XsdInterp ds') : XsdInterp ds where
  toDInterp := I.toDInterp
  IL_xsd_none l hl := I.IL_xsd_none l (DType.recognizes_mono hs hl)
  IL_xsd_some l v hl := I.IL_xsd_some l v (DType.recognizes_mono hs hl)
  IL_xsd_eq l l' v v' hl hl' := I.IL_xsd_eq l l' v v' (DType.recognizes_mono hs hl)
    (DType.recognizes_mono hs hl')

/-- The value space of a datatype of `ds` does not depend on the other recognized datatypes:
every value in it is the value of a literal of that datatype. -/
theorem valueSpace_restrict (hs : ds ⊆ ds') (I : XsdInterp ds') {d : DType} (hd : d ∈ ds)
    (x : I.Dom) : I.ValueSpace ds d x ↔ I.ValueSpace ds' d x := by
  constructor
  · rintro ⟨l, v, hl, hv, hsp, hx⟩
    exact ⟨l, v, DType.recognizes_mono hs hl, hv, hsp, hx⟩
  · rintro ⟨l, v, hl, hv, hsp, hx⟩
    obtain ⟨lex, hlex⟩ := hsp
    have hr : (Literal.typed lex d.iri).recognized ds = true :=
      DType.recognizes_iff.2 ⟨d, hd, rfl⟩
    refine ⟨.typed lex d.iri, v, hr, hlex, ⟨lex, hlex⟩, ?_⟩
    rw [← hx]
    exact (I.IL_xsd_eq _ l v v (DType.recognizes_mono hs hr) hl hlex hv).2 rfl

theorem IsRDF.restrict (hs : ds ⊆ ds') {I : XsdInterp ds'} (h : I.IsRDF) :
    (I.restrict hs).IsRDF :=
  ⟨h.1, ⟨fun d hd x => (h.2.typed_class d (hs hd) x).trans (valueSpace_restrict hs I hd x).symm⟩⟩

theorem IsRDFS.restrict (hs : ds ⊆ ds') {I : XsdInterp ds'} (h : I.IsRDFS) :
    (I.restrict hs).IsRDFS :=
  ⟨h.1, (IsRDF.restrict hs h.toRDF).2, ⟨fun d hd => h.2.2.datatypes d (hs hd)⟩⟩

end XsdInterp

/-! ## Entailment over recognized datatypes -/

namespace Graph

variable {ds ds' : List DType} {g h : Graph}

-- @tg: implements:: [[openspec:rdf-semantics#Entailment over recognized datatypes]]
/-- D-entailment for `D = {rdf:langString, rdf:dirLangString, xsd:string} ∪ ds` (RDF 1.2
Semantics §7.2). -/
def DEntailsOver (ds : List DType) (g h : Graph) : Prop :=
  ∀ I : XsdInterp ds, I.Satisfies g → I.Satisfies h

-- @tg: implements:: [[openspec:rdf-semantics#Entailment over recognized datatypes]]
/-- RDF entailment recognizing `ds` as well (RDF 1.2 Semantics §8.1). -/
def RDFEntailsOver (ds : List DType) (g h : Graph) : Prop :=
  ∀ I : XsdInterp ds, I.IsRDF → I.Satisfies g → I.Satisfies h

-- @tg: implements:: [[openspec:rdf-semantics#Entailment over recognized datatypes]]
/-- RDFS entailment recognizing `ds` as well (RDF 1.2 Semantics §9.2). -/
def RDFSEntailsOver (ds : List DType) (g h : Graph) : Prop :=
  ∀ I : XsdInterp ds, I.IsRDFS → I.Satisfies g → I.Satisfies h

/-- D-entailment over the base datatypes gives D-entailment over every `ds`. -/
theorem DEntails.over (e : g.DEntails h) : g.DEntailsOver ds h :=
  fun I => e I.toDInterp

/-- RDF entailment over the base datatypes gives RDF entailment over every `ds`. -/
theorem RDFEntails.over (e : g.RDFEntails h) : g.RDFEntailsOver ds h :=
  fun I hI => e I.toDInterp hI.1

/-- RDFS entailment over the base datatypes gives RDFS entailment over every `ds`. -/
theorem RDFSEntails.over (e : g.RDFSEntails h) : g.RDFSEntailsOver ds h :=
  fun I hI => e I.toDInterp hI.1

/-- More recognized datatypes entail more. -/
theorem DEntailsOver.mono (hs : ds ⊆ ds') (e : g.DEntailsOver ds h) : g.DEntailsOver ds' h :=
  fun I => e (I.restrict hs)

/-- More recognized datatypes entail more. -/
theorem RDFEntailsOver.mono (hs : ds ⊆ ds') (e : g.RDFEntailsOver ds h) :
    g.RDFEntailsOver ds' h :=
  fun I hI => e (I.restrict hs) (hI.restrict hs)

/-- More recognized datatypes entail more. -/
theorem RDFSEntailsOver.mono (hs : ds ⊆ ds') (e : g.RDFSEntailsOver ds h) :
    g.RDFSEntailsOver ds' h :=
  fun I hI => e (I.restrict hs) (hI.restrict hs)

/-- RDF entailment implies RDFS entailment over the same `ds`. -/
theorem RDFEntailsOver.toRDFS (e : g.RDFEntailsOver ds h) : g.RDFSEntailsOver ds h :=
  fun I hI => e I hI.toRDF

/-- D-entailment implies RDF entailment over the same `ds`. -/
theorem DEntailsOver.toRDF (e : g.DEntailsOver ds h) : g.RDFEntailsOver ds h :=
  fun I _ => e I

end Graph

/-! ## Value normalization -/

-- @tg: implements:: [[openspec:rdf-semantics#Value normalization]]
/-- The value normalization of a literal: `vcanon`. -/
def Literal.vnorm (ds : List DType) (l : Literal) : Literal := l.vcanon ds

-- @tg: implements:: [[openspec:rdf-semantics#Value normalization]]
/-- Value normalization of a term, inside triple terms at any depth. -/
def Term.vnorm (ds : List DType) : Term → Term
  | .lit l => .lit (l.vnorm ds)
  | .triple s p o => .triple (s.vnorm ds) (p.vnorm ds) (o.vnorm ds)
  | t => t

/-- Value normalization of a triple. -/
def Triple.vnorm (ds : List DType) (t : Triple) : Triple :=
  ⟨t.s.vnorm ds, t.p.vnorm ds, t.o.vnorm ds⟩

-- @tg: implements:: [[openspec:rdf-semantics#Value normalization]]
/-- Value normalization of a graph: every literal of `ds` replaced by its canonical literal. -/
def Graph.vnorm (ds : List DType) (g : Graph) : Graph :=
  Graph.ofList (g.toList.map (Triple.vnorm ds))

theorem Graph.mem_vnorm {ds : List DType} {g : Graph} {t : Triple} :
    t ∈ g.vnorm ds ↔ ∃ u ∈ g, u.vnorm ds = t := by
  simp [Graph.vnorm]

namespace XsdInterp

variable {ds : List DType} (I : XsdInterp ds)

/-- A literal and its canonical literal denote the same element. -/
theorem IL_vcanon (l : Literal) : I.IL (l.vcanon ds) = I.IL l := by
  cases hl : l.recognized ds with
  | false => rw [Literal.vcanon_of_not_recognized hl]
  | true =>
    cases hv : l.dvalue? with
    | none => rw [Literal.vcanon_of_dvalue?_none hv]
    | some v =>
      exact (I.IL_xsd_eq _ _ v v (Literal.recognized_vcanon hl) hl
        (Literal.dvalue?_vcanon hv) hv).2 rfl

theorem denote_vnorm (A : BlankNode → I.Dom) (t : Term) :
    I.denote A (t.vnorm ds) = I.denote A t := by
  induction t with
  | iri _ => rfl
  | bnode _ => rfl
  | lit l => exact I.IL_vcanon l
  | triple s p o hs hp ho => simp only [Term.vnorm, SimpleInterp.denote, hs, hp, ho]

theorem holds_vnorm (A : BlankNode → I.Dom) (t : Triple) :
    I.Holds A (t.vnorm ds) ↔ I.Holds A t := by
  simp only [SimpleInterp.Holds, Triple.vnorm, denote_vnorm]

-- @tg: implements:: [[openspec:rdf-semantics#Value normalization]]
/-- Value normalization preserves satisfaction. -/
theorem satisfies_vnorm (g : Graph) : I.Satisfies (g.vnorm ds) ↔ I.Satisfies g := by
  constructor
  · rintro ⟨A, hA, h⟩
    exact ⟨A, hA, fun t ht => (I.holds_vnorm A t).1 (h _ (Graph.mem_vnorm.2 ⟨t, ht, rfl⟩))⟩
  · rintro ⟨A, hA, h⟩
    refine ⟨A, hA, fun t ht => ?_⟩
    obtain ⟨u, hu, rfl⟩ := Graph.mem_vnorm.1 ht
    exact (I.holds_vnorm A u).2 (h u hu)

end XsdInterp

end LeanRDF
