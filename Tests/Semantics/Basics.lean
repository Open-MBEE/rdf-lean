import LeanRDF

/-! Scenarios of the `rdf-semantics` interpretation and entailment requirements. -/

namespace LeanRDF.Tests.SemanticsBasics

open Vocab SimpleInterp

private def ex (n : String) : IRI := ⟨"http://example.org/" ++ n⟩
private def T (s p o : IRI) : Triple := ⟨.iri s, .iri p, .iri o⟩

-- @tg: verifies:: [[openspec:rdf-semantics#Simple interpretations#The empty graph is true]] {level: unit}
theorem empty_satisfied (I : SimpleInterp) : I.Satisfies ∅ :=
  ⟨fun _ => Classical.choose I.IR_nonempty, fun _ => Classical.choose_spec I.IR_nonempty,
    fun t ht => absurd ht (Graph.mem_empty t)⟩

-- @tg: verifies:: [[openspec:rdf-semantics#Simple interpretations#A literal without referent makes its triple false]] {level: unit}
theorem undefined_literal_false (I : SimpleInterp) (A : BlankNode → I.Dom) (s p : Term)
    (l : Literal) (h : I.IL l = none) : ¬ I.Holds A ⟨s, p, .lit l⟩ := by
  rintro ⟨_, _, o, -, -, ho, -⟩
  simp only [denote_lit, h] at ho
  exact absurd ho (by simp)

-- @tg: verifies:: [[openspec:rdf-semantics#D-interpretations#xsd string literals denote their string value]] {level: unit}
theorem string_literal_value (I : DInterp) (s s' : String) (v : I.Dom)
    (h : I.IL (.typed s xsd.string) = some v) (h' : I.IL (.typed s' xsd.string) = some v) : s = s' :=
  I.strVal_inj s s' v (I.IL_str s ▸ h) (I.IL_str s' ▸ h')

-- @tg: verifies:: [[openspec:rdf-semantics#D-interpretations#Language-tagged literals always denote]] {level: unit}
theorem lang_literal_denotes (I : DInterp) (s t : String) : (I.IL (.lang s t)).isSome := by
  rw [I.IL_lang]; rfl

-- @tg: verifies:: [[openspec:rdf-semantics#D-interpretations#Ill-typed strings have no value]] {level: unit}
theorem ill_typed_string_no_value (I : DInterp) : I.IL (.typed "a\x00b" xsd.string) = none := by
  rw [I.IL_str]; exact I.strVal_lex _ (by simp [Xsd.isStringLexical, Xsd.isXmlChar])

example (I : DInterp) : I.IsWellTyped := I.isWellTyped

-- @tg: verifies:: [[openspec:rdf-semantics#D-interpretations#Well-typed strings always denote]] {level: unit}
theorem well_typed_string_denotes (I : DInterp) :
    (I.IL (.typed "ab" xsd.string)).isSome ∧ (I.IL (.typed "" xsd.string)).isSome := by
  rw [I.IL_str, I.IL_str]; exact ⟨I.strVal_lex_some _ (by simp [Xsd.isStringLexical, Xsd.isXmlChar]), I.strVal_lex_some _ (by simp [Xsd.isStringLexical])⟩

/-- So every RDF interpretation puts a value in the class `xsd:string`. -/
example (I : DInterp) (h : I.IsRDF) : ∃ x, I.InClass x (I.IS xsd.string) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 (I.strVal_lex_some "" (by simp [Xsd.isStringLexical]))
  exact ⟨x, (h.string_class x).2 ⟨"", hx⟩⟩

-- @tg: verifies:: [[openspec:rdf-semantics#RDF interpretations#Properties are resources]] {level: unit}
theorem property_is_resource (I : DInterp) (h : I.IsRDF) (x : I.Dom) (hx : I.IP x) : I.IR x :=
  RDFConditions.IP_IR h hx

-- @tg: verifies:: [[openspec:rdf-semantics#RDF interpretations#rdf type is a property]] {level: unit}
theorem type_is_property (I : DInterp) (h : I.IsRDF) : I.HoldsIRI (rdf.type, rdf.type, rdf.Property) :=
  h.axioms _ (by simp [Semantics.rdfAxioms])

-- @tg: verifies:: [[openspec:rdf-semantics#RDFS interpretations#Every resource is an rdfs Resource]] {level: unit}
theorem resource_class (I : DInterp) (h : I.IsRDFS) (x : I.Dom) (hx : I.IR x) :
    I.InClass x (I.IS rdfs.Resource) :=
  (h.2.resource x).2 hx

-- @tg: verifies:: [[openspec:rdf-semantics#RDFS interpretations#Container membership properties are below rdfs member]] {level: unit}
theorem member_below (I : DInterp) (h : I.IsRDFS) (n : Nat) :
    I.SubProp (I.IS (rdf.member (n + 1))) (I.IS rdfs.member) :=
  h.2.cmp _ (h.2.axioms_member n).1.2

-- @tg: verifies:: [[openspec:rdf-semantics#Entailment relations#Stronger regimes entail more]] {level: unit}
example (g h : Graph) (e : g.SimpleEntails h) : g.RDFSEntails h := e.toD.toRDF.toRDFS

-- @tg: verifies:: [[openspec:rdf-semantics#Entailment relations#A graph simply entails its subgraphs]] {level: unit}
theorem subgraph (t u : Triple) : (Graph.ofList [t, u]).SimpleEntails (Graph.singleton t) := by
  intro I ⟨A, hA, hg⟩
  exact ⟨A, hA, fun v hv => by
    rw [Graph.mem_singleton] at hv; subst hv
    exact hg _ (Graph.mem_ofList.2 (.head _))⟩

/-! ## Entailment over recognized datatypes -/

open Xsd in
private def L (lex : String) (d : DType) : Literal := .typed lex d.iri

open Xsd in
-- @tg: verifies:: [[openspec:rdf-semantics#XSD interpretations#Equal values denote the same element]] {level: unit}
theorem equal_values_same (I : XsdInterp [.integer]) : I.IL (L "042" .integer) = I.IL (L "42" .integer) :=
  (I.IL_xsd_eq _ _ (.num 42) (.num 42) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel)).2 rfl

open Xsd in
-- @tg: verifies:: [[openspec:rdf-semantics#XSD interpretations#Ill-typed recognized literals denote nothing]] {level: unit}
theorem ill_typed_integer (I : XsdInterp [.integer]) : I.IL (L "c" .integer) = none :=
  I.IL_xsd_none _ (by decide) (by decide +kernel)

open Xsd in
-- @tg: verifies:: [[openspec:rdf-semantics#XSD semantic conditions#An integer is a decimal]] {level: unit}
theorem integer_is_decimal (I : XsdInterp [.integer, .decimal]) (h : I.IsRDF) (x : I.Dom)
    (hx : I.IL (L "1" .integer) = some x) :
    I.InClass x (I.IS DType.integer.iri) ∧ I.InClass x (I.IS DType.decimal.iri) := by
  have hv : (L "1" .integer).dvalue? = some (.num 1) := by decide +kernel
  have hr : (L "1" .integer).recognized [.integer, .decimal] = true := by decide
  refine ⟨(h.2.typed_class _ (by decide) x).2 ⟨_, _, hr, hv, ⟨"1", hv⟩, hx⟩,
    (h.2.typed_class _ (by decide) x).2 ⟨_, _, hr, hv, ⟨"1", by decide +kernel⟩, hx⟩⟩

open Xsd in
-- @tg: verifies:: [[openspec:rdf-semantics#XSD semantic conditions#Recognized datatypes are rdfs Datatypes]] {level: unit}
theorem boolean_is_datatype (I : XsdInterp [.boolean]) (h : I.IsRDFS) :
    I.HoldsIRI (DType.boolean.iri, rdf.type, rdfs.Datatype) :=
  HoldsIRI.of_IEXT _ (h.2.2.datatypes _ (by decide))

open Xsd in
-- @tg: verifies:: [[openspec:rdf-semantics#Entailment over recognized datatypes#Base entailment carries over]] {level: unit}
example (g h : Graph) (ds : List DType) (e : g.RDFSEntails h) : g.RDFSEntailsOver ds h := e.over

open Xsd in
-- @tg: verifies:: [[openspec:rdf-semantics#Entailment over recognized datatypes#More datatypes entail more]] {level: unit}
example (g h : Graph) (e : g.RDFSEntailsOver [.integer] h) : g.RDFSEntailsOver [.integer, .decimal] h :=
  e.mono (fun d hd => by simp only [List.mem_singleton] at hd; subst hd; decide)

open Xsd in
example (g h : Graph) (ds : List DType) (e : g.RDFEntailsOver ds h) : g.RDFSEntailsOver ds h :=
  e.toRDFS

/-! ## Value normalization -/

open Xsd in
-- @tg: verifies:: [[openspec:rdf-semantics#Value normalization#Normalization reaches triple terms]] {level: unit}
theorem vnorm_triple_term :
    Term.vnorm [.integer] (.triple (.iri (ex "a")) (.iri (ex "b")) (.lit (L "042" .integer))) =
      .triple (.iri (ex "a")) (.iri (ex "b")) (.lit (L "42" .integer)) := by decide +kernel

open Xsd in
#guard (Graph.vnorm [.integer] (Graph.singleton ⟨.iri (ex "a1"), .iri (ex "p1"),
    .triple (.iri (ex "a")) (.iri (ex "b")) (.lit (L "042" .integer))⟩)).toList ==
  [⟨.iri (ex "a1"), .iri (ex "p1"), .triple (.iri (ex "a")) (.iri (ex "b")) (.lit (L "42" .integer))⟩]

open Xsd in
private def intG : Graph := Graph.ofList
  [⟨.iri (ex "a"), .iri (ex "p"), .lit (.typed "1" ⟨Xsd.ns ++ "int"⟩)⟩,
   ⟨.iri (ex "a"), .iri (ex "p"), .lit (.typed "01" ⟨Xsd.ns ++ "int"⟩)⟩]

open Xsd in
-- @tg: verifies:: [[openspec:rdf-semantics#Value normalization#Unrecognized datatypes are not equated]] {level: unit}
#guard (intG.vnorm DType.all).size == 2 && (intG.vnorm DType.all).toList == intG.toList

-- @tg: verifies:: [[openspec:rdf-semantics#Value normalization#Normalization preserves satisfaction]] {level: unit}
/-- info: 'LeanRDF.XsdInterp.satisfies_vnorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms XsdInterp.satisfies_vnorm

end LeanRDF.Tests.SemanticsBasics
