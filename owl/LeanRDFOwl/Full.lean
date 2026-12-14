module
public import LeanRDFOwl.Semantics

@[expose] public section

/-!
# The full OWL 2 RDF-Based conditions

The semantic conditions of OWL 2 RDF-Based Semantics (W3C Recommendation, 11 December 2012),
§5.1–§5.6 and §5.8–§5.15, transcribed one structure per subsection and one field per table row.
An "iff" row is one `↔` field; "s sequence of a₁, …, aₙ" is `ListOf I l as`; a count
`#{y | …} ≤ n` is `AtMost`; a set `{x | …}` ranges over `IR`. `OWLCondsFull` sits beside
`OWLConds`, the conditions the rules use, and implies it (`FullImplies.lean`).

Not transcribed: §5.7 (datatype restrictions and facets), the datatype map of Definition 4.1
beyond the datatypes `DInterp` recognizes, and the comprehension conditions (§8, informative).
The field `numbers` stands in for the part of Definition 4.1 that gives the canonical literals of
`xsd:nonNegativeInteger` and `"true"^^xsd:boolean` distinct values.
-- SIMPLIFICATION: [[simplifications#OWL 2 full conditions relative to LeanRDF's datatypes]]

## Review checklist (task 2.2)

Each structure was compared with its table of the specification, row by row:
- 5.1 `Universe` (Table 5.1): every part `S` and the condition on its instances; `IR ≠ ∅` is
  `SimpleInterp.IR_nonempty` and is not repeated.
- 5.2 `VocabClasses` (Table 5.2): every row; `= IOAP`, `= IODP`, `= IX`, `= IOXP`, `= IDC`,
  `= LV` define those parts here, so their rows reduce to `I(E) ∈ IC`.
- 5.3 `VocabProps` (Table 5.3): every row; the facet row is §5.7 and is not transcribed.
- 5.4 `Boolean`, 5.5 `Enumeration`: list rows audited: the premise is `ListOf` alone (plus
  `n ≥ 1` and the members' part where the table puts it in the premise), and everything after
  "iff", the members' membership in `IC` or `IDC` included, is on the right of `↔`.
- 5.6 `Restrictions` (Table 5.6): all fifteen rows; the two rows with `owl:onProperties` are
  read for one property, because no element denotes a tuple `(y₁, …, yₙ)` for `n ≥ 2`.
- 5.8 `RDFSVocab`, 5.9 `Equivalence`, 5.10 `NAry`, 5.11 `Chains` (premise `n ≥ 1`), 5.12
  `Inverse`, 5.13 `Characteristics`, 5.14 `Keys`, 5.15 `NPA`: every row, both directions of the
  existence rows of 5.10 and 5.15 included.
-/

namespace LeanRDF

/-- A literal of a datatype `DInterp` recognizes: `xsd:string`, `rdf:langString` or
`rdf:dirLangString`. -/
def Literal.IsRecognized : Literal → Prop
  | .typed _ dt => dt = Vocab.xsd.string
  | .lang _ _ => True
  | .dirLang _ _ _ => True

end LeanRDF

namespace LeanRDF.Owl

open Vocab SimpleInterp

/-! ## Counting and the canonical literals -/

/-- The canonical literal `"k"^^xsd:nonNegativeInteger`. -/
def nni (k : Nat) : Literal := .typed (toString k) nonNegativeInteger

/-- The literal `"true"^^xsd:boolean`. -/
def boolTrue : Literal := .typed "true" boolean

theorem nni_zero : nni 0 = zero := by
  have h : toString (0 : Nat) = "0" := by rw [Nat.toString_eq_ofList_toDigits, Nat.toDigits_zero]
  simp only [nni, h]; rfl
theorem nni_one : nni 1 = one := by
  have h : toString (1 : Nat) = "1" := by
    rw [Nat.toString_eq_ofList_toDigits, Nat.toDigits_of_lt_base (by decide),
      Nat.digitChar_eq_one.2 rfl]
  simp only [nni, h]; rfl

/-- `#{y | ⟨x, y⟩ ∈ IEXT(p)} ≤ n`: every list of distinct values of `p` at `x` has at most `n`
elements. Exact for infinite extensions too. -/
def AtMost (I : SimpleInterp) (p x : I.Dom) (n : Nat) : Prop :=
  ∀ ys : List I.Dom, ys.Nodup → (∀ y ∈ ys, I.IEXT p x y) → ys.length ≤ n

/-- `#{y | ⟨x, y⟩ ∈ IEXT(p)} ≥ n`. -/
def AtLeast (I : SimpleInterp) (p x : I.Dom) (n : Nat) : Prop :=
  ∃ ys : List I.Dom, ys.Nodup ∧ ys.length = n ∧ ∀ y ∈ ys, I.IEXT p x y

/-- `#{y | ⟨x, y⟩ ∈ IEXT(p) ∧ y ∈ ICEXT(c)} ≤ n`. -/
def AtMostQ (I : SimpleInterp) (p c x : I.Dom) (n : Nat) : Prop :=
  ∀ ys : List I.Dom, ys.Nodup → (∀ y ∈ ys, I.IEXT p x y ∧ I.InClass y c) → ys.length ≤ n

/-- `#{y | ⟨x, y⟩ ∈ IEXT(p) ∧ y ∈ ICEXT(c)} ≥ n`. -/
def AtLeastQ (I : SimpleInterp) (p c x : I.Dom) (n : Nat) : Prop :=
  ∃ ys : List I.Dom, ys.Nodup ∧ ys.length = n ∧ ∀ y ∈ ys, I.IEXT p x y ∧ I.InClass y c

theorem AtMost.one_eq {I : SimpleInterp} {p x : I.Dom} (h : AtMost I p x 1) {y z : I.Dom}
    (hy : I.IEXT p x y) (hz : I.IEXT p x z) : y = z := by
  apply Classical.byContradiction
  intro hne
  have := h [y, z] (by simp [hne]) (by simp [hy, hz])
  simp at this

theorem AtMost.zero_none {I : SimpleInterp} {p x : I.Dom} (h : AtMost I p x 0) (y : I.Dom) :
    ¬ I.IEXT p x y := fun hy => by
  have := h [y] (by simp) (by simp [hy])
  simp at this

theorem AtMostQ.one_eq {I : SimpleInterp} {p c x : I.Dom} (h : AtMostQ I p c x 1) {y z : I.Dom}
    (hy : I.IEXT p x y) (hyc : I.InClass y c) (hz : I.IEXT p x z) (hzc : I.InClass z c) :
    y = z := by
  apply Classical.byContradiction
  intro hne
  have := h [y, z] (by simp [hne]) (by simp [hy, hz, hyc, hzc])
  simp at this

theorem AtMostQ.zero_none {I : SimpleInterp} {p c x : I.Dom} (h : AtMostQ I p c x 0) (y : I.Dom)
    (hy : I.IEXT p x y) : ¬ I.InClass y c := fun hyc => by
  have := h [y] (by simp) (by simp [hy, hyc])
  simp at this

namespace Full

/-! ## The parts of the universe (§5.1) -/

variable (I : SimpleInterp)

/-- `LV = ICEXT(I(rdfs:Literal))`. -/
def LV (x : I.Dom) : Prop := I.InClass x (I.IS rdfs.Literal)
/-- `IDC = ICEXT(I(rdfs:Datatype))`. -/
def IDC (x : I.Dom) : Prop := I.InClass x (I.IS rdfs.Datatype)
/-- `IODP = ICEXT(I(owl:DatatypeProperty))`. -/
def IODP (x : I.Dom) : Prop := I.InClass x (I.IS DatatypeProperty)
/-- `IOAP = ICEXT(I(owl:AnnotationProperty))`. -/
def IOAP (x : I.Dom) : Prop := I.InClass x (I.IS AnnotationProperty)
/-- `IX = ICEXT(I(owl:Ontology))`. -/
def IX (x : I.Dom) : Prop := I.InClass x (I.IS Ontology)
/-- `IOXP = ICEXT(I(owl:OntologyProperty))`. -/
def IOXP (x : I.Dom) : Prop := I.InClass x (I.IS OntologyProperty)
/-- `ISEQ = ICEXT(I(rdf:List))`. -/
def ISEQ (x : I.Dom) : Prop := I.InClass x (I.IS rdf.List)
/-- `INNI = ICEXT(I(xsd:nonNegativeInteger))`. -/
def INNI (x : I.Dom) : Prop := I.InClass x (I.IS nonNegativeInteger)
/-- `ICEXT(I(owl:Restriction))`. -/
def Rst (x : I.Dom) : Prop := I.InClass x (I.IS Restriction)
/-- `ICEXT(I(owl:NegativePropertyAssertion))`. -/
def NPAx (x : I.Dom) : Prop := I.InClass x (I.IS NegativePropertyAssertion)
/-- `ICEXT(I(owl:AllDifferent))`. -/
def ADx (x : I.Dom) : Prop := I.InClass x (I.IS AllDifferent)

/-- A row of Table 5.2: `I(E) ∈ IC` and `ICEXT(I(E)) ⊆ S`. -/
def ClassSub (e : IRI) (S : I.Dom → Prop) : Prop :=
  I.IC (I.IS e) ∧ ∀ x, I.InClass x (I.IS e) → S x

/-- A row of Table 5.2: `I(E) ∈ IC` and `ICEXT(I(E)) = S`. -/
def ClassEq (e : IRI) (S : I.Dom → Prop) : Prop :=
  I.IC (I.IS e) ∧ ∀ x, I.InClass x (I.IS e) ↔ S x

/-- A row of Table 5.3: `I(E) ∈ K` and `IEXT(I(E)) ⊆ S × T`. -/
def PropSub (K : I.Dom → Prop) (e : IRI) (S T : I.Dom → Prop) : Prop :=
  K (I.IS e) ∧ ∀ x y, I.IEXT (I.IS e) x y → S x ∧ T y

/-- Table 5.1: the parts of the universe. `IR ≠ ∅` is `SimpleInterp.IR_nonempty`. -/
structure Universe : Prop where
  /-- `LV ⊆ IR`. -/
  LV_IR : ∀ x, LV I x → I.IR x
  /-- `IX ⊆ IR`. -/
  IX_IR : ∀ x, IX I x → I.IR x
  /-- `IC ⊆ IR`. -/
  IC_IR : ∀ c, I.IC c → I.IR c
  /-- `c ∈ IC` gives `ICEXT(c) ⊆ IR`. -/
  IC_ext : ∀ c x, I.IC c → I.InClass x c → I.IR x
  /-- `IDC ⊆ IC`. -/
  IDC_IC : ∀ d, IDC I d → I.IC d
  /-- `d ∈ IDC` gives `ICEXT(d) ⊆ LV`. -/
  IDC_ext : ∀ d x, IDC I d → I.InClass x d → LV I x
  /-- `IP ⊆ IR`. -/
  IP_IR : ∀ p, I.IP p → I.IR p
  /-- `p ∈ IP` gives `IEXT(p) ⊆ IR × IR`. -/
  IP_ext : ∀ p x y, I.IP p → I.IEXT p x y → I.IR x ∧ I.IR y
  /-- `IODP ⊆ IP`. -/
  IODP_IP : ∀ p, IODP I p → I.IP p
  /-- `p ∈ IODP` gives `IEXT(p) ⊆ IR × LV`. -/
  IODP_ext : ∀ p x y, IODP I p → I.IEXT p x y → I.IR x ∧ LV I y
  /-- `IOXP ⊆ IP`. -/
  IOXP_IP : ∀ p, IOXP I p → I.IP p
  /-- `p ∈ IOXP` gives `IEXT(p) ⊆ IX × IX`. -/
  IOXP_ext : ∀ p x y, IOXP I p → I.IEXT p x y → IX I x ∧ IX I y
  /-- `IOAP ⊆ IP`. -/
  IOAP_IP : ∀ p, IOAP I p → I.IP p
  /-- `p ∈ IOAP` gives `IEXT(p) ⊆ IR × IR`. -/
  IOAP_ext : ∀ p x y, IOAP I p → I.IEXT p x y → I.IR x ∧ I.IR y

/-- The datatypes of §3.3 that LeanRDF interprets: the three `DInterp` recognizes, and the two
whose canonical literals `numbers` gives values. -/
def fullDatatypes : List IRI :=
  [xsd.string, rdf.langString, rdf.dirLangString, nonNegativeInteger, boolean]

/-- Table 5.2: the classes of the vocabulary. -/
structure VocabClasses : Prop where
  /-- `owl:AllDifferent`: `∈ IC`, `⊆ IR`. -/
  allDifferent : ClassSub I AllDifferent I.IR
  /-- `owl:AllDisjointClasses`: `∈ IC`, `⊆ IR`. -/
  allDisjointClasses : ClassSub I AllDisjointClasses I.IR
  /-- `owl:AllDisjointProperties`: `∈ IC`, `⊆ IR`. -/
  allDisjointProperties : ClassSub I AllDisjointProperties I.IR
  /-- `owl:Annotation`: `∈ IC`, `⊆ IR`. -/
  annotation : ClassSub I Annotation I.IR
  /-- `owl:AnnotationProperty`: `∈ IC`, `= IOAP`. -/
  annotationProperty : I.IC (I.IS AnnotationProperty)
  /-- `owl:AsymmetricProperty`: `∈ IC`, `⊆ IP`. -/
  asymmetricProperty : ClassSub I AsymmetricProperty I.IP
  /-- `owl:Axiom`: `∈ IC`, `⊆ IR`. -/
  axiom_ : ClassSub I Axiom I.IR
  /-- `rdfs:Class`: `∈ IC`, `= IC`. -/
  rdfsClass : I.IC (I.IS rdfs.Class)
  /-- `owl:Class`: `∈ IC`, `= IC`. -/
  owlClass : ClassEq I «Class» I.IC
  /-- `owl:DataRange`: `∈ IC`, `= IDC`. -/
  dataRange : ClassEq I DataRange (IDC I)
  /-- `rdfs:Datatype`: `∈ IC`, `= IDC`. -/
  datatype : I.IC (I.IS rdfs.Datatype)
  /-- `owl:DatatypeProperty`: `∈ IC`, `= IODP`. -/
  datatypeProperty : I.IC (I.IS DatatypeProperty)
  /-- `owl:DeprecatedClass`: `∈ IC`, `⊆ IC`. -/
  deprecatedClass : ClassSub I DeprecatedClass I.IC
  /-- `owl:DeprecatedProperty`: `∈ IC`, `⊆ IP`. -/
  deprecatedProperty : ClassSub I DeprecatedProperty I.IP
  /-- `owl:FunctionalProperty`: `∈ IC`, `⊆ IP`. -/
  functionalProperty : ClassSub I FunctionalProperty I.IP
  /-- `owl:InverseFunctionalProperty`: `∈ IC`, `⊆ IP`. -/
  inverseFunctionalProperty : ClassSub I InverseFunctionalProperty I.IP
  /-- `owl:IrreflexiveProperty`: `∈ IC`, `⊆ IP`. -/
  irreflexiveProperty : ClassSub I IrreflexiveProperty I.IP
  /-- `rdfs:Literal`: `∈ IDC`, `= LV`. -/
  literal : IDC I (I.IS rdfs.Literal)
  /-- `owl:NamedIndividual`: `∈ IC`, `⊆ IR`. -/
  namedIndividual : ClassSub I NamedIndividual I.IR
  /-- `owl:NegativePropertyAssertion`: `∈ IC`, `⊆ IR`. -/
  negativePropertyAssertion : ClassSub I NegativePropertyAssertion I.IR
  /-- `owl:Nothing`: `∈ IC`, `= ∅`. -/
  nothing : ClassEq I Nothing fun _ => False
  /-- `owl:ObjectProperty`: `∈ IC`, `= IP`. -/
  objectProperty : ClassEq I ObjectProperty I.IP
  /-- `owl:Ontology`: `∈ IC`, `= IX`. -/
  ontology : I.IC (I.IS Ontology)
  /-- `owl:OntologyProperty`: `∈ IC`, `= IOXP`. -/
  ontologyProperty : I.IC (I.IS OntologyProperty)
  /-- `rdf:Property`: `∈ IC`, `= IP`. -/
  property : ClassEq I rdf.Property I.IP
  /-- `owl:ReflexiveProperty`: `∈ IC`, `⊆ IP`. -/
  reflexiveProperty : ClassSub I ReflexiveProperty I.IP
  /-- `rdfs:Resource`: `∈ IC`, `= IR`. -/
  resource : ClassEq I rdfs.Resource I.IR
  /-- `owl:Restriction`: `∈ IC`, `⊆ IC`. -/
  restriction : ClassSub I Restriction I.IC
  /-- `owl:SymmetricProperty`: `∈ IC`, `⊆ IP`. -/
  symmetricProperty : ClassSub I SymmetricProperty I.IP
  /-- `owl:Thing`: `∈ IC`, `= IR`. -/
  thing : ClassEq I Thing I.IR
  /-- `owl:TransitiveProperty`: `∈ IC`, `⊆ IP`. -/
  transitiveProperty : ClassSub I TransitiveProperty I.IP
  /-- Every datatype `E` of §3.3 that LeanRDF interprets: `I(E) ∈ IDC`, `ICEXT(I(E)) ⊆ LV`. -/
  datatypes : ∀ e ∈ fullDatatypes, IDC I (I.IS e) ∧ ∀ x, I.InClass x (I.IS e) → LV I x

/-- Table 5.3: the properties of the vocabulary. The facet row belongs to §5.7. -/
structure VocabProps : Prop where
  /-- `owl:allValuesFrom`: `∈ IP`, `⊆ ICEXT(I(owl:Restriction)) × IC`. -/
  allValuesFrom : PropSub I I.IP allValuesFrom (Rst I) I.IC
  /-- `owl:annotatedProperty`: `∈ IP`, `⊆ IR × IR`. -/
  annotatedProperty : PropSub I I.IP annotatedProperty I.IR I.IR
  /-- `owl:annotatedSource`: `∈ IP`, `⊆ IR × IR`. -/
  annotatedSource : PropSub I I.IP annotatedSource I.IR I.IR
  /-- `owl:annotatedTarget`: `∈ IP`, `⊆ IR × IR`. -/
  annotatedTarget : PropSub I I.IP annotatedTarget I.IR I.IR
  /-- `owl:assertionProperty`: `∈ IP`, `⊆ ICEXT(I(owl:NegativePropertyAssertion)) × IP`. -/
  assertionProperty : PropSub I I.IP assertionProperty (NPAx I) I.IP
  /-- `owl:backwardCompatibleWith`: `∈ IOXP ∩ IOAP`, `⊆ IX × IX`. -/
  backwardCompatibleWith : PropSub I (fun x => IOXP I x ∧ IOAP I x) backwardCompatibleWith (IX I) (IX I)
  /-- `owl:bottomDataProperty`: `∈ IODP`, `= ∅`. -/
  bottomDataProperty : IODP I (I.IS bottomDataProperty) ∧ ∀ x y, ¬ I.IEXT (I.IS bottomDataProperty) x y
  /-- `owl:bottomObjectProperty`: `∈ IP`, `= ∅`. -/
  bottomObjectProperty : I.IP (I.IS bottomObjectProperty) ∧ ∀ x y, ¬ I.IEXT (I.IS bottomObjectProperty) x y
  /-- `owl:cardinality`: `∈ IP`, `⊆ ICEXT(I(owl:Restriction)) × INNI`. -/
  cardinality : PropSub I I.IP cardinality (Rst I) (INNI I)
  /-- `rdfs:comment`: `∈ IOAP`, `⊆ IR × LV`. -/
  comment : PropSub I (IOAP I) rdfs.comment I.IR (LV I)
  /-- `owl:complementOf`: `∈ IP`, `⊆ IC × IC`. -/
  complementOf : PropSub I I.IP complementOf I.IC I.IC
  /-- `owl:datatypeComplementOf`: `∈ IP`, `⊆ IDC × IDC`. -/
  datatypeComplementOf : PropSub I I.IP datatypeComplementOf (IDC I) (IDC I)
  /-- `owl:deprecated`: `∈ IOAP`, `⊆ IR × IR`. -/
  deprecated : PropSub I (IOAP I) deprecated I.IR I.IR
  /-- `owl:differentFrom`: `∈ IP`, `⊆ IR × IR`. -/
  differentFrom : PropSub I I.IP differentFrom I.IR I.IR
  /-- `owl:disjointUnionOf`: `∈ IP`, `⊆ IC × ISEQ`. -/
  disjointUnionOf : PropSub I I.IP disjointUnionOf I.IC (ISEQ I)
  /-- `owl:disjointWith`: `∈ IP`, `⊆ IC × IC`. -/
  disjointWith : PropSub I I.IP disjointWith I.IC I.IC
  /-- `owl:distinctMembers`: `∈ IP`, `⊆ ICEXT(I(owl:AllDifferent)) × ISEQ`. -/
  distinctMembers : PropSub I I.IP distinctMembers (ADx I) (ISEQ I)
  /-- `owl:equivalentClass`: `∈ IP`, `⊆ IC × IC`. -/
  equivalentClass : PropSub I I.IP equivalentClass I.IC I.IC
  /-- `owl:equivalentProperty`: `∈ IP`, `⊆ IP × IP`. -/
  equivalentProperty : PropSub I I.IP equivalentProperty I.IP I.IP
  /-- `owl:hasKey`: `∈ IP`, `⊆ IC × ISEQ`. -/
  hasKey : PropSub I I.IP hasKey I.IC (ISEQ I)
  /-- `owl:hasSelf`: `∈ IP`, `⊆ ICEXT(I(owl:Restriction)) × IR`. -/
  hasSelf : PropSub I I.IP hasSelf (Rst I) I.IR
  /-- `owl:hasValue`: `∈ IP`, `⊆ ICEXT(I(owl:Restriction)) × IR`. -/
  hasValue : PropSub I I.IP hasValue (Rst I) I.IR
  /-- `owl:imports`: `∈ IOXP`, `⊆ IX × IX`. -/
  imports : PropSub I (IOXP I) imports (IX I) (IX I)
  /-- `owl:incompatibleWith`: `∈ IOXP ∩ IOAP`, `⊆ IX × IX`. -/
  incompatibleWith : PropSub I (fun x => IOXP I x ∧ IOAP I x) incompatibleWith (IX I) (IX I)
  /-- `owl:intersectionOf`: `∈ IP`, `⊆ IC × ISEQ`. -/
  intersectionOf : PropSub I I.IP intersectionOf I.IC (ISEQ I)
  /-- `owl:inverseOf`: `∈ IP`, `⊆ IP × IP`. -/
  inverseOf : PropSub I I.IP inverseOf I.IP I.IP
  /-- `rdfs:isDefinedBy`: `∈ IOAP`, `⊆ IR × IR`. -/
  isDefinedBy : PropSub I (IOAP I) rdfs.isDefinedBy I.IR I.IR
  /-- `rdfs:label`: `∈ IOAP`, `⊆ IR × LV`. -/
  label : PropSub I (IOAP I) rdfs.label I.IR (LV I)
  /-- `owl:maxCardinality`: `∈ IP`, `⊆ ICEXT(I(owl:Restriction)) × INNI`. -/
  maxCardinality : PropSub I I.IP maxCardinality (Rst I) (INNI I)
  /-- `owl:maxQualifiedCardinality`: `∈ IP`, `⊆ ICEXT(I(owl:Restriction)) × INNI`. -/
  maxQualifiedCardinality : PropSub I I.IP maxQualifiedCardinality (Rst I) (INNI I)
  /-- `owl:members`: `∈ IP`, `⊆ IR × ISEQ`. -/
  members : PropSub I I.IP members I.IR (ISEQ I)
  /-- `owl:minCardinality`: `∈ IP`, `⊆ ICEXT(I(owl:Restriction)) × INNI`. -/
  minCardinality : PropSub I I.IP minCardinality (Rst I) (INNI I)
  /-- `owl:minQualifiedCardinality`: `∈ IP`, `⊆ ICEXT(I(owl:Restriction)) × INNI`. -/
  minQualifiedCardinality : PropSub I I.IP minQualifiedCardinality (Rst I) (INNI I)
  /-- `owl:onClass`: `∈ IP`, `⊆ ICEXT(I(owl:Restriction)) × IC`. -/
  onClass : PropSub I I.IP onClass (Rst I) I.IC
  /-- `owl:onDataRange`: `∈ IP`, `⊆ ICEXT(I(owl:Restriction)) × IDC`. -/
  onDataRange : PropSub I I.IP onDataRange (Rst I) (IDC I)
  /-- `owl:onDatatype`: `∈ IP`, `⊆ IDC × IDC`. -/
  onDatatype : PropSub I I.IP onDatatype (IDC I) (IDC I)
  /-- `owl:oneOf`: `∈ IP`, `⊆ IC × ISEQ`. -/
  oneOf : PropSub I I.IP oneOf I.IC (ISEQ I)
  /-- `owl:onProperty`: `∈ IP`, `⊆ ICEXT(I(owl:Restriction)) × IP`. -/
  onProperty : PropSub I I.IP onProperty (Rst I) I.IP
  /-- `owl:onProperties`: `∈ IP`, `⊆ ICEXT(I(owl:Restriction)) × ISEQ`. -/
  onProperties : PropSub I I.IP onProperties (Rst I) (ISEQ I)
  /-- `owl:priorVersion`: `∈ IOXP ∩ IOAP`, `⊆ IX × IX`. -/
  priorVersion : PropSub I (fun x => IOXP I x ∧ IOAP I x) priorVersion (IX I) (IX I)
  /-- `owl:propertyChainAxiom`: `∈ IP`, `⊆ IP × ISEQ`. -/
  propertyChainAxiom : PropSub I I.IP propertyChainAxiom I.IP (ISEQ I)
  /-- `owl:propertyDisjointWith`: `∈ IP`, `⊆ IP × IP`. -/
  propertyDisjointWith : PropSub I I.IP propertyDisjointWith I.IP I.IP
  /-- `owl:qualifiedCardinality`: `∈ IP`, `⊆ ICEXT(I(owl:Restriction)) × INNI`. -/
  qualifiedCardinality : PropSub I I.IP qualifiedCardinality (Rst I) (INNI I)
  /-- `owl:sameAs`: `∈ IP`, `⊆ IR × IR`. -/
  sameAs : PropSub I I.IP sameAs I.IR I.IR
  /-- `rdfs:seeAlso`: `∈ IOAP`, `⊆ IR × IR`. -/
  seeAlso : PropSub I (IOAP I) rdfs.seeAlso I.IR I.IR
  /-- `owl:someValuesFrom`: `∈ IP`, `⊆ ICEXT(I(owl:Restriction)) × IC`. -/
  someValuesFrom : PropSub I I.IP someValuesFrom (Rst I) I.IC
  /-- `owl:sourceIndividual`: `∈ IP`, `⊆ ICEXT(I(owl:NegativePropertyAssertion)) × IR`. -/
  sourceIndividual : PropSub I I.IP sourceIndividual (NPAx I) I.IR
  /-- `owl:targetIndividual`: `∈ IP`, `⊆ ICEXT(I(owl:NegativePropertyAssertion)) × IR`. -/
  targetIndividual : PropSub I I.IP targetIndividual (NPAx I) I.IR
  /-- `owl:targetValue`: `∈ IP`, `⊆ ICEXT(I(owl:NegativePropertyAssertion)) × LV`. -/
  targetValue : PropSub I I.IP targetValue (NPAx I) (LV I)
  /-- `owl:topDataProperty`: `∈ IODP`, `= IR × LV`. -/
  topDataProperty : IODP I (I.IS topDataProperty) ∧
    ∀ x y, I.IEXT (I.IS topDataProperty) x y ↔ I.IR x ∧ LV I y
  /-- `owl:topObjectProperty`: `∈ IP`, `= IR × IR`. -/
  topObjectProperty : I.IP (I.IS topObjectProperty) ∧
    ∀ x y, I.IEXT (I.IS topObjectProperty) x y ↔ I.IR x ∧ I.IR y
  /-- `owl:unionOf`: `∈ IP`, `⊆ IC × ISEQ`. -/
  unionOf : PropSub I I.IP unionOf I.IC (ISEQ I)
  /-- `owl:versionInfo`: `∈ IOAP`, `⊆ IR × IR`. -/
  versionInfo : PropSub I (IOAP I) versionInfo I.IR I.IR
  /-- `owl:versionIRI`: `∈ IOXP`, `⊆ IX × IX`. -/
  versionIRI : PropSub I (IOXP I) versionIRI (IX I) (IX I)
  /-- `owl:withRestrictions`: `∈ IP`, `⊆ IDC × ISEQ`. -/
  withRestrictions : PropSub I I.IP withRestrictions (IDC I) (ISEQ I)

/-- Table 5.4: Boolean connectives. -/
structure Boolean : Prop where
  /-- If `s` is a sequence of `c₁, …, cₙ ∈ IR`: `⟨z, s⟩ ∈ IEXT(I(owl:intersectionOf))` iff
  `z, c₁, …, cₙ ∈ IC` and `ICEXT(z) = ICEXT(c₁) ∩ … ∩ ICEXT(cₙ)`. -/
  intersectionOf : ∀ z l cs, ListOf I l cs →
    (I.IEXT (I.IS Owl.intersectionOf) z l ↔
      I.IC z ∧ (∀ c ∈ cs, I.IC c) ∧ ∀ y, I.IR y → (I.InClass y z ↔ ∀ c ∈ cs, I.InClass y c))
  /-- If `s` is a sequence of `d₁, …, dₙ ∈ IDC`, `n ≥ 1`: `⟨z, s⟩ ∈ IEXT(I(owl:intersectionOf))`
  iff `z ∈ IDC` and `ICEXT(z) = ICEXT(d₁) ∩ … ∩ ICEXT(dₙ)`. -/
  intersectionOfData : ∀ z l ds, ds ≠ [] → ListOf I l ds → (∀ d ∈ ds, IDC I d) →
    (I.IEXT (I.IS Owl.intersectionOf) z l ↔
      IDC I z ∧ ∀ y, I.InClass y z ↔ ∀ d ∈ ds, I.InClass y d)
  /-- If `s` is a sequence of `c₁, …, cₙ ∈ IR`: `⟨z, s⟩ ∈ IEXT(I(owl:unionOf))` iff
  `z, c₁, …, cₙ ∈ IC` and `ICEXT(z) = ICEXT(c₁) ∪ … ∪ ICEXT(cₙ)`. -/
  unionOf : ∀ z l cs, ListOf I l cs →
    (I.IEXT (I.IS Owl.unionOf) z l ↔
      I.IC z ∧ (∀ c ∈ cs, I.IC c) ∧ ∀ y, I.InClass y z ↔ ∃ c ∈ cs, I.InClass y c)
  /-- If `s` is a sequence of `d₁, …, dₙ ∈ IDC`, `n ≥ 1`: `⟨z, s⟩ ∈ IEXT(I(owl:unionOf))` iff
  `z ∈ IDC` and `ICEXT(z) = ICEXT(d₁) ∪ … ∪ ICEXT(dₙ)`. -/
  unionOfData : ∀ z l ds, ds ≠ [] → ListOf I l ds → (∀ d ∈ ds, IDC I d) →
    (I.IEXT (I.IS Owl.unionOf) z l ↔
      IDC I z ∧ ∀ y, I.InClass y z ↔ ∃ d ∈ ds, I.InClass y d)
  /-- `⟨z, c⟩ ∈ IEXT(I(owl:complementOf))` iff `z, c ∈ IC` and `ICEXT(z) = IR \ ICEXT(c)`. -/
  complementOf : ∀ z c, I.IEXT (I.IS Owl.complementOf) z c ↔
    I.IC z ∧ I.IC c ∧ ∀ y, I.InClass y z ↔ I.IR y ∧ ¬ I.InClass y c
  /-- `⟨z, d⟩ ∈ IEXT(I(owl:datatypeComplementOf))` iff `z, d ∈ IDC` and
  `ICEXT(z) = LV \ ICEXT(d)`. -/
  datatypeComplementOf : ∀ z d, I.IEXT (I.IS Owl.datatypeComplementOf) z d ↔
    IDC I z ∧ IDC I d ∧ ∀ y, I.InClass y z ↔ LV I y ∧ ¬ I.InClass y d

/-- Table 5.5: enumerations. -/
structure Enumeration : Prop where
  /-- If `s` is a sequence of `a₁, …, aₙ ∈ IR`: `⟨z, s⟩ ∈ IEXT(I(owl:oneOf))` iff `z ∈ IC` and
  `ICEXT(z) = {a₁, …, aₙ}`. -/
  oneOf : ∀ z l as, ListOf I l as →
    (I.IEXT (I.IS Owl.oneOf) z l ↔ I.IC z ∧ ∀ y, I.InClass y z ↔ y ∈ as)
  /-- If `s` is a sequence of `v₁, …, vₙ ∈ LV`, `n ≥ 1`: `⟨z, s⟩ ∈ IEXT(I(owl:oneOf))` iff
  `z ∈ IDC` and `ICEXT(z) = {v₁, …, vₙ}`. -/
  oneOfData : ∀ z l vs, vs ≠ [] → ListOf I l vs → (∀ v ∈ vs, LV I v) →
    (I.IEXT (I.IS Owl.oneOf) z l ↔ IDC I z ∧ ∀ y, I.InClass y z ↔ y ∈ vs)

/-- Table 5.6: property restrictions. A count against `n` reads `n` as the value of the
canonical literal `nni k`. -/
structure Restrictions : Prop where
  /-- `⟨z, c⟩ ∈ IEXT(I(owl:someValuesFrom))`, `⟨z, p⟩ ∈ IEXT(I(owl:onProperty))` give
  `ICEXT(z) = {x | ∃ y : ⟨x, y⟩ ∈ IEXT(p) ∧ y ∈ ICEXT(c)}`. -/
  someValuesFrom : ∀ z c p, I.IEXT (I.IS Owl.someValuesFrom) z c → I.IEXT (I.IS Owl.onProperty) z p →
    ∀ x, I.InClass x z ↔ I.IR x ∧ ∃ y, I.IEXT p x y ∧ I.InClass y c
  /-- The row with `owl:onProperties`, for a sequence of one property `p₁`: `p₁ ∈ IP` and
  `ICEXT(z) = {x | ∃ y₁ : ⟨x, y₁⟩ ∈ IEXT(p₁) ∧ y₁ ∈ ICEXT(c)}`. -/
  someValuesFromN : ∀ z c l p, ListOf I l [p] → I.IEXT (I.IS Owl.someValuesFrom) z c →
    I.IEXT (I.IS Owl.onProperties) z l →
    I.IP p ∧ ∀ x, I.InClass x z ↔ I.IR x ∧ ∃ y, I.IEXT p x y ∧ I.InClass y c
  /-- `⟨z, c⟩ ∈ IEXT(I(owl:allValuesFrom))`, `⟨z, p⟩ ∈ IEXT(I(owl:onProperty))` give
  `ICEXT(z) = {x | ∀ y : ⟨x, y⟩ ∈ IEXT(p) → y ∈ ICEXT(c)}`. -/
  allValuesFrom : ∀ z c p, I.IEXT (I.IS Owl.allValuesFrom) z c → I.IEXT (I.IS Owl.onProperty) z p →
    ∀ x, I.InClass x z ↔ I.IR x ∧ ∀ y, I.IEXT p x y → I.InClass y c
  /-- The row with `owl:onProperties`, for a sequence of one property. -/
  allValuesFromN : ∀ z c l p, ListOf I l [p] → I.IEXT (I.IS Owl.allValuesFrom) z c →
    I.IEXT (I.IS Owl.onProperties) z l →
    I.IP p ∧ ∀ x, I.InClass x z ↔ I.IR x ∧ ∀ y, I.IEXT p x y → I.InClass y c
  /-- `⟨z, a⟩ ∈ IEXT(I(owl:hasValue))`, `⟨z, p⟩ ∈ IEXT(I(owl:onProperty))` give
  `ICEXT(z) = {x | ⟨x, a⟩ ∈ IEXT(p)}`. -/
  hasValue : ∀ z a p, I.IEXT (I.IS Owl.hasValue) z a → I.IEXT (I.IS Owl.onProperty) z p →
    ∀ x, I.InClass x z ↔ I.IR x ∧ I.IEXT p x a
  /-- `⟨z, v⟩ ∈ IEXT(I(owl:hasSelf))`, `⟨z, p⟩ ∈ IEXT(I(owl:onProperty))` give
  `ICEXT(z) = {x | ⟨x, x⟩ ∈ IEXT(p)}`; `v` is not constrained. -/
  hasSelf : ∀ z v p, I.IEXT (I.IS Owl.hasSelf) z v → I.IEXT (I.IS Owl.onProperty) z p →
    ∀ x, I.InClass x z ↔ I.IR x ∧ I.IEXT p x x
  /-- `⟨z, n⟩ ∈ IEXT(I(owl:minCardinality))`, `⟨z, p⟩ ∈ IEXT(I(owl:onProperty))` give
  `ICEXT(z) = {x | #{y | ⟨x, y⟩ ∈ IEXT(p)} ≥ n}`. -/
  minCardinality : ∀ z k n p, I.IL (nni k) = some n → I.IEXT (I.IS Owl.minCardinality) z n →
    I.IEXT (I.IS Owl.onProperty) z p → ∀ x, I.InClass x z ↔ I.IR x ∧ AtLeast I p x k
  /-- `owl:maxCardinality`: `ICEXT(z) = {x | #{y | ⟨x, y⟩ ∈ IEXT(p)} ≤ n}`. -/
  maxCardinality : ∀ z k n p, I.IL (nni k) = some n → I.IEXT (I.IS Owl.maxCardinality) z n →
    I.IEXT (I.IS Owl.onProperty) z p → ∀ x, I.InClass x z ↔ I.IR x ∧ AtMost I p x k
  /-- `owl:cardinality`: `ICEXT(z) = {x | #{y | ⟨x, y⟩ ∈ IEXT(p)} = n}`. -/
  cardinality : ∀ z k n p, I.IL (nni k) = some n → I.IEXT (I.IS Owl.cardinality) z n →
    I.IEXT (I.IS Owl.onProperty) z p →
    ∀ x, I.InClass x z ↔ I.IR x ∧ AtMost I p x k ∧ AtLeast I p x k
  /-- `owl:minQualifiedCardinality` with `owl:onClass`:
  `ICEXT(z) = {x | #{y | ⟨x, y⟩ ∈ IEXT(p) ∧ y ∈ ICEXT(c)} ≥ n}`. -/
  minQCardClass : ∀ z k n p c, I.IL (nni k) = some n →
    I.IEXT (I.IS Owl.minQualifiedCardinality) z n → I.IEXT (I.IS Owl.onProperty) z p →
    I.IEXT (I.IS Owl.onClass) z c → ∀ x, I.InClass x z ↔ I.IR x ∧ AtLeastQ I p c x k
  /-- `owl:minQualifiedCardinality` with `owl:onDataRange`: `p ∈ IODP` and
  `ICEXT(z) = {x | #{y ∈ LV | ⟨x, y⟩ ∈ IEXT(p) ∧ y ∈ ICEXT(d)} ≥ n}` (`ICEXT(d) ⊆ LV`). -/
  minQCardData : ∀ z k n p d, I.IL (nni k) = some n →
    I.IEXT (I.IS Owl.minQualifiedCardinality) z n → I.IEXT (I.IS Owl.onProperty) z p →
    I.IEXT (I.IS Owl.onDataRange) z d →
    IODP I p ∧ ∀ x, I.InClass x z ↔ I.IR x ∧ AtLeastQ I p d x k
  /-- `owl:maxQualifiedCardinality` with `owl:onClass`: `≤ n`. -/
  maxQCardClass : ∀ z k n p c, I.IL (nni k) = some n →
    I.IEXT (I.IS Owl.maxQualifiedCardinality) z n → I.IEXT (I.IS Owl.onProperty) z p →
    I.IEXT (I.IS Owl.onClass) z c → ∀ x, I.InClass x z ↔ I.IR x ∧ AtMostQ I p c x k
  /-- `owl:maxQualifiedCardinality` with `owl:onDataRange`: `p ∈ IODP`, `≤ n`. -/
  maxQCardData : ∀ z k n p d, I.IL (nni k) = some n →
    I.IEXT (I.IS Owl.maxQualifiedCardinality) z n → I.IEXT (I.IS Owl.onProperty) z p →
    I.IEXT (I.IS Owl.onDataRange) z d →
    IODP I p ∧ ∀ x, I.InClass x z ↔ I.IR x ∧ AtMostQ I p d x k
  /-- `owl:qualifiedCardinality` with `owl:onClass`: `= n`. -/
  qCardClass : ∀ z k n p c, I.IL (nni k) = some n →
    I.IEXT (I.IS Owl.qualifiedCardinality) z n → I.IEXT (I.IS Owl.onProperty) z p →
    I.IEXT (I.IS Owl.onClass) z c →
    ∀ x, I.InClass x z ↔ I.IR x ∧ AtMostQ I p c x k ∧ AtLeastQ I p c x k
  /-- `owl:qualifiedCardinality` with `owl:onDataRange`: `p ∈ IODP`, `= n`. -/
  qCardData : ∀ z k n p d, I.IL (nni k) = some n →
    I.IEXT (I.IS Owl.qualifiedCardinality) z n → I.IEXT (I.IS Owl.onProperty) z p →
    I.IEXT (I.IS Owl.onDataRange) z d →
    IODP I p ∧ ∀ x, I.InClass x z ↔ I.IR x ∧ AtMostQ I p d x k ∧ AtLeastQ I p d x k

/-- Table 5.8: the RDFS vocabulary, every row "iff". -/
structure RDFSVocab : Prop where
  /-- `⟨c₁, c₂⟩ ∈ IEXT(I(rdfs:subClassOf))` iff `c₁, c₂ ∈ IC`, `ICEXT(c₁) ⊆ ICEXT(c₂)`. -/
  subClassOf : ∀ c d, I.SubClass c d ↔ I.IC c ∧ I.IC d ∧ ∀ x, I.InClass x c → I.InClass x d
  /-- `⟨p₁, p₂⟩ ∈ IEXT(I(rdfs:subPropertyOf))` iff `p₁, p₂ ∈ IP`, `IEXT(p₁) ⊆ IEXT(p₂)`. -/
  subPropertyOf : ∀ p q, I.SubProp p q ↔ I.IP p ∧ I.IP q ∧ ∀ x y, I.IEXT p x y → I.IEXT q x y
  /-- `⟨p, c⟩ ∈ IEXT(I(rdfs:domain))` iff `p ∈ IP`, `c ∈ IC`,
  `∀ x, y : ⟨x, y⟩ ∈ IEXT(p) → x ∈ ICEXT(c)`. -/
  domain : ∀ p c, I.IEXT (I.IS rdfs.domain) p c ↔
    I.IP p ∧ I.IC c ∧ ∀ x y, I.IEXT p x y → I.InClass x c
  /-- `⟨p, c⟩ ∈ IEXT(I(rdfs:range))` iff `p ∈ IP`, `c ∈ IC`,
  `∀ x, y : ⟨x, y⟩ ∈ IEXT(p) → y ∈ ICEXT(c)`. -/
  range : ∀ p c, I.IEXT (I.IS rdfs.range) p c ↔
    I.IP p ∧ I.IC c ∧ ∀ x y, I.IEXT p x y → I.InClass y c

/-- Table 5.9: equivalence and disjointness. -/
structure Equivalence : Prop where
  /-- `⟨a₁, a₂⟩ ∈ IEXT(I(owl:sameAs))` iff `a₁ = a₂` (on `IR`). -/
  sameAs : ∀ x y, I.IEXT (I.IS Owl.sameAs) x y ↔ x = y ∧ I.IR x
  /-- `⟨a₁, a₂⟩ ∈ IEXT(I(owl:differentFrom))` iff `a₁ ≠ a₂` (on `IR`). -/
  differentFrom : ∀ x y, I.IEXT (I.IS Owl.differentFrom) x y ↔ x ≠ y ∧ I.IR x ∧ I.IR y
  /-- `⟨c₁, c₂⟩ ∈ IEXT(I(owl:equivalentClass))` iff `c₁, c₂ ∈ IC`, `ICEXT(c₁) = ICEXT(c₂)`. -/
  equivalentClass : ∀ c d, I.IEXT (I.IS Owl.equivalentClass) c d ↔
    I.IC c ∧ I.IC d ∧ ∀ x, I.InClass x c ↔ I.InClass x d
  /-- `⟨c₁, c₂⟩ ∈ IEXT(I(owl:disjointWith))` iff `c₁, c₂ ∈ IC`, `ICEXT(c₁) ∩ ICEXT(c₂) = ∅`. -/
  disjointWith : ∀ c d, I.IEXT (I.IS Owl.disjointWith) c d ↔
    I.IC c ∧ I.IC d ∧ ∀ x, ¬ (I.InClass x c ∧ I.InClass x d)
  /-- `⟨p₁, p₂⟩ ∈ IEXT(I(owl:equivalentProperty))` iff `p₁, p₂ ∈ IP`, `IEXT(p₁) = IEXT(p₂)`. -/
  equivalentProperty : ∀ p q, I.IEXT (I.IS Owl.equivalentProperty) p q ↔
    I.IP p ∧ I.IP q ∧ ∀ x y, I.IEXT p x y ↔ I.IEXT q x y
  /-- `⟨p₁, p₂⟩ ∈ IEXT(I(owl:propertyDisjointWith))` iff `p₁, p₂ ∈ IP`,
  `IEXT(p₁) ∩ IEXT(p₂) = ∅`. -/
  propertyDisjointWith : ∀ p q, I.IEXT (I.IS Owl.propertyDisjointWith) p q ↔
    I.IP p ∧ I.IP q ∧ ∀ x y, ¬ (I.IEXT p x y ∧ I.IEXT q x y)
  /-- If `s` is a sequence of `c₁, …, cₙ ∈ IR`: `⟨c, s⟩ ∈ IEXT(I(owl:disjointUnionOf))` iff
  `c, c₁, …, cₙ ∈ IC`, `ICEXT(c) = ICEXT(c₁) ∪ … ∪ ICEXT(cₙ)` and the `ICEXT(cⱼ)` are pairwise
  disjoint. -/
  disjointUnionOf : ∀ c l cs, ListOf I l cs →
    (I.IEXT (I.IS Owl.disjointUnionOf) c l ↔
      I.IC c ∧ (∀ d ∈ cs, I.IC d) ∧ (∀ y, I.InClass y c ↔ ∃ d ∈ cs, I.InClass y d) ∧
        cs.Pairwise fun d e => ∀ y, ¬ (I.InClass y d ∧ I.InClass y e))

/-- Table 5.10: n-ary disjointness, each construct in both directions. -/
structure NAry : Prop where
  /-- `z ∈ ICEXT(I(owl:AllDifferent))`, `⟨z, s⟩ ∈ IEXT(I(owl:members))`, `s` a sequence of
  `a₁, …, aₙ ∈ IR`, give `aⱼ ≠ aₖ` for `j ≠ k`. -/
  allDifferentMembers : ∀ z l as, ListOf I l as → ADx I z → I.IEXT (I.IS members) z l → as.Nodup
  /-- If `s` is a sequence of pairwise distinct `a₁, …, aₙ ∈ IR`, some `z ∈ IR` has
  `z ∈ ICEXT(I(owl:AllDifferent))` and `⟨z, s⟩ ∈ IEXT(I(owl:members))`. -/
  allDifferentMembers_ex : ∀ l as, ListOf I l as → as.Nodup →
    ∃ z, I.IR z ∧ ADx I z ∧ I.IEXT (I.IS members) z l
  /-- The same with `owl:distinctMembers`. -/
  allDifferentDistinct : ∀ z l as, ListOf I l as → ADx I z → I.IEXT (I.IS distinctMembers) z l →
    as.Nodup
  /-- The same with `owl:distinctMembers`, the other direction. -/
  allDifferentDistinct_ex : ∀ l as, ListOf I l as → as.Nodup →
    ∃ z, I.IR z ∧ ADx I z ∧ I.IEXT (I.IS distinctMembers) z l
  /-- `z ∈ ICEXT(I(owl:AllDisjointClasses))`, `⟨z, s⟩ ∈ IEXT(I(owl:members))`, `s` a sequence
  of `c₁, …, cₙ ∈ IR`, give `c₁, …, cₙ ∈ IC` and pairwise disjoint extensions. -/
  allDisjointClasses : ∀ z l cs, ListOf I l cs → I.InClass z (I.IS AllDisjointClasses) →
    I.IEXT (I.IS members) z l →
    (∀ c ∈ cs, I.IC c) ∧ cs.Pairwise fun c d => ∀ y, ¬ (I.InClass y c ∧ I.InClass y d)
  /-- If `s` is a sequence of `c₁, …, cₙ ∈ IC` with pairwise disjoint extensions, some `z ∈ IR`
  has `z ∈ ICEXT(I(owl:AllDisjointClasses))` and `⟨z, s⟩ ∈ IEXT(I(owl:members))`. -/
  allDisjointClasses_ex : ∀ l cs, ListOf I l cs → (∀ c ∈ cs, I.IC c) →
    (cs.Pairwise fun c d => ∀ y, ¬ (I.InClass y c ∧ I.InClass y d)) →
    ∃ z, I.IR z ∧ I.InClass z (I.IS AllDisjointClasses) ∧ I.IEXT (I.IS members) z l
  /-- `z ∈ ICEXT(I(owl:AllDisjointProperties))`, `⟨z, s⟩ ∈ IEXT(I(owl:members))`, `s` a
  sequence of `p₁, …, pₙ ∈ IR`, give `p₁, …, pₙ ∈ IP` and pairwise disjoint extensions. -/
  allDisjointProperties : ∀ z l ps, ListOf I l ps → I.InClass z (I.IS AllDisjointProperties) →
    I.IEXT (I.IS members) z l →
    (∀ p ∈ ps, I.IP p) ∧ ps.Pairwise fun p q => ∀ x y, ¬ (I.IEXT p x y ∧ I.IEXT q x y)
  /-- If `s` is a sequence of `p₁, …, pₙ ∈ IP` with pairwise disjoint extensions, some `z ∈ IR`
  has `z ∈ ICEXT(I(owl:AllDisjointProperties))` and `⟨z, s⟩ ∈ IEXT(I(owl:members))`. -/
  allDisjointProperties_ex : ∀ l ps, ListOf I l ps → (∀ p ∈ ps, I.IP p) →
    (ps.Pairwise fun p q => ∀ x y, ¬ (I.IEXT p x y ∧ I.IEXT q x y)) →
    ∃ z, I.IR z ∧ I.InClass z (I.IS AllDisjointProperties) ∧ I.IEXT (I.IS members) z l

/-- Table 5.11: property chains. -/
structure Chains : Prop where
  /-- If `s` is a sequence of `p₁, …, pₙ ∈ IR`, `n ≥ 1`: `⟨p, s⟩ ∈
  IEXT(I(owl:propertyChainAxiom))` iff `p, p₁, …, pₙ ∈ IP` and every chain
  `⟨y₀, y₁⟩ ∈ IEXT(p₁), …, ⟨yₙ₋₁, yₙ⟩ ∈ IEXT(pₙ)` gives `⟨y₀, yₙ⟩ ∈ IEXT(p)`. -/
  propertyChainAxiom : ∀ p l ps, ps ≠ [] → ListOf I l ps →
    (I.IEXT (I.IS Owl.propertyChainAxiom) p l ↔
      I.IP p ∧ (∀ q ∈ ps, I.IP q) ∧ ∀ x y, Chain I ps x y → I.IEXT p x y)

/-- Table 5.12: inverse properties. -/
structure Inverse : Prop where
  /-- `⟨p₁, p₂⟩ ∈ IEXT(I(owl:inverseOf))` iff `p₁, p₂ ∈ IP` and
  `IEXT(p₁) = {⟨x, y⟩ | ⟨y, x⟩ ∈ IEXT(p₂)}`. -/
  inverseOf : ∀ p q, I.IEXT (I.IS Owl.inverseOf) p q ↔
    I.IP p ∧ I.IP q ∧ ∀ x y, I.IEXT p x y ↔ I.IEXT q y x

/-- Table 5.13: property characteristics, every row "iff". -/
structure Characteristics : Prop where
  /-- `p ∈ ICEXT(I(owl:FunctionalProperty))` iff `p ∈ IP` and `p` is functional. -/
  functional : ∀ p, I.InClass p (I.IS FunctionalProperty) ↔
    I.IP p ∧ ∀ x y z, I.IEXT p x y → I.IEXT p x z → y = z
  /-- `p ∈ ICEXT(I(owl:InverseFunctionalProperty))` iff `p ∈ IP` and `p` is inverse-functional. -/
  inverseFunctional : ∀ p, I.InClass p (I.IS InverseFunctionalProperty) ↔
    I.IP p ∧ ∀ x y z, I.IEXT p x z → I.IEXT p y z → x = y
  /-- `p ∈ ICEXT(I(owl:ReflexiveProperty))` iff `p ∈ IP` and `⟨x, x⟩ ∈ IEXT(p)` for every
  `x ∈ IR`. -/
  reflexive : ∀ p, I.InClass p (I.IS ReflexiveProperty) ↔ I.IP p ∧ ∀ x, I.IR x → I.IEXT p x x
  /-- `p ∈ ICEXT(I(owl:IrreflexiveProperty))` iff `p ∈ IP` and `⟨x, x⟩ ∉ IEXT(p)` for every
  `x`. -/
  irreflexive : ∀ p, I.InClass p (I.IS IrreflexiveProperty) ↔ I.IP p ∧ ∀ x, ¬ I.IEXT p x x
  /-- `p ∈ ICEXT(I(owl:SymmetricProperty))` iff `p ∈ IP` and `p` is symmetric. -/
  symmetric : ∀ p, I.InClass p (I.IS SymmetricProperty) ↔
    I.IP p ∧ ∀ x y, I.IEXT p x y → I.IEXT p y x
  /-- `p ∈ ICEXT(I(owl:AsymmetricProperty))` iff `p ∈ IP` and `p` is asymmetric. -/
  asymmetric : ∀ p, I.InClass p (I.IS AsymmetricProperty) ↔
    I.IP p ∧ ∀ x y, I.IEXT p x y → ¬ I.IEXT p y x
  /-- `p ∈ ICEXT(I(owl:TransitiveProperty))` iff `p ∈ IP` and `p` is transitive. -/
  transitive : ∀ p, I.InClass p (I.IS TransitiveProperty) ↔
    I.IP p ∧ ∀ x y z, I.IEXT p x y → I.IEXT p y z → I.IEXT p x z

/-- Table 5.14: keys. -/
structure Keys : Prop where
  /-- If `s` is a sequence of `p₁, …, pₙ ∈ IR`: `⟨c, s⟩ ∈ IEXT(I(owl:hasKey))` iff `c ∈ IC`,
  `p₁, …, pₙ ∈ IP`, and two instances of `c` sharing a value `zₖ` for every `pₖ` are equal. -/
  hasKey : ∀ c l ps, ListOf I l ps →
    (I.IEXT (I.IS Owl.hasKey) c l ↔
      I.IC c ∧ (∀ p ∈ ps, I.IP p) ∧
        ∀ x y, I.InClass x c → I.InClass y c → (∀ p ∈ ps, ∃ z, I.IEXT p x z ∧ I.IEXT p y z) →
          x = y)

/-- Table 5.15: negative property assertions, each form in both directions. -/
structure NPA : Prop where
  /-- `⟨z, a₁⟩ ∈ IEXT(I(owl:sourceIndividual))`, `⟨z, p⟩ ∈ IEXT(I(owl:assertionProperty))`,
  `⟨z, a₂⟩ ∈ IEXT(I(owl:targetIndividual))` give `⟨a₁, a₂⟩ ∉ IEXT(p)`. -/
  individual : ∀ z a p b, I.IEXT (I.IS sourceIndividual) z a → I.IEXT (I.IS assertionProperty) z p →
    I.IEXT (I.IS targetIndividual) z b → ¬ I.IEXT p a b
  /-- If `a₁, a₂ ∈ IR`, `p ∈ IP` and `⟨a₁, a₂⟩ ∉ IEXT(p)`, some `z ∈ IR` is a negative property
  assertion of them. -/
  individual_ex : ∀ a p b, I.IR a → I.IP p → I.IR b → ¬ I.IEXT p a b →
    ∃ z, I.IR z ∧ I.IEXT (I.IS sourceIndividual) z a ∧ I.IEXT (I.IS assertionProperty) z p ∧
      I.IEXT (I.IS targetIndividual) z b
  /-- `⟨z, a⟩ ∈ IEXT(I(owl:sourceIndividual))`, `⟨z, p⟩ ∈ IEXT(I(owl:assertionProperty))`,
  `⟨z, v⟩ ∈ IEXT(I(owl:targetValue))` give `p ∈ IODP` and `⟨a, v⟩ ∉ IEXT(p)`. -/
  value : ∀ z a p v, I.IEXT (I.IS sourceIndividual) z a → I.IEXT (I.IS assertionProperty) z p →
    I.IEXT (I.IS targetValue) z v → IODP I p ∧ ¬ I.IEXT p a v
  /-- If `a ∈ IR`, `p ∈ IODP`, `v ∈ LV` and `⟨a, v⟩ ∉ IEXT(p)`, some `z ∈ IR` is a negative
  property assertion of them. -/
  value_ex : ∀ a p v, I.IR a → IODP I p → LV I v → ¬ I.IEXT p a v →
    ∃ z, I.IR z ∧ I.IEXT (I.IS sourceIndividual) z a ∧ I.IEXT (I.IS assertionProperty) z p ∧
      I.IEXT (I.IS targetValue) z v

/-- Not a row of §5: the canonical literals of `xsd:nonNegativeInteger` and `"true"^^xsd:boolean`
denote pairwise distinct values, apart from the values of the recognized literals. It stands in
for the part of Definition 4.1 that puts these datatypes in the datatype map. -/
structure Numbers : Prop where
  nni_def : ∀ k, ∃ n, I.IL (nni k) = some n
  nni_inj : ∀ k k' n, I.IL (nni k) = some n → I.IL (nni k') = some n → k = k'
  true_def : ∃ t, I.IL boolTrue = some t
  true_ne : ∀ k t n, I.IL boolTrue = some t → I.IL (nni k) = some n → t ≠ n
  apart : ∀ (l : Literal) k n, l.IsRecognized → I.IL l = some n →
    I.IL (nni k) ≠ some n ∧ I.IL boolTrue ≠ some n

end Full

open Full in
-- @tg: implements:: [[openspec:owl-rl#Full OWL conditions]]
/-- The conditions of OWL 2 RDF-Based Semantics §5 (without §5.7), one field per subsection, and
`numbers` for the canonical literals of Definition 4.1. -/
structure OWLCondsFull (I : SimpleInterp) : Prop where
  univ            : Universe I         -- §5.1 (`universe` is a keyword)
  vocabClasses    : VocabClasses I     -- §5.2
  vocabProps      : VocabProps I       -- §5.3
  boolean         : Boolean I          -- §5.4
  enumeration     : Enumeration I      -- §5.5
  restrictions    : Restrictions I     -- §5.6
  rdfsVocab       : RDFSVocab I        -- §5.8
  equivalence     : Equivalence I      -- §5.9
  nary            : NAry I             -- §5.10
  chains          : Chains I           -- §5.11
  inverse         : Inverse I          -- §5.12
  characteristics : Characteristics I  -- §5.13
  keys            : Keys I             -- §5.14
  npa             : NPA I              -- §5.15
  numbers         : Numbers I          -- Definition 4.1, canonical literals only

/-- An interpretation of the full OWL 2 RDF-Based conditions, relative to the datatypes
`DInterp` recognizes and the canonical literals of `numbers`. -/
def _root_.LeanRDF.DInterp.IsOWLFull (I : DInterp) : Prop := I.IsRDFS ∧ OWLCondsFull I.toSimpleInterp

/-- Entailment under the full OWL 2 RDF-Based conditions, relative to the recognized datatypes. -/
def _root_.LeanRDF.Graph.OWLFullEntails (g h : Graph) : Prop :=
  ∀ I : DInterp, I.IsOWLFull → I.Satisfies g → I.Satisfies h

/-! ## Lemmas of the scenarios -/

variable {I : DInterp}

/-- Domains are extensional: a property all of whose subjects are in a class has that domain. -/
theorem _root_.LeanRDF.DInterp.IsOWLFull.domain_of (h : I.IsOWLFull) {p c : I.Dom} (hp : I.IP p) (hc : I.IC c)
    (hs : ∀ x y, I.IEXT p x y → I.InClass x c) : I.IEXT (I.IS rdfs.domain) p c :=
  (h.2.rdfsVocab.domain p c).2 ⟨hp, hc, hs⟩

/-- Exact cardinality: `owl:cardinality n` with `n` the value of `nni k` bounds the count both
ways. -/
theorem _root_.LeanRDF.DInterp.IsOWLFull.cardinality_eq (h : I.IsOWLFull) {r p n x : I.Dom} {k : Nat}
    (hn : I.IL (nni k) = some n) (hc : I.IEXT (I.IS cardinality) r n)
    (ho : I.IEXT (I.IS onProperty) r p) (hx : I.InClass x r) :
    AtMost I.toSimpleInterp p x k ∧ AtLeast I.toSimpleInterp p x k :=
  ((h.2.restrictions.cardinality r k n p hn hc ho x).1 hx).2

/-- The members of a union are classes, with no hypothesis that they are. -/
theorem _root_.LeanRDF.DInterp.IsOWLFull.unionOf_classes (h : I.IsOWLFull) {z l : I.Dom} {cs : List I.Dom}
    (hl : ListOf I.toSimpleInterp l cs) (hu : I.IEXT (I.IS unionOf) z l) :
    I.IC z ∧ ∀ c ∈ cs, I.IC c := by
  obtain ⟨hz, hcs, -⟩ := (h.2.boolean.unionOf z l cs hl).1 hu
  exact ⟨hz, hcs⟩

/-- The canonical literals of distinct numbers denote distinct values. -/
theorem _root_.LeanRDF.DInterp.IsOWLFull.nni_ne (h : I.IsOWLFull) {k k' : Nat} (hk : k ≠ k') :
    ∃ n n', I.IL (nni k) = some n ∧ I.IL (nni k') = some n' ∧ n ≠ n' := by
  obtain ⟨n, hn⟩ := h.2.numbers.nni_def k
  obtain ⟨n', hn'⟩ := h.2.numbers.nni_def k'
  refine ⟨n, n', hn, hn', fun he => hk ?_⟩
  subst he
  exact h.2.numbers.nni_inj k k' n hn hn'

/-- Enumerations are exact. -/
theorem _root_.LeanRDF.DInterp.IsOWLFull.oneOf_iff (h : I.IsOWLFull) {c l : I.Dom} {ys : List I.Dom}
    (hl : ListOf I.toSimpleInterp l ys) (ho : I.IEXT (I.IS oneOf) c l) (y : I.Dom) :
    I.InClass y c ↔ y ∈ ys :=
  ((h.2.enumeration.oneOf c l ys hl).1 ho).2 y

end LeanRDF.Owl
