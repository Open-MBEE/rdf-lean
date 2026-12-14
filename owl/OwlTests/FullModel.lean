import LeanRDFOwl
import Std.Data.String.ToNat

/-!
# The full OWL conditions are not vacuous

One D-interpretation that satisfies `OWLCondsFull` and the RDFS conditions (`fullModel_isOWLFull`).

The carrier has a named element for each class and property the conditions force, plus the values
of strings, language-tagged strings, numbers and `true`, and a triple term `w a p b` for every
triple, which also serves as the witness of negative property assertions. Every other vocabulary
IRI denotes `empty`, the property with no pairs; `rdf:nil` denotes `empty` too, and `rdf:first` is
empty, so the only list is the empty one.

Properties whose extensions only relate named elements (`rdfs:subClassOf`, `rdfs:domain`,
`owl:inverseOf`, …) are Boolean tables over the names. The conditions that quantify over every
property (`rdfs:domain`, `rdfs:range`, `rdfs:subPropertyOf`, `owl:equivalentProperty`,
`owl:propertyDisjointWith`, `owl:inverseOf` and the property characteristics) cover these tables
themselves, so the tables are written out and then checked: an entry that holds by a proof over
the kinds of elements, an entry that fails by a counterexample that `decide` evaluates.
-/

namespace LeanRDF.Owl.Tests.FullModel

open Vocab Semantics Full

/-! ## Names -/

/-- The named elements: seventeen classes, then twenty-three properties. -/
inductive Nm where
  | res | nothing | cls | prop | dtc | lit | strC | langC | dirC | odp
  | funC | ifunC | reflC | irrC | symC | asymC | transC
  | type | empty | sameAs | diff | top | topD | subC | subP | dom | rng | eqC | eqP | disj
  | compl | pdisj | inv | resNil | unionE | maxCard | src | asrt | tgt | tval
  deriving DecidableEq, Repr

def allNm : List Nm :=
  [.res, .nothing, .cls, .prop, .dtc, .lit, .strC, .langC, .dirC, .odp,
   .funC, .ifunC, .reflC, .irrC, .symC, .asymC, .transC,
   .type, .empty, .sameAs, .diff, .top, .topD, .subC, .subP, .dom, .rng, .eqC, .eqP, .disj,
   .compl, .pdisj, .inv, .resNil, .unionE, .maxCard, .src, .asrt, .tgt, .tval]

theorem mem_allNm (n : Nm) : n ∈ allNm := by cases n <;> simp [allNm]

def isClass : Nm → Bool
  | .res | .nothing | .cls | .prop | .dtc | .lit | .strC | .langC | .dirC | .odp
  | .funC | .ifunC | .reflC | .irrC | .symC | .asymC | .transC => true
  | _ => false

def isProp (n : Nm) : Bool := !isClass n

/-! ## Property characteristics, as tables -/

def funB : Nm → Bool
  | .empty | .sameAs | .eqC | .eqP | .compl | .inv | .resNil | .unionE | .maxCard
  | .src | .asrt | .tgt | .tval => true
  | _ => false

def ifunB : Nm → Bool
  | .empty | .sameAs | .eqC | .eqP | .compl | .inv | .resNil | .unionE | .maxCard => true
  | _ => false

def reflB : Nm → Bool
  | .sameAs | .top => true
  | _ => false

def irrB : Nm → Bool
  | .empty | .diff | .dom | .rng | .compl | .resNil | .unionE | .maxCard
  | .src | .asrt | .tgt | .tval => true
  | _ => false

def symB : Nm → Bool
  | .empty | .sameAs | .diff | .top | .eqC | .eqP | .disj | .compl | .pdisj | .inv => true
  | _ => false

def asymB : Nm → Bool
  | .empty | .dom | .rng | .resNil | .unionE | .maxCard | .src | .asrt | .tgt | .tval => true
  | _ => false

def transB : Nm → Bool
  | .empty | .sameAs | .top | .topD | .subC | .subP | .dom | .rng | .eqC | .eqP | .inv
  | .resNil | .unionE | .maxCard | .asrt | .tval => true
  | _ => false

/-- `n ∈ ICEXT(c)` for named `n` and `c`. -/
def memN (n c : Nm) : Bool :=
  match c with
  | .res => true
  | .cls => isClass n
  | .prop => isProp n
  | .dtc => n == .lit || n == .strC || n == .langC || n == .dirC
  | .odp => n == .empty || n == .topD
  | .funC => funB n
  | .ifunC => ifunB n
  | .reflC => reflB n
  | .irrC => irrB n
  | .symC => symB n
  | .asymC => asymB n
  | .transC => transB n
  | _ => false

/-! ## Kinds of elements -/

/-- What class membership sees of an element: its name, or what kind of value it is. -/
inductive K where
  | n (m : Nm)
  | str | lang | dir | val | wit
  deriving DecidableEq, Repr

def allK : List K := allNm.map K.n ++ [.str, .lang, .dir, .val, .wit]

theorem mem_allK (k : K) : k ∈ allK := by
  cases k with
  | n m => simp [allK, mem_allNm]
  | _ => simp [allK]

/-- Class membership by kind. -/
def memK : K → Nm → Bool
  | .n m, c => memN m c
  | .str, c => c == .res || c == .lit || c == .strC
  | .lang, c => c == .res || c == .lit || c == .langC
  | .dir, c => c == .res || c == .lit || c == .dirC
  | .val, c => c == .res || c == .lit
  | .wit, c => c == .res

/-! ## The carrier -/

/-- The elements: names, values of literals, and triple terms. -/
inductive E where
  | nm (n : Nm)
  | str (s : String)
  | lang (s t : String)
  | dir (s t : String) (d : Direction)
  | num (k : Nat)
  | tru
  | w (a p b : E)
  deriving DecidableEq

open Classical in
/-- The kind of an element. A string that is not lexical, and a language tag that is not the
lower case of a tag, give junk values outside the datatype classes. -/
noncomputable def kind : E → K
  | .nm n => .n n
  | .str s => if Xsd.isStringLexical s then .str else .val
  | .lang _ t => if ∃ t' : String, t = t'.toLower then .lang else .val
  | .dir _ t _ => if ∃ t' : String, t = t'.toLower then .dir else .val
  | .num _ => .val
  | .tru => .val
  | .w _ _ _ => .wit

noncomputable def mem (x : E) (c : Nm) : Bool := memK (kind x) c

/-! ## Class tables computed over kinds -/

def clsSub (a b : Nm) : Bool := allK.all fun k => !memK k a || memK k b
def clsDisj (a b : Nm) : Bool := allK.all fun k => !(memK k a && memK k b)
def clsCompl (a b : Nm) : Bool := allK.all fun k => memK k a != memK k b

/-! ## Tables of the properties that relate properties -/

/-- `rdfs:domain`, on a property and a class. -/
def domT (p c : Nm) : Bool :=
  match p with
  | .type | .sameAs | .diff | .top | .topD | .src | .asrt | .tgt | .tval => c == .res
  | .empty => true
  | .subC | .eqC | .disj | .compl | .resNil | .unionE | .maxCard => c == .res || c == .cls
  | .subP | .eqP | .pdisj | .dom | .rng => c == .res || c == .prop
  | .inv => c == .res || c == .prop || c == .symC
  | _ => false

/-- `rdfs:range`, on a property and a class. -/
def rngT (p c : Nm) : Bool :=
  match p with
  | .sameAs | .diff | .top | .src | .tgt => c == .res
  | .type | .subC | .eqC | .disj | .compl | .dom | .rng => c == .res || c == .cls
  | .topD | .maxCard | .tval => c == .res || c == .lit
  | .empty => true
  | .subP | .eqP | .pdisj | .asrt => c == .res || c == .prop
  | .inv => c == .res || c == .prop || c == .symC
  | .resNil | .unionE => memN .empty c
  | _ => false

/-- `rdfs:subPropertyOf`, on properties. -/
def subPT (a b : Nm) : Bool :=
  a == b || a == .empty || b == .top ||
  (b == .subC && a == .eqC) || (b == .disj && a == .compl) ||
  (b == .subP && (a == .eqP || a == .inv)) || (b == .eqP && a == .inv) ||
  (b == .sameAs && (a == .eqC || a == .eqP || a == .inv)) ||
  (b == .diff && irrB a) || (b == .topD && (a == .maxCard || a == .tval)) ||
  (b == .tgt && a == .tval)

/-- The groups of properties that relate named elements: class to class, class to the empty
list, property to class, property to property. -/
def grp : Nm → Nat
  | .subC | .eqC | .disj | .compl => 1
  | .resNil | .unionE => 2
  | .dom | .rng => 3
  | .subP | .eqP | .pdisj | .inv => 4
  | _ => 0

/-- Two non-empty properties with disjoint extensions, one direction. -/
def pdT1 (a b : Nm) : Bool :=
  match a with
  | .type => b == .topD || b == .maxCard || b == .asrt || b == .tval || grp b == 2 || grp b == 4
  | .sameAs => b == .diff || b == .maxCard || b == .src || b == .asrt || b == .tgt || b == .tval ||
      b == .compl || grp b == 2 || grp b == 3
  | .diff => b == .eqC || b == .eqP || b == .inv
  | .topD => b == .asrt || grp b != 0
  | .maxCard => b == .src || b == .asrt || b == .tgt || b == .tval || grp b != 0
  | .src | .tgt => grp b != 0
  | .asrt => b == .tval || grp b != 0
  | .tval => grp b != 0
  | .eqC => b == .compl || (grp b != 0 && grp b != 1)
  | .resNil => b == .unionE || (grp b != 0 && grp b != 2)
  | _ => grp a != 0 && grp b != 0 && grp a != grp b

/-- `owl:propertyDisjointWith`, on properties. -/
def pdT (a b : Nm) : Bool := a == .empty || b == .empty || pdT1 a b || pdT1 b a

/-- The extensions of the properties that relate named elements. -/
def relN (p a b : Nm) : Bool :=
  match p with
  | .subC => isClass a && isClass b && clsSub a b
  | .eqC => isClass a && a == b
  | .disj => isClass a && isClass b && clsDisj a b
  | .compl => isClass a && isClass b && clsCompl a b
  | .unionE => a == .nothing && b == .empty
  | .resNil => a == .res && b == .empty
  | .dom => isProp a && isClass b && domT a b
  | .rng => isProp a && isClass b && rngT a b
  | .subP => isProp a && isProp b && subPT a b
  | .eqP => isProp a && a == b
  | .pdisj => isProp a && isProp b && pdT a b
  | .inv => isProp a && a == b && symB a
  | _ => false

/-! ## Extensions -/

/-- A table on names, read on elements. -/
def relE (p : Nm) : E → E → Bool
  | .nm a, .nm b => relN p a b
  | _, _ => false

/-- The extension of `p`, except the negative property assertion part. -/
noncomputable def baseB (p : Nm) (x y : E) : Bool :=
  match p with
  | .type => match y with
    | .nm c => mem x c
    | _ => false
  | .sameAs => x == y
  | .diff => x != y
  | .top => true
  | .topD => mem y .lit
  | .maxCard => x == .nm .res && y == .num 1
  | p => relE p x y

/-- The negative property assertion part, on the witness `w a q b`; `rec m` is `⟨a, b⟩ ∈ IEXT(m)`. -/
noncomputable def npaB (rec : Nm → Bool) (p : Nm) (a q b y : E) : Bool :=
  match p, q with
  | .src, .nm m => y == a && isProp m && !rec m
  | .asrt, .nm m => y == .nm m && isProp m && !rec m
  | .tgt, .nm m => y == b && isProp m && !rec m
  | .tval, .nm .empty => y == b && mem b .lit
  | _, _ => false

noncomputable def extB : E → Nm → E → Bool
  | .w a q b, p, y => baseB p (.w a q b) y || npaB (fun m => extB a m b) p a q b y
  | x, p, y => baseB p x y

/-- The negative property assertion part of `extB`. -/
noncomputable def wPart (p : Nm) : E → E → Bool
  | .w a q b, y => npaB (fun m => extB a m b) p a q b y
  | _, _ => false

theorem extB_eq (x : E) (p : Nm) (y : E) : extB x p y = (baseB p x y || wPart p x y) := by
  cases x <;> simp [extB, wPart]

theorem npaB_other {rec : Nm → Bool} {p : Nm} (h : p ≠ .src ∧ p ≠ .asrt ∧ p ≠ .tgt ∧ p ≠ .tval)
    (a q b y : E) : npaB rec p a q b y = false := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold npaB; split <;> simp_all

theorem wPart_other {p : Nm} (h : p ≠ .src ∧ p ≠ .asrt ∧ p ≠ .tgt ∧ p ≠ .tval) (x y : E) :
    wPart p x y = false := by
  cases x <;> simp [wPart, npaB_other h]

theorem relE_iff (p : Nm) (x y : E) :
    relE p x y = true ↔ ∃ a b, x = .nm a ∧ y = .nm b ∧ relN p a b = true := by
  cases x <;> cases y <;> simp [relE]

/-! ## The interpretation -/

def exC : IRI := ⟨"http://example.org/C"⟩
def exA : IRI := ⟨"http://example.org/a"⟩
def exB : IRI := ⟨"http://example.org/b"⟩
def exP : IRI := ⟨"http://example.org/p"⟩

/-- The IRIs that do not denote `empty`. -/
def table : List (IRI × Nm) :=
  [ (rdf.type, .type), (rdf.Property, .prop), (rdf.List, .odp), (rdf.Statement, .res),
    (rdf.langString, .langC), (rdf.dirLangString, .dirC), (rdf.Alt, .res), (rdf.Bag, .res),
    (rdf.Seq, .res),
    (rdfs.Resource, .res), (rdfs.Class, .cls), (rdfs.Literal, .lit), (rdfs.Datatype, .dtc),
    (rdfs.subClassOf, .subC), (rdfs.subPropertyOf, .subP), (rdfs.domain, .dom),
    (rdfs.range, .rng), (rdfs.member, .top), (rdfs.Container, .res),
    (rdfs.ContainerMembershipProperty, .odp), (rdfs.Proposition, .res),
    (xsd.string, .strC), (nonNegativeInteger, .lit), (boolean, .lit),
    (Thing, .res), (Nothing, .nothing), («Class», .cls), (Restriction, .cls),
    (ObjectProperty, .prop), (DatatypeProperty, .odp), (AnnotationProperty, .odp),
    (OntologyProperty, .odp), (Ontology, .res), (DataRange, .dtc), (DeprecatedClass, .nothing),
    (DeprecatedProperty, .nothing), (AllDifferent, .res), (AllDisjointClasses, .res),
    (AllDisjointProperties, .res), (Annotation, .res), (Axiom, .res), (NamedIndividual, .res),
    (NegativePropertyAssertion, .res), (FunctionalProperty, .funC),
    (InverseFunctionalProperty, .ifunC), (ReflexiveProperty, .reflC),
    (IrreflexiveProperty, .irrC), (SymmetricProperty, .symC), (AsymmetricProperty, .asymC),
    (TransitiveProperty, .transC),
    (Owl.sameAs, .sameAs), (differentFrom, .diff), (topObjectProperty, .top),
    (topDataProperty, .topD), (equivalentClass, .eqC), (equivalentProperty, .eqP),
    (disjointWith, .disj), (complementOf, .compl), (propertyDisjointWith, .pdisj),
    (inverseOf, .inv), (intersectionOf, .resNil), (members, .resNil),
    (distinctMembers, .resNil), (onProperty, .resNil), (unionOf, .unionE), (oneOf, .unionE),
    (disjointUnionOf, .unionE), (hasKey, .unionE), (maxCardinality, .maxCard),
    (sourceIndividual, .src), (assertionProperty, .asrt), (targetIndividual, .tgt),
    (targetValue, .tval), (exC, .res), (exB, .res) ]

/-- The denotation of IRIs. The container membership properties `rdf:_n`, the only IRIs here
with `_` right after the `rdf:` namespace, denote `empty`. -/
def IS (i : IRI) : E :=
  if i.val.toList[43]? = some '_' then .nm .empty else .nm ((table.lookup i).getD .empty)

def nniVal (s : String) : Option E :=
  match s.toNat? with
  | some k => if toString k = s then some (.num k) else none
  | none => none

def strVal (s : String) : Option E := if Xsd.isStringLexical s then some (.str s) else none

theorem strVal_inj (s s' : String) (v : E) (h : strVal s = some v) (h' : strVal s' = some v) :
    s = s' := by
  unfold strVal at h h'
  split at h <;> split at h' <;> simp at h h'
  subst h; injection h'.symm

theorem strVal_lex (s : String) (h : Xsd.isStringLexical s = false) : strVal s = none := by
  simp [strVal, h]

theorem strVal_lex_some (s : String) (h : Xsd.isStringLexical s = true) : (strVal s).isSome := by
  simp [strVal, h]

def IL : Literal → Option E
  | .typed s dt =>
    if dt = xsd.string then strVal s
    else if dt = nonNegativeInteger then nniVal s
    else if dt = boolean then (if s = "true" then some .tru else none)
    else none
  | .lang s t => some (.lang s t.toLower)
  | .dirLang s t d => some (.dir s t.toLower d)

def IP : E → Prop
  | .nm n => isProp n = true
  | _ => False

noncomputable def IEXT : E → E → E → Prop
  | .nm n, x, y => extB x n y = true
  | _, _, _ => False

theorem extB_class {n : Nm} (h : isClass n = true) (x y : E) : extB x n y = false := by
  have hw : wPart n x y = false := wPart_other (by cases n <;> simp_all [isClass]) x y
  have hb : baseB n x y = relE n x y := by cases n <;> simp_all [isClass, baseB]
  have hr : relE n x y = false := by
    cases x <;> cases y <;> simp [relE] <;> cases n <;> simp_all [isClass, relN]
  rw [extB_eq, hw, hb, hr]; rfl

theorem IEXT_wt (p x y : E) (h : IEXT p x y) : IP p ∧ True ∧ True := by
  cases p with
  | nm n =>
    refine ⟨?_, trivial, trivial⟩
    cases hn : isClass n
    · simp [IP, isProp, hn]
    · simp [IEXT, extB_class hn] at h
  | _ => exact absurd h id

noncomputable abbrev S : SimpleInterp where
  Dom := E
  IR := fun _ => True
  IP := IP
  IEXT := IEXT
  IS := IS
  IL := IL
  IR_nonempty := ⟨.tru, trivial⟩
  IEXT_wt := IEXT_wt
  IS_wt := fun _ => Or.inl trivial
  IL_wt := fun _ _ _ => trivial
  IT := E.w
  IT_wt := fun _ _ _ _ _ _ => trivial
  IT_inj := fun _ _ _ _ _ _ _ _ _ _ _ _ h => by injection h with h1 h2 h3; exact ⟨h1, h2, h3⟩

/-- The model. -/
-- @tg: implements:: [[openspec:owl-rl#Full OWL non-vacuity]]
noncomputable def fullModel : DInterp where
  toSimpleInterp := S
  langVal := E.lang
  langVal_inj := fun _ _ _ _ h => by injection h with h1 h2; exact ⟨h1, h2⟩
  IL_lang := fun _ _ => rfl
  dirLangVal := E.dir
  dirLangVal_inj := fun _ _ _ _ _ _ h => by injection h with h1 h2 h3; exact ⟨h1, h2, h3⟩
  IL_dirLang := fun _ _ _ => rfl
  strVal := strVal
  strVal_inj := strVal_inj
  IL_str := fun s => by simp [S, IL]
  strVal_lex := strVal_lex
  strVal_lex_some := strVal_lex_some

@[simp] theorem IS_rdf_type : IS rdf.type = .nm .type := by decide
theorem IS_member (n : Nat) : IS (rdf.member n) = .nm .empty := by
  simp [IS, rdf.member, rdf.mk, rdfNS]

/-! ## The denotation of the vocabulary -/

@[simp] theorem IS_rdf_Property : IS rdf.Property = .nm .prop := by decide
@[simp] theorem IS_rdf_List : IS rdf.List = .nm .odp := by decide
@[simp] theorem IS_rdf_Statement : IS rdf.Statement = .nm .res := by decide
@[simp] theorem IS_rdf_langString : IS rdf.langString = .nm .langC := by decide
@[simp] theorem IS_rdf_dirLangString : IS rdf.dirLangString = .nm .dirC := by decide
@[simp] theorem IS_rdf_Alt : IS rdf.Alt = .nm .res := by decide
@[simp] theorem IS_rdf_Bag : IS rdf.Bag = .nm .res := by decide
@[simp] theorem IS_rdf_Seq : IS rdf.Seq = .nm .res := by decide
@[simp] theorem IS_rdfs_Resource : IS rdfs.Resource = .nm .res := by decide
@[simp] theorem IS_rdfs_Class : IS rdfs.Class = .nm .cls := by decide
@[simp] theorem IS_rdfs_Literal : IS rdfs.Literal = .nm .lit := by decide
@[simp] theorem IS_rdfs_Datatype : IS rdfs.Datatype = .nm .dtc := by decide
@[simp] theorem IS_rdfs_subClassOf : IS rdfs.subClassOf = .nm .subC := by decide
@[simp] theorem IS_rdfs_subPropertyOf : IS rdfs.subPropertyOf = .nm .subP := by decide
@[simp] theorem IS_rdfs_domain : IS rdfs.domain = .nm .dom := by decide
@[simp] theorem IS_rdfs_range : IS rdfs.range = .nm .rng := by decide
@[simp] theorem IS_rdfs_member : IS rdfs.member = .nm .top := by decide
@[simp] theorem IS_rdfs_Container : IS rdfs.Container = .nm .res := by decide
@[simp] theorem IS_rdfs_ContainerMembershipProperty : IS rdfs.ContainerMembershipProperty = .nm .odp := by decide
@[simp] theorem IS_rdfs_Proposition : IS rdfs.Proposition = .nm .res := by decide
@[simp] theorem IS_xsd_string : IS xsd.string = .nm .strC := by decide
@[simp] theorem IS_nonNegativeInteger : IS nonNegativeInteger = .nm .lit := by decide
@[simp] theorem IS_boolean : IS boolean = .nm .lit := by decide
@[simp] theorem IS_Thing : IS Thing = .nm .res := by decide
@[simp] theorem IS_Nothing : IS Nothing = .nm .nothing := by decide
@[simp] theorem IS_Class : IS «Class» = .nm .cls := by decide
@[simp] theorem IS_Restriction : IS Restriction = .nm .cls := by decide
@[simp] theorem IS_ObjectProperty : IS ObjectProperty = .nm .prop := by decide
@[simp] theorem IS_DatatypeProperty : IS DatatypeProperty = .nm .odp := by decide
@[simp] theorem IS_AnnotationProperty : IS AnnotationProperty = .nm .odp := by decide
@[simp] theorem IS_OntologyProperty : IS OntologyProperty = .nm .odp := by decide
@[simp] theorem IS_Ontology : IS Ontology = .nm .res := by decide
@[simp] theorem IS_DataRange : IS DataRange = .nm .dtc := by decide
@[simp] theorem IS_DeprecatedClass : IS DeprecatedClass = .nm .nothing := by decide
@[simp] theorem IS_DeprecatedProperty : IS DeprecatedProperty = .nm .nothing := by decide
@[simp] theorem IS_AllDifferent : IS AllDifferent = .nm .res := by decide
@[simp] theorem IS_AllDisjointClasses : IS AllDisjointClasses = .nm .res := by decide
@[simp] theorem IS_AllDisjointProperties : IS AllDisjointProperties = .nm .res := by decide
@[simp] theorem IS_Annotation : IS Annotation = .nm .res := by decide
@[simp] theorem IS_Axiom : IS Axiom = .nm .res := by decide
@[simp] theorem IS_NamedIndividual : IS NamedIndividual = .nm .res := by decide
@[simp] theorem IS_NegativePropertyAssertion : IS NegativePropertyAssertion = .nm .res := by decide
@[simp] theorem IS_FunctionalProperty : IS FunctionalProperty = .nm .funC := by decide
@[simp] theorem IS_InverseFunctionalProperty : IS InverseFunctionalProperty = .nm .ifunC := by decide
@[simp] theorem IS_ReflexiveProperty : IS ReflexiveProperty = .nm .reflC := by decide
@[simp] theorem IS_IrreflexiveProperty : IS IrreflexiveProperty = .nm .irrC := by decide
@[simp] theorem IS_SymmetricProperty : IS SymmetricProperty = .nm .symC := by decide
@[simp] theorem IS_AsymmetricProperty : IS AsymmetricProperty = .nm .asymC := by decide
@[simp] theorem IS_TransitiveProperty : IS TransitiveProperty = .nm .transC := by decide
@[simp] theorem IS_Owl_sameAs : IS Owl.sameAs = .nm .sameAs := by decide
@[simp] theorem IS_differentFrom : IS differentFrom = .nm .diff := by decide
@[simp] theorem IS_topObjectProperty : IS topObjectProperty = .nm .top := by decide
@[simp] theorem IS_topDataProperty : IS topDataProperty = .nm .topD := by decide
@[simp] theorem IS_equivalentClass : IS equivalentClass = .nm .eqC := by decide
@[simp] theorem IS_equivalentProperty : IS equivalentProperty = .nm .eqP := by decide
@[simp] theorem IS_disjointWith : IS disjointWith = .nm .disj := by decide
@[simp] theorem IS_complementOf : IS complementOf = .nm .compl := by decide
@[simp] theorem IS_propertyDisjointWith : IS propertyDisjointWith = .nm .pdisj := by decide
@[simp] theorem IS_inverseOf : IS inverseOf = .nm .inv := by decide
@[simp] theorem IS_intersectionOf : IS intersectionOf = .nm .resNil := by decide
@[simp] theorem IS_members : IS members = .nm .resNil := by decide
@[simp] theorem IS_distinctMembers : IS distinctMembers = .nm .resNil := by decide
@[simp] theorem IS_onProperty : IS onProperty = .nm .resNil := by decide
@[simp] theorem IS_unionOf : IS unionOf = .nm .unionE := by decide
@[simp] theorem IS_oneOf : IS oneOf = .nm .unionE := by decide
@[simp] theorem IS_disjointUnionOf : IS disjointUnionOf = .nm .unionE := by decide
@[simp] theorem IS_hasKey : IS hasKey = .nm .unionE := by decide
@[simp] theorem IS_maxCardinality : IS maxCardinality = .nm .maxCard := by decide
@[simp] theorem IS_sourceIndividual : IS sourceIndividual = .nm .src := by decide
@[simp] theorem IS_assertionProperty : IS assertionProperty = .nm .asrt := by decide
@[simp] theorem IS_targetIndividual : IS targetIndividual = .nm .tgt := by decide
@[simp] theorem IS_targetValue : IS targetValue = .nm .tval := by decide
@[simp] theorem IS_exC : IS exC = .nm .res := by decide
@[simp] theorem IS_exB : IS exB = .nm .res := by decide
@[simp] theorem IS_allValuesFrom : IS allValuesFrom = .nm .empty := by decide
@[simp] theorem IS_annotatedProperty : IS annotatedProperty = .nm .empty := by decide
@[simp] theorem IS_annotatedSource : IS annotatedSource = .nm .empty := by decide
@[simp] theorem IS_annotatedTarget : IS annotatedTarget = .nm .empty := by decide
@[simp] theorem IS_backwardCompatibleWith : IS backwardCompatibleWith = .nm .empty := by decide
@[simp] theorem IS_bottomDataProperty : IS bottomDataProperty = .nm .empty := by decide
@[simp] theorem IS_bottomObjectProperty : IS bottomObjectProperty = .nm .empty := by decide
@[simp] theorem IS_cardinality : IS cardinality = .nm .empty := by decide
@[simp] theorem IS_rdfs_comment : IS rdfs.comment = .nm .empty := by decide
@[simp] theorem IS_datatypeComplementOf : IS datatypeComplementOf = .nm .empty := by decide
@[simp] theorem IS_deprecated : IS deprecated = .nm .empty := by decide
@[simp] theorem IS_hasSelf : IS hasSelf = .nm .empty := by decide
@[simp] theorem IS_Owl_hasValue : IS Owl.hasValue = .nm .empty := by decide
@[simp] theorem IS_imports : IS imports = .nm .empty := by decide
@[simp] theorem IS_incompatibleWith : IS incompatibleWith = .nm .empty := by decide
@[simp] theorem IS_rdfs_isDefinedBy : IS rdfs.isDefinedBy = .nm .empty := by decide
@[simp] theorem IS_rdfs_label : IS rdfs.label = .nm .empty := by decide
@[simp] theorem IS_minCardinality : IS minCardinality = .nm .empty := by decide
@[simp] theorem IS_maxQualifiedCardinality : IS maxQualifiedCardinality = .nm .empty := by decide
@[simp] theorem IS_minQualifiedCardinality : IS minQualifiedCardinality = .nm .empty := by decide
@[simp] theorem IS_onClass : IS onClass = .nm .empty := by decide
@[simp] theorem IS_onDataRange : IS onDataRange = .nm .empty := by decide
@[simp] theorem IS_onDatatype : IS onDatatype = .nm .empty := by decide
@[simp] theorem IS_onProperties : IS onProperties = .nm .empty := by decide
@[simp] theorem IS_priorVersion : IS priorVersion = .nm .empty := by decide
@[simp] theorem IS_propertyChainAxiom : IS propertyChainAxiom = .nm .empty := by decide
@[simp] theorem IS_qualifiedCardinality : IS qualifiedCardinality = .nm .empty := by decide
@[simp] theorem IS_rdfs_seeAlso : IS rdfs.seeAlso = .nm .empty := by decide
@[simp] theorem IS_someValuesFrom : IS someValuesFrom = .nm .empty := by decide
@[simp] theorem IS_versionInfo : IS versionInfo = .nm .empty := by decide
@[simp] theorem IS_versionIRI : IS versionIRI = .nm .empty := by decide
@[simp] theorem IS_withRestrictions : IS withRestrictions = .nm .empty := by decide
@[simp] theorem IS_rdf_nil : IS rdf.nil = .nm .empty := by decide
@[simp] theorem IS_rdf_first : IS rdf.first = .nm .empty := by decide
@[simp] theorem IS_rdf_rest : IS rdf.rest = .nm .empty := by decide
@[simp] theorem IS_rdf_subject : IS rdf.subject = .nm .empty := by decide
@[simp] theorem IS_rdf_predicate : IS rdf.predicate = .nm .empty := by decide
@[simp] theorem IS_rdf_object : IS rdf.object = .nm .empty := by decide
@[simp] theorem IS_rdf_value : IS rdf.value = .nm .empty := by decide
@[simp] theorem IS_rdf_reifies : IS rdf.reifies = .nm .empty := by decide
@[simp] theorem IS_exA : IS exA = .nm .empty := by decide
@[simp] theorem IS_exP : IS exP = .nm .empty := by decide

/-! ## Kinds -/

theorem kind_rep (k : K) : ∃ x, kind x = k := by
  cases k with
  | n m => exact ⟨.nm m, rfl⟩
  | str => exact ⟨.str "", by simp [kind, Xsd.isStringLexical]⟩
  | lang => exact ⟨.lang "" ("".toLower), by simp [kind]; exact ⟨"", rfl⟩⟩
  | dir => exact ⟨.dir "" ("".toLower) .ltr, by simp [kind]; exact ⟨"", rfl⟩⟩
  | val => exact ⟨.tru, rfl⟩
  | wit => exact ⟨.w .tru .tru .tru, rfl⟩

theorem kind_n {x : E} {m : Nm} : kind x = .n m ↔ x = .nm m := by
  cases x <;> simp [kind] <;> split <;> simp

/-- A statement about class membership holds for every element iff it holds for every kind. -/
theorem all_mem (P : K → Bool) : (∀ x, P (kind x) = true) ↔ allK.all P = true := by
  simp only [List.all_eq_true]
  constructor
  · intro h k _; obtain ⟨x, rfl⟩ := kind_rep k; exact h x
  · intro h x; exact h _ (mem_allK _)

/-- Split on the kind of `x`; a name kind gives `x` itself. -/
theorem kind_split {P : E → K → Prop} (x : E) (hn : ∀ m, P (.nm m) (.n m))
    (ho : ∀ k, (∀ m, k ≠ .n m) → (∀ m, x ≠ .nm m) → P x k) : P x (kind x) := by
  rcases h : kind x with m | _ | _ | _ | _ | _
  · rw [kind_n] at h; subst h; exact hn m
  all_goals exact ho _ (by simp) (fun m hm => by subst hm; simp [kind] at h)

theorem mem_nm (n c : Nm) : mem (.nm n) c = memN n c := rfl

/-! ## Membership -/

theorem extB_type (x y : E) : extB x .type y = true ↔ ∃ c, y = .nm c ∧ mem x c = true := by
  rw [extB_eq, wPart_other (by decide)]
  cases y <;> simp [baseB]

theorem inClass (x : E) (c : E) : fullModel.InClass x c ↔ ∃ n, c = .nm n ∧ mem x n = true := by
  show extB x .type c = true ↔ _
  exact extB_type x c

theorem inClass_nm (x : E) (n : Nm) : fullModel.InClass x (.nm n) ↔ mem x n = true := by
  rw [inClass]; simp

theorem IC_iff (x : E) : fullModel.IC x ↔ ∃ n, x = .nm n ∧ isClass n = true := by
  show fullModel.InClass x (IS rdfs.Class) ↔ _
  rw [IS_rdfs_Class, inClass_nm]
  refine kind_split (P := fun x k => memK k .cls = true ↔ ∃ n, x = .nm n ∧ isClass n = true) x
    (fun m => by simp [memK, memN]) (fun k hk hx => ?_)
  cases k <;> simp_all [memK]

theorem IP_iff (x : E) : fullModel.IP x ↔ ∃ n, x = .nm n ∧ isProp n = true := by
  cases x <;> simp [fullModel, S, IP]

theorem mem_prop (x : E) : mem x .prop = true ↔ fullModel.IP x := by
  rw [IP_iff]
  refine kind_split (P := fun x k => memK k .prop = true ↔ ∃ n, x = .nm n ∧ isProp n = true) x
    (fun m => by simp [memK, memN]) (fun k hk hx => ?_)
  cases k <;> simp_all [memK]

theorem mem_res (x : E) : mem x .res = true := by
  unfold mem; generalize kind x = k; cases k <;> simp [memK, memN]

/-! ## The shape of each extension -/

theorem relE_false {p : Nm} (h : grp p = 0) (x y : E) : relE p x y = false := by
  cases x <;> cases y <;> simp [relE] <;> cases p <;> simp_all [grp, relN]

theorem ext_rel {p : Nm} (h : grp p ≠ 0) (x y : E) : extB x p y = relE p x y := by
  rw [extB_eq, wPart_other (by cases p <;> simp_all [grp])]
  cases p <;> simp_all [grp, baseB]

theorem ext_empty (x y : E) : extB x .empty y = false := by
  rw [extB_eq, wPart_other (by decide)]; simp [baseB, relE_false (p := .empty) rfl]

theorem ext_sameAs (x y : E) : extB x .sameAs y = true ↔ x = y := by
  rw [extB_eq, wPart_other (by decide)]; simp [baseB]

theorem ext_diff (x y : E) : extB x .diff y = true ↔ x ≠ y := by
  rw [extB_eq, wPart_other (by decide)]; simp [baseB]

theorem ext_top (x y : E) : extB x .top y = true := by
  rw [extB_eq, wPart_other (by decide)]; simp [baseB]

theorem ext_topD (x y : E) : extB x .topD y = true ↔ mem y .lit = true := by
  rw [extB_eq, wPart_other (by decide)]; simp [baseB]

theorem ext_maxCard (x y : E) : extB x .maxCard y = true ↔ x = .nm .res ∧ y = .num 1 := by
  rw [extB_eq, wPart_other (by decide)]; simp [baseB]

theorem ext_src (x y : E) : extB x .src y = true ↔
    ∃ a m b, x = .w a (.nm m) b ∧ y = a ∧ isProp m = true ∧ extB a m b = false := by
  rw [extB_eq]; simp only [baseB, relE_false (p := .src) rfl, Bool.false_or]
  cases x with
  | w a q b => cases q <;> simp [wPart, npaB] <;> grind
  | _ => simp [wPart]

theorem ext_asrt (x y : E) : extB x .asrt y = true ↔
    ∃ a m b, x = .w a (.nm m) b ∧ y = .nm m ∧ isProp m = true ∧ extB a m b = false := by
  rw [extB_eq]; simp only [baseB, relE_false (p := .asrt) rfl, Bool.false_or]
  cases x with
  | w a q b => cases q <;> simp [wPart, npaB] <;> grind
  | _ => simp [wPart]

theorem ext_tgt (x y : E) : extB x .tgt y = true ↔
    ∃ a m b, x = .w a (.nm m) b ∧ y = b ∧ isProp m = true ∧ extB a m b = false := by
  rw [extB_eq]; simp only [baseB, relE_false (p := .tgt) rfl, Bool.false_or]
  cases x with
  | w a q b => cases q <;> simp [wPart, npaB] <;> grind
  | _ => simp [wPart]

theorem ext_tval (x y : E) : extB x .tval y = true ↔
    ∃ a b, x = .w a (.nm .empty) b ∧ y = b ∧ mem b .lit = true := by
  rw [extB_eq]; simp only [baseB, relE_false (p := .tval) rfl, Bool.false_or]
  cases x with
  | w a q b =>
    cases q with
    | nm m => cases m <;> simp [wPart, npaB] <;> grind
    | _ => simp [wPart, npaB]
  | _ => simp [wPart]

/-! ## Over-approximations: kinds of subjects and objects -/

def isClassK : K → Bool | .n m => isClass m | _ => false
def isPropK : K → Bool | .n m => isProp m | _ => false

/-- Kinds that may be a subject of `p`. -/
def subjR (p : Nm) (k : K) : Bool :=
  match p with
  | .type | .sameAs | .diff | .top | .topD => true
  | .src | .asrt | .tgt | .tval => k == .wit
  | .maxCard => k == .n .res
  | p => match k with
    | .n a => allNm.any (relN p a ·)
    | _ => false

/-- Kinds that may be an object of `p`. -/
def objR (p : Nm) (k : K) : Bool :=
  match p with
  | .sameAs | .diff | .top | .src | .tgt => true
  | .type => isClassK k
  | .topD | .maxCard | .tval => memK k .lit
  | .asrt => isPropK k
  | p => match k with
    | .n b => allNm.any (relN p · b)
    | _ => false

theorem memK_class {k : K} {c : Nm} (h : memK k c = true) : isClass c = true := by
  have : allK.all (fun k => allNm.all fun c => !memK k c || isClass c) = true := by decide
  simp only [List.all_eq_true] at this
  simpa [h] using this k (mem_allK k) c (mem_allNm c)

theorem any_nm {f : Nm → Bool} {a : Nm} (h : f a = true) : allNm.any f = true :=
  List.any_eq_true.2 ⟨a, mem_allNm a, h⟩

theorem grp_cases (p : Nm) : grp p ≠ 0 ∨ p = .type ∨ p = .empty ∨ p = .sameAs ∨ p = .diff ∨
    p = .top ∨ p = .topD ∨ p = .maxCard ∨ p = .src ∨ p = .asrt ∨ p = .tgt ∨ p = .tval ∨
    isClass p = true := by
  cases p <;> simp [grp, isClass]

theorem over {x y : E} {p : Nm} (h : extB x p y = true) :
    subjR p (kind x) = true ∧ objR p (kind y) = true := by
  rcases grp_cases p with hp | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hc
  · rw [ext_rel hp, relE_iff] at h
    obtain ⟨a, b, rfl, rfl, hr⟩ := h
    have h1 : subjR p (.n a) = allNm.any (relN p a ·) := by
      cases p <;> simp_all [grp, subjR]
    have h2 : objR p (.n b) = allNm.any (relN p · b) := by
      cases p <;> simp_all [grp, objR]
    exact ⟨by rw [kind, h1]; exact any_nm hr, by rw [kind, h2]; exact any_nm hr⟩
  · obtain ⟨c, rfl, hc⟩ := (extB_type x y).1 h
    exact ⟨rfl, memK_class hc⟩
  · simp [ext_empty] at h
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, (ext_topD x y).1 h⟩
  · obtain ⟨rfl, rfl⟩ := (ext_maxCard x y).1 h; exact ⟨rfl, rfl⟩
  · obtain ⟨a, m, b, rfl, rfl, -⟩ := (ext_src x y).1 h; exact ⟨rfl, rfl⟩
  · obtain ⟨a, m, b, rfl, rfl, hm, -⟩ := (ext_asrt x y).1 h; exact ⟨rfl, hm⟩
  · obtain ⟨a, m, b, rfl, rfl, -⟩ := (ext_tgt x y).1 h; exact ⟨rfl, rfl⟩
  · obtain ⟨a, b, rfl, rfl, hb⟩ := (ext_tval x y).1 h; exact ⟨rfl, hb⟩
  · simp [extB_class hc] at h

/-! ## Probes -/

def wt : E := .w (.nm .res) (.nm .empty) (.nm .res)

/-- Pairs at which `decide` evaluates the extensions, for the entries of the tables that fail. -/
def probes : List (E × E) :=
  [ (.nm .type, .nm .res), (wt, .nm .res), (wt, wt), (.nm .res, wt), (wt, .num 1),
    (.w wt (.nm .empty) wt, wt), (.w (.nm .res) (.nm .empty) (.num 1), .num 1),
    (.nm .res, .num 1), (.w (.nm .res) (.nm .type) (.nm .empty), .nm .type),
    (.nm .nothing, .nm .res), (.nm .res, .nm .res), (.nm .type, .nm .type),
    (.nm .type, .nm .empty), (.nm .empty, .nm .type), (.nm .empty, .nm .empty),
    (.nm .res, .nm .empty), (.nm .nothing, .nm .empty), (.nm .sameAs, .nm .sameAs),
    (.nm .diff, .nm .diff) ]

/-! ## `rdfs:domain` and `rdfs:range` -/

theorem dom_sound {p c : Nm} (hp : isProp p = true) (hc : isClass c = true)
    (hd : domT p c = true) {x y : E} (h : extB x p y = true) : mem x c = true := by
  have : allNm.all (fun p => allNm.all fun c =>
      !(isProp p && isClass c && domT p c) || allK.all fun k => !subjR p k || memK k c) = true := by
    decide
  simp only [List.all_eq_true] at this
  have := this p (mem_allNm p) c (mem_allNm c)
  simp only [hp, hc, hd, Bool.and_self, Bool.not_true, Bool.false_or, List.all_eq_true] at this
  show memK (kind x) c = true
  simpa [(over h).1] using this (kind x) (mem_allK _)

theorem rng_sound {p c : Nm} (hp : isProp p = true) (hc : isClass c = true)
    (hd : rngT p c = true) {x y : E} (h : extB x p y = true) : mem y c = true := by
  have : allNm.all (fun p => allNm.all fun c =>
      !(isProp p && isClass c && rngT p c) || allK.all fun k => !objR p k || memK k c) = true := by
    decide
  simp only [List.all_eq_true] at this
  have := this p (mem_allNm p) c (mem_allNm c)
  simp only [hp, hc, hd, Bool.and_self, Bool.not_true, Bool.false_or, List.all_eq_true] at this
  show memK (kind y) c = true
  simpa [(over h).2] using this (kind y) (mem_allK _)

theorem dom_complete {p c : Nm} (hp : isProp p = true) (hc : isClass c = true)
    (h : ∀ x y, extB x p y = true → mem x c = true) : domT p c = true := by
  have : allNm.all (fun p => allNm.all fun c =>
      !(isProp p && isClass c && !domT p c) ||
        probes.any fun q => extB q.1 p q.2 && !mem q.1 c) = true := by
    decide
  simp only [List.all_eq_true] at this
  have := this p (mem_allNm p) c (mem_allNm c)
  cases hd : domT p c
  · simp only [hp, hc, hd, Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or,
      List.any_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not] at this
    obtain ⟨q, -, h1, h2⟩ := this
    simp [h q.1 q.2 h1] at h2
  · rfl

theorem rng_complete {p c : Nm} (hp : isProp p = true) (hc : isClass c = true)
    (h : ∀ x y, extB x p y = true → mem y c = true) : rngT p c = true := by
  have : allNm.all (fun p => allNm.all fun c =>
      !(isProp p && isClass c && !rngT p c) ||
        probes.any fun q => extB q.1 p q.2 && !mem q.2 c) = true := by
    decide
  simp only [List.all_eq_true] at this
  have := this p (mem_allNm p) c (mem_allNm c)
  cases hd : rngT p c
  · simp only [hp, hc, hd, Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or,
      List.any_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not] at this
    obtain ⟨q, -, h1, h2⟩ := this
    simp [h q.1 q.2 h1] at h2
  · rfl

/-! ## Property characteristics -/

def Fn (n : Nm) : Prop := ∀ x y z, extB x n y = true → extB x n z = true → y = z
def IFn (n : Nm) : Prop := ∀ x y z, extB x n z = true → extB y n z = true → x = y
def Rf (n : Nm) : Prop := ∀ x, extB x n x = true
def Ir (n : Nm) : Prop := ∀ x, extB x n x = false
def Sy (n : Nm) : Prop := ∀ x y, extB x n y = true → extB y n x = true
def As (n : Nm) : Prop := ∀ x y, extB x n y = true → extB y n x = false
def Tr (n : Nm) : Prop := ∀ x y z, extB x n y = true → extB y n z = true → extB x n z = true

/-- The characteristics of a table on names, computed. -/
def relFn (p : Nm) : Bool := allNm.all fun a => allNm.all fun b =>
  !relN p a b || allNm.all fun c => !relN p a c || b == c
def relIFn (p : Nm) : Bool := allNm.all fun a => allNm.all fun c =>
  !relN p a c || allNm.all fun b => !relN p b c || a == b
def relIr (p : Nm) : Bool := allNm.all fun a => !relN p a a
def relSy (p : Nm) : Bool := allNm.all fun a => allNm.all fun b => !relN p a b || relN p b a
def relAs (p : Nm) : Bool := allNm.all fun a => allNm.all fun b => !relN p a b || !relN p b a
def relTr (p : Nm) : Bool := allNm.all fun a => allNm.all fun b =>
  !relN p a b || allNm.all fun c => !relN p b c || relN p a c

def relNms : List Nm := [.subC, .eqC, .disj, .compl, .resNil, .unionE, .dom, .rng, .subP, .eqP, .pdisj, .inv]

theorem mem_relNms {p : Nm} (h : grp p ≠ 0) : p ∈ relNms := by cases p <;> simp_all [grp, relNms]

theorem relFlags : relNms.all (fun p => funB p == relFn p && ifunB p == relIFn p &&
    irrB p == relIr p && symB p == relSy p && asymB p == relAs p && transB p == relTr p &&
    !reflB p) = true := by decide +kernel

theorem relFlag {p : Nm} (h : grp p ≠ 0) : funB p = relFn p ∧ ifunB p = relIFn p ∧
    irrB p = relIr p ∧ symB p = relSy p ∧ asymB p = relAs p ∧ transB p = relTr p ∧
    reflB p = false := by
  have := List.all_eq_true.1 relFlags p (mem_relNms h)
  simpa [and_assoc] using this

theorem allNm_iff {P : Nm → Prop} : (∀ a, P a) ↔ ∀ a ∈ allNm, P a :=
  ⟨fun h a _ => h a, fun h a => h a (mem_allNm a)⟩

theorem rel_pair {p : Nm} (h : grp p ≠ 0) {x y : E} (hx : extB x p y = true) :
    ∃ a b, x = .nm a ∧ y = .nm b ∧ relN p a b = true := by
  rw [ext_rel h, relE_iff] at hx; exact hx

theorem rel_nm {p : Nm} (h : grp p ≠ 0) (a b : Nm) : extB (.nm a) p (.nm b) = relN p a b := by
  rw [ext_rel h]; rfl

theorem allNm_all {f : Nm → Bool} : allNm.all f = true ↔ ∀ a, f a = true := by
  simp [List.all_eq_true, mem_allNm]

theorem rel_forall {p : Nm} (h : grp p ≠ 0) {P : E → E → Prop} :
    (∀ x y, extB x p y = true → P x y) ↔ ∀ a b, relN p a b = true → P (.nm a) (.nm b) := by
  constructor
  · intro H a b hr; exact H _ _ (by rw [rel_nm h]; exact hr)
  · intro H x y hx; obtain ⟨a, b, rfl, rfl, hr⟩ := rel_pair h hx; exact H a b hr

theorem rel_Fn {p : Nm} (h : grp p ≠ 0) : relFn p = true ↔ Fn p := by
  have e1 := rel_nm h
  have e2 : ∀ x y, extB x p y = true → ∃ a b, x = .nm a ∧ y = .nm b ∧ relN p a b = true :=
    fun x y hx => rel_pair h hx
  have e3 : ∀ a b, relN p a b = true → extB (.nm a) p (.nm b) = true := fun a b hr => by rw [e1]; exact hr
  simp only [relFn, Fn]
  constructor
  · intro H x y z h1 h2
    obtain ⟨a, b, rfl, rfl, hb⟩ := e2 _ _ h1
    obtain ⟨a', c, ha, rfl, hc⟩ := e2 _ _ h2
    cases ha
    have := allNm_all.1 (allNm_all.1 H a) b
    rw [hb] at this; simp only [Bool.not_true, Bool.false_or] at this
    have := allNm_all.1 this c
    rw [hc] at this; simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at this
    rw [this]
  · intro H
    refine allNm_all.2 fun a => allNm_all.2 fun b => ?_
    cases hb : relN p a b
    · rfl
    · simp only [Bool.not_true, Bool.false_or]
      refine allNm_all.2 fun c => ?_
      cases hc : relN p a c
      · rfl
      · have := H _ _ _ (e3 a b hb) (e3 a c hc); injection this with h; simp [h]

theorem rel_IFn {p : Nm} (h : grp p ≠ 0) : relIFn p = true ↔ IFn p := by
  have e1 := rel_nm h
  have e2 : ∀ x y, extB x p y = true → ∃ a b, x = .nm a ∧ y = .nm b ∧ relN p a b = true :=
    fun x y hx => rel_pair h hx
  have e3 : ∀ a b, relN p a b = true → extB (.nm a) p (.nm b) = true := fun a b hr => by rw [e1]; exact hr
  simp only [relIFn, IFn]
  constructor
  · intro H x y z h1 h2
    obtain ⟨a, c, rfl, rfl, hb⟩ := e2 _ _ h1
    obtain ⟨b, c', rfl, hc', hc⟩ := e2 _ _ h2
    cases hc'
    have := allNm_all.1 (allNm_all.1 H a) c
    rw [hb] at this; simp only [Bool.not_true, Bool.false_or] at this
    have := allNm_all.1 this b
    rw [hc] at this; simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at this
    rw [this]
  · intro H
    refine allNm_all.2 fun a => allNm_all.2 fun c => ?_
    cases hb : relN p a c
    · rfl
    · simp only [Bool.not_true, Bool.false_or]
      refine allNm_all.2 fun b => ?_
      cases hc : relN p b c
      · rfl
      · have := H _ _ _ (e3 a c hb) (e3 b c hc); injection this with h; simp [h]

theorem rel_Ir {p : Nm} (h : grp p ≠ 0) : relIr p = true ↔ Ir p := by
  have e1 := rel_nm h
  have e2 : ∀ x y, extB x p y = true → ∃ a b, x = .nm a ∧ y = .nm b ∧ relN p a b = true :=
    fun x y hx => rel_pair h hx
  have e3 : ∀ a b, relN p a b = true → extB (.nm a) p (.nm b) = true := fun a b hr => by rw [e1]; exact hr
  simp only [relIr, Ir, List.all_eq_true, ← allNm_iff]
  grind

theorem rel_Sy {p : Nm} (h : grp p ≠ 0) : relSy p = true ↔ Sy p := by
  have e1 := rel_nm h
  have e2 : ∀ x y, extB x p y = true → ∃ a b, x = .nm a ∧ y = .nm b ∧ relN p a b = true :=
    fun x y hx => rel_pair h hx
  have e3 : ∀ a b, relN p a b = true → extB (.nm a) p (.nm b) = true := fun a b hr => by rw [e1]; exact hr
  simp only [relSy, Sy, List.all_eq_true, ← allNm_iff]
  grind

theorem rel_As {p : Nm} (h : grp p ≠ 0) : relAs p = true ↔ As p := by
  have e1 := rel_nm h
  have e2 : ∀ x y, extB x p y = true → ∃ a b, x = .nm a ∧ y = .nm b ∧ relN p a b = true :=
    fun x y hx => rel_pair h hx
  have e3 : ∀ a b, relN p a b = true → extB (.nm a) p (.nm b) = true := fun a b hr => by rw [e1]; exact hr
  simp only [relAs, As, List.all_eq_true, ← allNm_iff]
  grind

theorem rel_Tr {p : Nm} (h : grp p ≠ 0) : relTr p = true ↔ Tr p := by
  have e1 := rel_nm h
  have e2 : ∀ x y, extB x p y = true → ∃ a b, x = .nm a ∧ y = .nm b ∧ relN p a b = true :=
    fun x y hx => rel_pair h hx
  have e3 : ∀ a b, relN p a b = true → extB (.nm a) p (.nm b) = true := fun a b hr => by rw [e1]; exact hr
  simp only [relTr, Tr]
  constructor
  · intro H x y z h1 h2
    obtain ⟨a, b, rfl, rfl, hb⟩ := e2 _ _ h1
    obtain ⟨b', c, hb', rfl, hc⟩ := e2 _ _ h2
    cases hb'
    have := allNm_all.1 (allNm_all.1 H a) b
    rw [hb] at this; simp only [Bool.not_true, Bool.false_or] at this
    have := allNm_all.1 this c
    rw [hc] at this; simp only [Bool.not_true, Bool.false_or] at this
    exact e3 a c this
  · intro H
    refine allNm_all.2 fun a => allNm_all.2 fun b => ?_
    cases hb : relN p a b
    · rfl
    · simp only [Bool.not_true, Bool.false_or]
      refine allNm_all.2 fun c => ?_
      cases hc : relN p b c
      · rfl
      · have := H _ _ _ (e3 a b hb) (e3 b c hc); rw [e1] at this; simp [this]

/-! ### The other properties -/

theorem w_ne1 (a q b : E) : a ≠ .w a q b := fun h => by
  have := congrArg sizeOf h; simp at this <;> omega

theorem w_ne3 (a q b : E) : b ≠ .w a q b := fun h => by
  have := congrArg sizeOf h; simp at this <;> omega

theorem ext_lt {x y : E} {n : Nm} (hn : n = .src ∨ n = .tgt ∨ n = .tval) (h : extB x n y = true) :
    sizeOf y < sizeOf x := by
  rcases hn with rfl | rfl | rfl
  · obtain ⟨a, m, b, rfl, rfl, -⟩ := (ext_src x y).1 h; simp <;> omega
  · obtain ⟨a, m, b, rfl, rfl, -⟩ := (ext_tgt x y).1 h; simp <;> omega
  · obtain ⟨a, b, rfl, rfl, -⟩ := (ext_tval x y).1 h; simp <;> omega

theorem mem_w_lit (a q b : E) : mem (.w a q b) .lit = false := rfl

/-- The non-table properties, by cases. -/
theorem nonrel_cases (n : Nm) (hn : isProp n = true) : grp n ≠ 0 ∨ n = .type ∨ n = .empty ∨
    n = .sameAs ∨ n = .diff ∨ n = .top ∨ n = .topD ∨ n = .maxCard ∨ n = .src ∨ n = .asrt ∨
    n = .tgt ∨ n = .tval := by
  rcases grp_cases n with h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals first | simp_all [isProp] | omega

theorem fn_iff (n : Nm) (hn : isProp n = true) : funB n = true ↔ Fn n := by
  rcases nonrel_cases n hn with hg | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(relFlag hg).1]; exact rel_Fn hg
  · refine ⟨fun h => absurd h (by decide), fun H => absurd
      (H (.nm .cls) (.nm .res) (.nm .cls) (by decide) (by decide)) (by decide)⟩
  · exact ⟨fun _ x y z h => by simp [ext_empty] at h, fun _ => rfl⟩
  · refine ⟨fun _ x y z h1 h2 => ?_, fun _ => rfl⟩
    rw [ext_sameAs] at h1 h2; rw [← h1, h2]
  · refine ⟨fun h => absurd h (by decide), fun H => absurd
      (H (.nm .res) (.nm .cls) (.nm .nothing) (by decide) (by decide)) (by decide)⟩
  · refine ⟨fun h => absurd h (by decide), fun H => absurd
      (H (.nm .res) (.nm .cls) (.nm .nothing) (by decide) (by decide)) (by decide)⟩
  · refine ⟨fun h => absurd h (by decide), fun H => absurd
      (H (.nm .res) (.num 0) (.num 1) (by decide) (by decide)) (by decide)⟩
  · refine ⟨fun _ x y z h1 h2 => ?_, fun _ => rfl⟩
    rw [((ext_maxCard x y).1 h1).2, ((ext_maxCard x z).1 h2).2]
  · refine ⟨fun _ x y z h1 h2 => ?_, fun _ => rfl⟩
    obtain ⟨a, m, b, rfl, rfl, -⟩ := (ext_src _ y).1 h1
    obtain ⟨a', m', b', h, rfl, -⟩ := (ext_src _ z).1 h2
    injection h
  · refine ⟨fun _ x y z h1 h2 => ?_, fun _ => rfl⟩
    obtain ⟨a, m, b, rfl, rfl, -⟩ := (ext_asrt _ y).1 h1
    obtain ⟨a', m', b', h, rfl, -⟩ := (ext_asrt _ z).1 h2
    cases h <;> rfl
  · refine ⟨fun _ x y z h1 h2 => ?_, fun _ => rfl⟩
    obtain ⟨a, m, b, rfl, rfl, -⟩ := (ext_tgt _ y).1 h1
    obtain ⟨a', m', b', h, rfl, -⟩ := (ext_tgt _ z).1 h2
    injection h
  · refine ⟨fun _ x y z h1 h2 => ?_, fun _ => rfl⟩
    obtain ⟨a, b, rfl, rfl, -⟩ := (ext_tval _ y).1 h1
    obtain ⟨a', b', h, rfl, -⟩ := (ext_tval _ z).1 h2
    injection h

theorem ifn_iff (n : Nm) (hn : isProp n = true) : ifunB n = true ↔ IFn n := by
  rcases nonrel_cases n hn with hg | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(relFlag hg).2.1]; exact rel_IFn hg
  · refine ⟨fun h => absurd h (by decide), fun H => absurd
      (H (.nm .cls) (.nm .nothing) (.nm .res) (by decide) (by decide)) (by decide)⟩
  · exact ⟨fun _ x y z h => by simp [ext_empty] at h, fun _ => rfl⟩
  · refine ⟨fun _ x y z h1 h2 => ?_, fun _ => rfl⟩
    rw [ext_sameAs] at h1 h2; rw [h1, h2]
  · refine ⟨fun h => absurd h (by decide), fun H => absurd
      (H (.nm .res) (.nm .cls) (.nm .nothing) (by decide) (by decide)) (by decide)⟩
  · refine ⟨fun h => absurd h (by decide), fun H => absurd
      (H (.nm .res) (.nm .cls) (.nm .nothing) (by decide) (by decide)) (by decide)⟩
  · refine ⟨fun h => absurd h (by decide), fun H => absurd
      (H (.nm .res) (.nm .cls) (.num 0) (by decide) (by decide)) (by decide)⟩
  · refine ⟨fun _ x y z h1 h2 => ?_, fun _ => rfl⟩
    rw [((ext_maxCard x z).1 h1).1, ((ext_maxCard y z).1 h2).1]
  · refine ⟨fun h => absurd h (by decide), fun H => absurd
      (H wt (.w (.nm .res) (.nm .empty) (.nm .cls)) (.nm .res) (by decide) (by decide))
      (by decide)⟩
  · refine ⟨fun h => absurd h (by decide), fun H => absurd
      (H wt (.w (.nm .cls) (.nm .empty) (.nm .res)) (.nm .empty) (by decide) (by decide))
      (by decide)⟩
  · refine ⟨fun h => absurd h (by decide), fun H => absurd
      (H wt (.w (.nm .cls) (.nm .empty) (.nm .res)) (.nm .res) (by decide) (by decide))
      (by decide)⟩
  · refine ⟨fun h => absurd h (by decide), fun H => absurd
      (H (.w (.nm .res) (.nm .empty) (.num 1)) (.w (.nm .cls) (.nm .empty) (.num 1)) (.num 1)
        (by decide) (by decide)) (by decide)⟩

theorem rf_iff (n : Nm) (hn : isProp n = true) : reflB n = true ↔ Rf n := by
  rcases nonrel_cases n hn with hg | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(relFlag hg).2.2.2.2.2.2]
    refine ⟨fun h => absurd h (by decide), fun H => ?_⟩
    have := H wt; rw [ext_rel hg] at this; cases this
  all_goals first
    | exact ⟨fun _ x => by simp [ext_sameAs], fun _ => rfl⟩
    | exact ⟨fun _ x => ext_top x x, fun _ => rfl⟩
    | exact ⟨fun h => absurd h (by decide), fun H => absurd (H wt) (by decide)⟩

theorem ir_iff (n : Nm) (hn : isProp n = true) : irrB n = true ↔ Ir n := by
  rcases nonrel_cases n hn with hg | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(relFlag hg).2.2.1]; exact rel_Ir hg
  · exact ⟨fun h => absurd h (by decide), fun H => absurd (H (.nm .cls)) (by decide)⟩
  · exact ⟨fun _ x => ext_empty x x, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun H => absurd (H (.nm .res)) (by decide)⟩
  · refine ⟨fun _ x => ?_, fun _ => rfl⟩
    cases h : extB x .diff x
    · rfl
    · exact absurd rfl ((ext_diff x x).1 h)
  · exact ⟨fun h => absurd h (by decide), fun H => absurd (H (.nm .res)) (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun H => absurd (H (.num 1)) (by decide)⟩
  · refine ⟨fun _ x => ?_, fun _ => rfl⟩
    cases h : extB x .maxCard x
    · rfl
    · obtain ⟨h1, h2⟩ := (ext_maxCard x x).1 h; rw [h1] at h2; cases h2
  all_goals
    refine ⟨fun _ x => ?_, fun _ => rfl⟩
    cases h : extB x _ x
    · rfl
  · exact absurd (ext_lt (.inl rfl) h) (Nat.lt_irrefl _)
  · obtain ⟨a, m, b, rfl, h1, -⟩ := (ext_asrt _ _).1 h; cases h1
  · exact absurd (ext_lt (.inr (.inl rfl)) h) (Nat.lt_irrefl _)
  · exact absurd (ext_lt (.inr (.inr rfl)) h) (Nat.lt_irrefl _)

theorem sy_iff (n : Nm) (hn : isProp n = true) : symB n = true ↔ Sy n := by
  rcases nonrel_cases n hn with hg | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(relFlag hg).2.2.2.1]; exact rel_Sy hg
  · exact ⟨fun h => absurd h (by decide), fun H => absurd (H (.nm .nothing) (.nm .res) (by decide)) (by decide)⟩
  · exact ⟨fun _ x y h => by simp [ext_empty] at h, fun _ => rfl⟩
  · exact ⟨fun _ x y h => by rw [ext_sameAs] at h ⊢; exact h.symm, fun _ => rfl⟩
  · exact ⟨fun _ x y h => by rw [ext_diff] at h ⊢; exact Ne.symm h, fun _ => rfl⟩
  · exact ⟨fun _ x y _ => ext_top y x, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun H => absurd (H (.nm .res) (.num 1) (by decide)) (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun H => absurd (H (.nm .res) (.num 1) (by decide)) (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun H => absurd (H wt (.nm .res) (by decide)) (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun H => absurd
      (H (.w (.nm .res) (.nm .type) (.nm .empty)) (.nm .type) (by decide)) (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun H => absurd (H wt (.nm .res) (by decide)) (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun H => absurd
      (H (.w (.nm .res) (.nm .empty) (.num 1)) (.num 1) (by decide)) (by decide)⟩

theorem as_iff (n : Nm) (hn : isProp n = true) : asymB n = true ↔ As n := by
  rcases nonrel_cases n hn with hg | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(relFlag hg).2.2.2.2.1]; exact rel_As hg
  · exact ⟨fun h => absurd h (by decide), fun H => absurd (H (.nm .cls) (.nm .cls) (by decide)) (by decide)⟩
  · exact ⟨fun _ x y _ => ext_empty y x, fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun H => absurd (H (.nm .res) (.nm .res) (by decide)) (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun H => absurd (H (.nm .res) (.nm .cls) (by decide)) (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun H => absurd (H (.nm .res) (.nm .res) (by decide)) (by decide)⟩
  · exact ⟨fun h => absurd h (by decide), fun H => absurd (H (.num 1) (.num 1) (by decide)) (by decide)⟩
  · refine ⟨fun _ x y h => ?_, fun _ => rfl⟩
    obtain ⟨rfl, rfl⟩ := (ext_maxCard x y).1 h
    cases h' : extB (.num 1) .maxCard (.nm .res)
    · rfl
    · obtain ⟨h1, -⟩ := (ext_maxCard _ _).1 h'; cases h1
  all_goals
    refine ⟨fun _ x y h => ?_, fun _ => rfl⟩
    cases h' : extB y _ x
    · rfl
  · exact absurd (Nat.lt_trans (ext_lt (.inl rfl) h) (ext_lt (.inl rfl) h')) (Nat.lt_irrefl _)
  · obtain ⟨a, m, b, rfl, rfl, -⟩ := (ext_asrt _ _).1 h
    obtain ⟨a, m, b, h1, -⟩ := (ext_asrt _ _).1 h'; cases h1
  · exact absurd (Nat.lt_trans (ext_lt (.inr (.inl rfl)) h) (ext_lt (.inr (.inl rfl)) h'))
      (Nat.lt_irrefl _)
  · exact absurd (Nat.lt_trans (ext_lt (.inr (.inr rfl)) h) (ext_lt (.inr (.inr rfl)) h'))
      (Nat.lt_irrefl _)

theorem tr_iff (n : Nm) (hn : isProp n = true) : transB n = true ↔ Tr n := by
  rcases nonrel_cases n hn with hg | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [(relFlag hg).2.2.2.2.2.1]; exact rel_Tr hg
  · exact ⟨fun h => absurd h (by decide), fun H => absurd
      (H wt (.nm .res) (.nm .cls) (by decide) (by decide)) (by decide)⟩
  · exact ⟨fun _ x y z h => by simp [ext_empty] at h, fun _ => rfl⟩
  · exact ⟨fun _ x y z h1 h2 => by rw [ext_sameAs] at h1 h2 ⊢; rw [h1, h2], fun _ => rfl⟩
  · exact ⟨fun h => absurd h (by decide), fun H => absurd
      (H (.nm .res) (.nm .cls) (.nm .res) (by decide) (by decide)) (by decide)⟩
  · exact ⟨fun _ x y z _ _ => ext_top x z, fun _ => rfl⟩
  · exact ⟨fun _ x y z _ h2 => by rw [ext_topD] at h2 ⊢; exact h2, fun _ => rfl⟩
  · refine ⟨fun _ x y z h1 h2 => ?_, fun _ => rfl⟩
    obtain ⟨-, rfl⟩ := (ext_maxCard x y).1 h1
    obtain ⟨h, -⟩ := (ext_maxCard _ z).1 h2; cases h
  · exact ⟨fun h => absurd h (by decide), fun H => absurd
      (H (.w wt (.nm .empty) (.nm .res)) wt (.nm .res) (by decide) (by decide)) (by decide)⟩
  · refine ⟨fun _ x y z h1 h2 => ?_, fun _ => rfl⟩
    obtain ⟨a, m, b, rfl, rfl, -⟩ := (ext_asrt _ _).1 h1
    obtain ⟨a, m, b, h, -⟩ := (ext_asrt _ _).1 h2; cases h
  · exact ⟨fun h => absurd h (by decide), fun H => absurd
      (H (.w (.nm .res) (.nm .empty) wt) wt (.nm .res) (by decide) (by decide)) (by decide)⟩
  · refine ⟨fun _ x y z h1 h2 => ?_, fun _ => rfl⟩
    obtain ⟨a, b, rfl, rfl, hb⟩ := (ext_tval _ _).1 h1
    obtain ⟨a', b', rfl, -⟩ := (ext_tval _ _).1 h2
    simp [mem_w_lit] at hb

/-! ## Tables over pairs of properties -/

/-- More pairs, for inclusions and overlaps. -/
def pool : List (E × E) := probes ++
  [ (.nm .cls, .nm .cls), (.num 1, .num 1), (.nm .nothing, .nm .nothing), (.nm .res, .nm .nothing),
    (.nm .empty, .nm .nothing), (.nm .resNil, .nm .cls), (.nm .resNil, .nm .prop),
    (.w (.nm .res) (.nm .empty) (.nm .cls), .nm .res), (.w (.nm .res) (.nm .empty) (.nm .cls), .nm .cls),
    (.w (.num 1) (.nm .empty) (.num 1), .num 1), (.w (.nm .empty) (.nm .empty) (.nm .res), .nm .empty),
    (.w (.nm .res) (.nm .empty) (.nm .empty), .nm .empty), (wt, .nm .empty) ]

theorem subNeg : allNm.all (fun a => allNm.all fun b =>
    !(isProp a && isProp b && !subPT a b) ||
      pool.any fun q => extB q.1 a q.2 && !extB q.1 b q.2) = true := by decide +kernel

theorem pdNeg : allNm.all (fun a => allNm.all fun b =>
    !(isProp a && isProp b && !pdT a b) ||
      pool.any fun q => extB q.1 a q.2 && extB q.1 b q.2) = true := by decide +kernel

theorem invNeg : allNm.all (fun a => allNm.all fun b =>
    !(isProp a && isProp b && a != b) ||
      pool.any fun q => extB q.1 a q.2 != extB q.2 b q.1 || extB q.2 a q.1 != extB q.1 b q.2) =
    true := by decide +kernel

theorem extB_prop {x y : E} {n : Nm} (h : extB x n y = true) : isProp n = true := by
  cases hc : isClass n
  · simp [isProp, hc]
  · simp [extB_class hc] at h

theorem rel_sub {a b : Nm} (ha : grp a ≠ 0) (hb : grp b ≠ 0)
    (h : allNm.all (fun x => allNm.all fun y => !relN a x y || relN b x y) = true)
    (x y : E) (hx : extB x a y = true) : extB x b y = true := by
  obtain ⟨c, d, rfl, rfl, hr⟩ := rel_pair ha hx
  rw [rel_nm hb]
  have := allNm_all.1 (allNm_all.1 h c) d
  simpa [hr] using this

theorem rel_diag {a : Nm} (ha : grp a ≠ 0)
    (h : allNm.all (fun x => allNm.all fun y => !relN a x y || x == y) = true)
    {x y : E} (hx : extB x a y = true) : x = y := by
  obtain ⟨c, d, rfl, rfl, hr⟩ := rel_pair ha hx
  have := allNm_all.1 (allNm_all.1 h c) d
  simp [hr] at this; rw [this]

theorem sub_sound {a b : Nm} (h : subPT a b = true) (x y : E) (hx : extB x a y = true) :
    extB x b y = true := by
  have ha := extB_prop hx
  simp only [subPT, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h
  · subst h; exact hx
  · subst h; simp [ext_empty] at hx
  · subst h; exact ext_top x y
  · obtain ⟨rfl, rfl⟩ := h; exact rel_sub (by decide) (by decide) (by decide +kernel) x y hx
  · obtain ⟨rfl, rfl⟩ := h; exact rel_sub (by decide) (by decide) (by decide +kernel) x y hx
  · obtain ⟨rfl, rfl | rfl⟩ := h
    · exact rel_sub (by decide) (by decide) (by decide +kernel) x y hx
    · exact rel_sub (by decide) (by decide) (by decide +kernel) x y hx
  · obtain ⟨rfl, rfl⟩ := h; exact rel_sub (by decide) (by decide) (by decide +kernel) x y hx
  · obtain ⟨rfl, (rfl | rfl) | rfl⟩ := h <;> rw [ext_sameAs] <;>
      exact rel_diag (by decide) (by decide +kernel) hx
  · obtain ⟨rfl, hi⟩ := h
    rw [ext_diff]; rintro rfl
    have := (ir_iff a ha).1 hi x; rw [hx] at this; cases this
  · obtain ⟨rfl, rfl | rfl⟩ := h
    · obtain ⟨-, rfl⟩ := (ext_maxCard x y).1 hx; rw [ext_topD]; rfl
    · obtain ⟨a, b, rfl, rfl, hb⟩ := (ext_tval _ _).1 hx; rw [ext_topD]; exact hb
  · obtain ⟨rfl, rfl⟩ := h
    obtain ⟨u, v, rfl, rfl, -⟩ := (ext_tval _ _).1 hx
    exact (ext_tgt _ _).2 ⟨_, .empty, _, rfl, rfl, rfl, ext_empty _ _⟩

theorem sub_complete {a b : Nm} (ha : isProp a = true) (hb : isProp b = true)
    (h : ∀ x y, extB x a y = true → extB x b y = true) : subPT a b = true := by
  cases hs : subPT a b
  · have := allNm_all.1 (allNm_all.1 subNeg a) b
    simp only [ha, hb, hs, Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or,
      List.any_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not] at this
    obtain ⟨q, -, h1, h2⟩ := this
    simp [h _ _ h1] at h2
  · rfl

theorem sub_antisymm : allNm.all (fun a => allNm.all fun b =>
    !(subPT a b && subPT b a) || a == b) = true := by decide +kernel

/-- `rdfs:subPropertyOf` is inclusion. -/
theorem subP_iff (a b : Nm) : relN .subP a b = true ↔
    isProp a = true ∧ isProp b = true ∧ ∀ x y, extB x a y = true → extB x b y = true := by
  simp only [relN, Bool.and_eq_true]
  exact ⟨fun ⟨⟨ha, hb⟩, h⟩ => ⟨ha, hb, sub_sound h⟩,
    fun ⟨ha, hb, h⟩ => ⟨⟨ha, hb⟩, sub_complete ha hb h⟩⟩

/-- `owl:equivalentProperty` is equality of extensions. -/
theorem eqP_iff (a b : Nm) : relN .eqP a b = true ↔
    isProp a = true ∧ isProp b = true ∧ ∀ x y, extB x a y = true ↔ extB x b y = true := by
  simp only [relN, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨ha, rfl⟩; exact ⟨ha, ha, fun _ _ => Iff.rfl⟩
  · rintro ⟨ha, hb, h⟩
    have h1 := sub_complete ha hb fun x y => (h x y).1
    have h2 := sub_complete hb ha fun x y => (h x y).2
    have := allNm_all.1 (allNm_all.1 sub_antisymm a) b
    simp [h1, h2] at this
    exact ⟨ha, this⟩

/-- `owl:inverseOf` relates each symmetric property to itself. -/
theorem inv_iff (a b : Nm) : relN .inv a b = true ↔
    isProp a = true ∧ isProp b = true ∧ ∀ x y, extB x a y = true ↔ extB y b x = true := by
  simp only [relN, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨ha, rfl⟩, hs⟩
    have := (sy_iff a ha).1 hs
    exact ⟨ha, ha, fun x y => ⟨this x y, this y x⟩⟩
  · rintro ⟨ha, hb, h⟩
    by_cases hab : a = b
    · subst hab
      exact ⟨⟨ha, rfl⟩, (sy_iff a ha).2 fun x y hx => (h x y).1 hx⟩
    · have := allNm_all.1 (allNm_all.1 invNeg a) b
      have guard : (isProp a && isProp b && a != b) = true := by simp [ha, hb, hab]
      rw [guard] at this
      simp only [Bool.not_true, Bool.false_or, List.any_eq_true] at this
      obtain ⟨q, -, hq⟩ := this
      rw [Bool.or_eq_true] at hq
      rcases hq with hq | hq
      · exact absurd (Bool.eq_iff_iff.2 (h q.1 q.2)) (by simpa using hq)
      · exact absurd (Bool.eq_iff_iff.2 (h q.2 q.1)) (by simpa using hq)

/-- Whether `x = y` may hold for a pair of `p`. -/
def eqR (p : Nm) (e : Bool) : Bool :=
  if p == .sameAs || p == .eqC || p == .eqP || p == .inv then e
  else if irrB p then !e else true

theorem eq_over {x y : E} {p : Nm} (h : extB x p y = true) : eqR p (x == y) = true := by
  have hp := extB_prop h
  by_cases hd : p = .sameAs ∨ p = .eqC ∨ p = .eqP ∨ p = .inv
  · have hxy : x = y := by
      rcases hd with rfl | rfl | rfl | rfl
      · exact (ext_sameAs x y).1 h
      all_goals exact rel_diag (by decide) (by decide +kernel) h
    subst hxy
    rcases hd with rfl | rfl | rfl | rfl <;> simp [eqR]
  · have h1 : (p == .sameAs || p == .eqC || p == .eqP || p == .inv) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
      exact ⟨⟨⟨fun e => hd (.inl e), fun e => hd (.inr (.inl e))⟩, fun e => hd (.inr (.inr (.inl e)))⟩,
        fun e => hd (.inr (.inr (.inr e)))⟩
    unfold eqR; rw [h1]
    cases hi : irrB p
    · rfl
    · have := (ir_iff p hp).1 hi
      cases hxy : (x == y)
      · simp
      · rw [beq_iff_eq] at hxy; subst hxy; rw [this] at h; cases h

/-- A certificate that two properties have disjoint extensions. -/
def pdCert (a b : Nm) : Bool :=
  (!(eqR a true && eqR b true) && !(eqR a false && eqR b false)) ||
  (grp a != 0 && grp b != 0 && allNm.all fun x => allNm.all fun y => !(relN a x y && relN b x y)) ||
  (allK.all fun k => !(objR a k && objR b k)) ||
  (allK.all fun k => !(subjR a k && subjR b k))

theorem pdPos : allNm.all (fun a => allNm.all fun b =>
    !(isProp a && isProp b && pdT a b) || pdCert a b) = true := by decide +kernel

theorem pd_sound {a b : Nm} (ha : isProp a = true) (hb : isProp b = true) (h : pdT a b = true)
    (x y : E) : ¬ (extB x a y = true ∧ extB x b y = true) := by
  rintro ⟨h1, h2⟩
  have := allNm_all.1 (allNm_all.1 pdPos a) b
  simp only [ha, hb, h, Bool.and_self, Bool.not_true, Bool.false_or, pdCert, Bool.or_eq_true,
    Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
  rcases this with ((⟨e1, e2⟩ | ⟨⟨g1, g2⟩, hr⟩) | ho) | hs
  · have q1 := eq_over h1; have q2 := eq_over h2
    cases hxy : (x == y) <;> simp_all
  · simp only [bne_iff_ne, ne_eq] at g1 g2
    obtain ⟨c, d, rfl, rfl, r1⟩ := rel_pair g1 h1
    obtain ⟨c', d', hc, hd, r2⟩ := rel_pair g2 h2
    cases hc; cases hd
    have := allNm_all.1 (allNm_all.1 hr c) d
    simp [r1, r2] at this
  · have := List.all_eq_true.1 ho (kind y) (mem_allK _)
    simp [(over h1).2, (over h2).2] at this
  · have := List.all_eq_true.1 hs (kind x) (mem_allK _)
    simp [(over h1).1, (over h2).1] at this

theorem pd_complete {a b : Nm} (ha : isProp a = true) (hb : isProp b = true)
    (h : ∀ x y, ¬ (extB x a y = true ∧ extB x b y = true)) : pdT a b = true := by
  cases hs : pdT a b
  · have := allNm_all.1 (allNm_all.1 pdNeg a) b
    simp only [ha, hb, hs, Bool.not_false, Bool.and_self, Bool.not_true, Bool.false_or,
      List.any_eq_true, Bool.and_eq_true] at this
    obtain ⟨q, -, h1, h2⟩ := this
    exact absurd ⟨h1, h2⟩ (h q.1 q.2)
  · rfl

/-- `owl:propertyDisjointWith` is disjointness of extensions. -/
theorem pdisj_iff (a b : Nm) : relN .pdisj a b = true ↔
    isProp a = true ∧ isProp b = true ∧ ∀ x y, ¬ (extB x a y = true ∧ extB x b y = true) := by
  simp only [relN, Bool.and_eq_true]
  exact ⟨fun ⟨⟨ha, hb⟩, h⟩ => ⟨ha, hb, pd_sound ha hb h⟩,
    fun ⟨ha, hb, h⟩ => ⟨⟨ha, hb⟩, pd_complete ha hb h⟩⟩

/-! ## Classes -/

theorem mem_all (P : Bool → Bool → Bool) (a b : Nm) :
    (∀ x, P (mem x a) (mem x b) = true) ↔ (allK.all fun k => P (memK k a) (memK k b)) = true :=
  all_mem (fun k => P (memK k a) (memK k b))

theorem mem_sub {a b : Nm} (h : clsSub a b = true) {x : E} (hx : mem x a = true) :
    mem x b = true := by
  have := (mem_all (fun u v => !u || v) a b).2 h x
  simpa [hx] using this

theorem subC_iff (a b : Nm) : relN .subC a b = true ↔
    isClass a = true ∧ isClass b = true ∧ ∀ x, mem x a = true → mem x b = true := by
  simp only [relN, Bool.and_eq_true, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [clsSub, ← mem_all (fun u v => !u || v)]
  refine forall_congr' fun x => ?_
  cases mem x a <;> cases mem x b <;> simp

theorem clsInj : allNm.all (fun a => allNm.all fun b =>
    !(isClass a && isClass b && allK.all fun k => memK k a == memK k b) || a == b) = true := by
  decide +kernel

theorem eqC_iff (a b : Nm) : relN .eqC a b = true ↔
    isClass a = true ∧ isClass b = true ∧ ∀ x, mem x a = true ↔ mem x b = true := by
  simp only [relN, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨ha, rfl⟩; exact ⟨ha, ha, fun _ => Iff.rfl⟩
  · rintro ⟨ha, hb, h⟩
    refine ⟨ha, ?_⟩
    have h2 : (allK.all fun k => memK k a == memK k b) = true :=
      (mem_all (fun u v => u == v) a b).1 fun x => by
        cases hx : mem x a <;> cases hy : mem x b <;> simp_all
    have := allNm_all.1 (allNm_all.1 clsInj a) b
    simpa [ha, hb, h2] using this

theorem disj_iff (a b : Nm) : relN .disj a b = true ↔
    isClass a = true ∧ isClass b = true ∧ ∀ x, ¬ (mem x a = true ∧ mem x b = true) := by
  simp only [relN, Bool.and_eq_true, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [clsDisj, ← mem_all (fun u v => !(u && v))]
  refine forall_congr' fun x => ?_
  cases mem x a <;> cases mem x b <;> simp

theorem compl_iff (a b : Nm) : relN .compl a b = true ↔
    isClass a = true ∧ isClass b = true ∧ ∀ x, mem x a = true ↔ ¬ mem x b = true := by
  simp only [relN, Bool.and_eq_true, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [clsCompl, ← mem_all (fun u v => u != v)]
  refine forall_congr' fun x => ?_
  cases mem x a <;> cases mem x b <;> simp

theorem emptyCls : allNm.all (fun c => !(isClass c && allK.all fun k => !memK k c) || c == .nothing) =
    true := by decide +kernel

theorem fullCls : allNm.all (fun c => !(isClass c && allK.all fun k => memK k c) || c == .res) =
    true := by decide +kernel

theorem nothing_iff (c : Nm) (hc : isClass c = true) : (∀ x, mem x c = false) ↔ c = .nothing := by
  constructor
  · intro h
    have h2 : (allK.all fun k => !memK k c) = true := (all_mem fun k => !memK k c).1 fun x => by
      simp [show memK (kind x) c = false from h x]
    simpa [hc, h2] using allNm_all.1 emptyCls c
  · rintro rfl x; show memK (kind x) .nothing = false; cases kind x <;> rfl

theorem res_iff (c : Nm) (hc : isClass c = true) : (∀ x, mem x c = true) ↔ c = .res := by
  constructor
  · intro h
    have h2 : (allK.all fun k => memK k c) = true := (all_mem fun k => memK k c).1 h
    simpa [hc, h2] using allNm_all.1 fullCls c
  · rintro rfl x; exact mem_res x

theorem twoNames : allNm.all (fun c => !(isClass c && c != .nothing && c != .strC && c != .langC &&
    c != .dirC && !memK .val c) ||
      allNm.any fun x => allNm.any fun y => x != y && memN x c && memN y c) = true := by
  decide +kernel

theorem lex_a : Xsd.isStringLexical "a" = true := by simp [Xsd.isStringLexical, Xsd.isXmlChar]
theorem lex_e : Xsd.isStringLexical "" = true := by simp [Xsd.isStringLexical]

/-- Every class other than `owl:Nothing` has two instances. -/
theorem two_inst (c : Nm) (hc : isClass c = true) (hn : c ≠ .nothing) :
    ∃ x y, x ≠ y ∧ mem x c = true ∧ mem y c = true := by
  by_cases hv : memK .val c = true
  · exact ⟨.num 0, .num 1, by simp, hv, hv⟩
  by_cases hs : c = .strC
  · subst hs
    exact ⟨.str "", .str "a", by simp, by simp [mem, kind, lex_e, memK],
      by simp [mem, kind, lex_a, memK]⟩
  by_cases hl : c = .langC
  · subst hl
    have h : ∃ t' : String, "".toLower = t'.toLower := ⟨"", rfl⟩
    exact ⟨.lang "" ("".toLower), .lang "a" ("".toLower), by simp,
      by simp [mem, kind, h, memK], by simp [mem, kind, h, memK]⟩
  by_cases hd : c = .dirC
  · subst hd
    have h : ∃ t' : String, "".toLower = t'.toLower := ⟨"", rfl⟩
    exact ⟨.dir "" ("".toLower) .ltr, .dir "a" ("".toLower) .ltr, by simp,
      by simp [mem, kind, h, memK], by simp [mem, kind, h, memK]⟩
  have := allNm_all.1 twoNames c
  have guard : (isClass c && c != .nothing && c != .strC && c != .langC && c != .dirC &&
      !memK .val c) = true := by simp [hc, hn, hs, hl, hd, hv]
  rw [guard] at this
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true] at this
  obtain ⟨x, -, y, -, ⟨hxy, hx⟩, hy⟩ := this
  exact ⟨.nm x, .nm y, by simpa using hxy, hx, hy⟩

/-! ## Lists -/

theorem listOf {l : E} {cs : List E} (h : ListOf S l cs) : cs = [] ∧ l = .nm .empty := by
  cases cs with
  | nil => exact ⟨rfl, (h : l = IS rdf.nil).trans IS_rdf_nil⟩
  | cons c cs =>
    have := h.1
    change IEXT (IS rdf.first) l c at this
    rw [IS_rdf_first] at this
    change extB l .empty c = true at this
    simp [ext_empty] at this

/-! ## Reading the conditions on the model -/

theorem toClass {e : IRI} {c : Nm} (h : IS e = .nm c) {x : E} (hx : mem x c = true) :
    S.InClass x (S.IS e) := by
  show fullModel.InClass x (IS e); rw [h, inClass_nm]; exact hx

theorem ofClass {e : IRI} {c : Nm} (h : IS e = .nm c) {x : E} (hx : S.InClass x (S.IS e)) :
    mem x c = true := by
  have : fullModel.InClass x (IS e) := hx
  rwa [h, inClass_nm] at this

theorem class_iff {e : IRI} {c : Nm} (h : IS e = .nm c) (x : E) :
    S.InClass x (S.IS e) ↔ mem x c = true := ⟨ofClass h, toClass h⟩

theorem iext_iff {e : IRI} {n : Nm} (h : IS e = .nm n) (x y : E) :
    S.IEXT (S.IS e) x y ↔ extB x n y = true := by
  show IEXT (IS e) x y ↔ _; rw [h]; rfl

theorem nm_of_mem {d : E} {c : Nm} (h : mem d c = true)
    (hc : (memK .str c || memK .lang c || memK .dir c || memK .val c || memK .wit c) = false) :
    ∃ m, d = .nm m ∧ memN m c = true := by
  refine kind_split (P := fun d k => memK k c = true → ∃ m, d = .nm m ∧ memN m c = true) d
    (fun m hm => ⟨m, rfl, hm⟩) (fun k hk _ hm => ?_) h
  cases k <;> simp_all

/-- A row of Table 5.3, from the kinds of subjects and objects. -/
theorem vp {K : E → Prop} {e : IRI} {n cA cB : Nm} {A B : E → Prop} (hIS : IS e = .nm n)
    (hK : K (.nm n)) (hA : ∀ x, mem x cA = true → A x) (hB : ∀ y, mem y cB = true → B y)
    (h1 : (allK.all fun k => !subjR n k || memK k cA) = true := by decide +kernel)
    (h2 : (allK.all fun k => !objR n k || memK k cB) = true := by decide +kernel) :
    PropSub S K e A B := by
  refine ⟨by show K (IS e); rw [hIS]; exact hK, fun x y h => ?_⟩
  have o := over ((iext_iff hIS x y).1 h)
  have a1 := List.all_eq_true.1 h1 (kind x) (mem_allK _)
  have a2 := List.all_eq_true.1 h2 (kind y) (mem_allK _)
  simp only [o.1, o.2, Bool.not_true, Bool.false_or] at a1 a2
  exact ⟨hA x a1, hB y a2⟩

theorem iR (x : E) : S.IR x := trivial
theorem iP {x : E} (h : mem x .prop = true) : S.IP x := (mem_prop x).1 h

theorem univ_ok : Universe S where
  LV_IR := fun _ _ => trivial
  IX_IR := fun _ _ => trivial
  IC_IR := fun _ _ => trivial
  IC_ext := fun _ _ _ _ => trivial
  IDC_IC := fun d h => toClass IS_rdfs_Class (mem_sub (by decide +kernel) (ofClass IS_rdfs_Datatype h))
  IDC_ext := fun d x hd hx => by
    obtain ⟨m, rfl, hm⟩ := nm_of_mem (ofClass IS_rdfs_Datatype hd) (by decide)
    refine toClass IS_rdfs_Literal (mem_sub ?_ ((inClass_nm x m).1 hx))
    have : allNm.all (fun m => !memN m .dtc || clsSub m .lit) = true := by decide +kernel
    simpa [hm] using allNm_all.1 this m
  IP_IR := fun _ _ => trivial
  IP_ext := fun _ _ _ _ _ => ⟨trivial, trivial⟩
  IODP_IP := fun p h => by
    obtain ⟨m, rfl, hm⟩ := nm_of_mem (ofClass IS_DatatypeProperty h) (by decide)
    have : allNm.all (fun m => !memN m .odp || isProp m) = true := by decide +kernel
    exact (by simpa [hm] using allNm_all.1 this m : isProp m = true)
  IODP_ext := fun p x y hp h => by
    obtain ⟨m, rfl, hm⟩ := nm_of_mem (ofClass IS_DatatypeProperty hp) (by decide)
    refine ⟨trivial, toClass IS_rdfs_Literal ?_⟩
    change extB x m y = true at h
    have : m = .empty ∨ m = .topD := by revert hm; cases m <;> decide
    rcases this with rfl | rfl
    · simp [ext_empty] at h
    · exact (ext_topD x y).1 h
  IOXP_IP := fun p h => by
    obtain ⟨m, rfl, hm⟩ := nm_of_mem (ofClass IS_OntologyProperty h) (by decide)
    have : allNm.all (fun m => !memN m .odp || isProp m) = true := by decide +kernel
    exact (by simpa [hm] using allNm_all.1 this m : isProp m = true)
  IOXP_ext := fun _ x y _ _ => ⟨toClass IS_Ontology (mem_res x), toClass IS_Ontology (mem_res y)⟩
  IOAP_IP := fun p h => by
    obtain ⟨m, rfl, hm⟩ := nm_of_mem (ofClass IS_AnnotationProperty h) (by decide)
    have : allNm.all (fun m => !memN m .odp || isProp m) = true := by decide +kernel
    exact (by simpa [hm] using allNm_all.1 this m : isProp m = true)
  IOAP_ext := fun _ _ _ _ _ => ⟨trivial, trivial⟩

theorem isCls {e : IRI} {c : Nm} (h : IS e = .nm c) (hc : isClass c = true := by decide) :
    S.IC (S.IS e) :=
  toClass IS_rdfs_Class (by show mem (IS e) .cls = true; rw [h]; exact hc)

theorem subIP {e : IRI} {c : Nm} (h : IS e = .nm c) (hcl : isClass c = true := by decide)
    (hc : clsSub c .prop = true := by decide +kernel) : ClassSub S e S.IP :=
  ⟨isCls h hcl, fun _ hx => iP (mem_sub hc (ofClass h hx))⟩

theorem subIC {e : IRI} {c : Nm} (h : IS e = .nm c) (hcl : isClass c = true := by decide)
    (hc : clsSub c .cls = true := by decide +kernel) : ClassSub S e S.IC :=
  ⟨isCls h hcl, fun _ hx => toClass IS_rdfs_Class (mem_sub hc (ofClass h hx))⟩

theorem subIR {e : IRI} {c : Nm} (h : IS e = .nm c) (hcl : isClass c = true := by decide) :
    ClassSub S e S.IR :=
  ⟨isCls h hcl, fun _ _ => trivial⟩

theorem dt {e : IRI} {c : Nm} (h : IS e = .nm c) (hc : memN c .dtc = true := by decide)
    (hl : clsSub c .lit = true := by decide +kernel) :
    IDC S (S.IS e) ∧ ∀ x, S.InClass x (S.IS e) → LV S x :=
  ⟨toClass IS_rdfs_Datatype (by show mem (IS e) .dtc = true; rw [h]; exact hc),
    fun _ hx => toClass IS_rdfs_Literal (mem_sub hl (ofClass h hx))⟩

theorem vocabClasses_ok : VocabClasses S where
  allDifferent := subIR IS_AllDifferent
  allDisjointClasses := subIR IS_AllDisjointClasses
  allDisjointProperties := subIR IS_AllDisjointProperties
  annotation := subIR IS_Annotation
  annotationProperty := isCls IS_AnnotationProperty
  asymmetricProperty := subIP IS_AsymmetricProperty
  axiom_ := subIR IS_Axiom
  rdfsClass := isCls IS_rdfs_Class
  owlClass := ⟨isCls IS_Class, fun x => (class_iff IS_Class x).trans (class_iff IS_rdfs_Class x).symm⟩
  dataRange := ⟨isCls IS_DataRange,
    fun x => (class_iff IS_DataRange x).trans (class_iff IS_rdfs_Datatype x).symm⟩
  datatype := isCls IS_rdfs_Datatype
  datatypeProperty := isCls IS_DatatypeProperty
  deprecatedClass := subIC IS_DeprecatedClass
  deprecatedProperty := subIP IS_DeprecatedProperty
  functionalProperty := subIP IS_FunctionalProperty
  inverseFunctionalProperty := subIP IS_InverseFunctionalProperty
  irreflexiveProperty := subIP IS_IrreflexiveProperty
  literal := toClass IS_rdfs_Datatype (by show mem (IS rdfs.Literal) .dtc = true; rw [IS_rdfs_Literal]; rfl)
  namedIndividual := subIR IS_NamedIndividual
  negativePropertyAssertion := subIR IS_NegativePropertyAssertion
  nothing := ⟨isCls IS_Nothing, fun x => by
    rw [class_iff IS_Nothing, (nothing_iff .nothing rfl).2 rfl x]; simp⟩
  objectProperty := ⟨isCls IS_ObjectProperty, fun x => (class_iff IS_ObjectProperty x).trans (mem_prop x)⟩
  ontology := isCls IS_Ontology
  ontologyProperty := isCls IS_OntologyProperty
  property := ⟨isCls IS_rdf_Property, fun x => (class_iff IS_rdf_Property x).trans (mem_prop x)⟩
  reflexiveProperty := subIP IS_ReflexiveProperty
  resource := ⟨isCls IS_rdfs_Resource, fun x => by rw [class_iff IS_rdfs_Resource]; simp [mem_res]⟩
  restriction := subIC IS_Restriction
  symmetricProperty := subIP IS_SymmetricProperty
  thing := ⟨isCls IS_Thing, fun x => by rw [class_iff IS_Thing]; simp [mem_res]⟩
  transitiveProperty := subIP IS_TransitiveProperty
  datatypes := fun e he => by
    simp only [fullDatatypes, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact dt IS_xsd_string
    · exact dt IS_rdf_langString
    · exact dt IS_rdf_dirLangString
    · exact dt IS_nonNegativeInteger
    · exact dt IS_boolean

theorem vocabProps_ok : VocabProps S where
  allValuesFrom := vp (n := .empty) (cA := .cls) (cB := .cls) IS_allValuesFrom rfl
    (fun _ h => toClass IS_Restriction h) (fun _ h => toClass IS_rdfs_Class h)
  annotatedProperty := vp (n := .empty) (cA := .res) (cB := .res) IS_annotatedProperty rfl
    (fun _ _ => trivial) (fun _ _ => trivial)
  annotatedSource := vp (n := .empty) (cA := .res) (cB := .res) IS_annotatedSource rfl
    (fun _ _ => trivial) (fun _ _ => trivial)
  annotatedTarget := vp (n := .empty) (cA := .res) (cB := .res) IS_annotatedTarget rfl
    (fun _ _ => trivial) (fun _ _ => trivial)
  assertionProperty := vp (n := .asrt) (cA := .res) (cB := .prop) IS_assertionProperty rfl
    (fun _ h => toClass IS_NegativePropertyAssertion h) (fun _ h => iP h)
  backwardCompatibleWith := vp (n := .empty) (cA := .res) (cB := .res) IS_backwardCompatibleWith ⟨toClass IS_OntologyProperty rfl, toClass IS_AnnotationProperty rfl⟩
    (fun _ h => toClass IS_Ontology h) (fun _ h => toClass IS_Ontology h)
  cardinality := vp (n := .empty) (cA := .cls) (cB := .lit) IS_cardinality rfl
    (fun _ h => toClass IS_Restriction h) (fun _ h => toClass IS_nonNegativeInteger h)
  comment := vp (n := .empty) (cA := .res) (cB := .lit) IS_rdfs_comment (toClass IS_AnnotationProperty rfl)
    (fun _ _ => trivial) (fun _ h => toClass IS_rdfs_Literal h)
  complementOf := vp (n := .compl) (cA := .cls) (cB := .cls) IS_complementOf rfl
    (fun _ h => toClass IS_rdfs_Class h) (fun _ h => toClass IS_rdfs_Class h)
  datatypeComplementOf := vp (n := .empty) (cA := .dtc) (cB := .dtc) IS_datatypeComplementOf rfl
    (fun _ h => toClass IS_rdfs_Datatype h) (fun _ h => toClass IS_rdfs_Datatype h)
  deprecated := vp (n := .empty) (cA := .res) (cB := .res) IS_deprecated (toClass IS_AnnotationProperty rfl)
    (fun _ _ => trivial) (fun _ _ => trivial)
  differentFrom := vp (n := .diff) (cA := .res) (cB := .res) IS_differentFrom rfl
    (fun _ _ => trivial) (fun _ _ => trivial)
  disjointUnionOf := vp (n := .unionE) (cA := .cls) (cB := .odp) IS_disjointUnionOf rfl
    (fun _ h => toClass IS_rdfs_Class h) (fun _ h => toClass IS_rdf_List h)
  disjointWith := vp (n := .disj) (cA := .cls) (cB := .cls) IS_disjointWith rfl
    (fun _ h => toClass IS_rdfs_Class h) (fun _ h => toClass IS_rdfs_Class h)
  distinctMembers := vp (n := .resNil) (cA := .res) (cB := .odp) IS_distinctMembers rfl
    (fun _ h => toClass IS_AllDifferent h) (fun _ h => toClass IS_rdf_List h)
  equivalentClass := vp (n := .eqC) (cA := .cls) (cB := .cls) IS_equivalentClass rfl
    (fun _ h => toClass IS_rdfs_Class h) (fun _ h => toClass IS_rdfs_Class h)
  equivalentProperty := vp (n := .eqP) (cA := .prop) (cB := .prop) IS_equivalentProperty rfl
    (fun _ h => iP h) (fun _ h => iP h)
  hasKey := vp (n := .unionE) (cA := .cls) (cB := .odp) IS_hasKey rfl
    (fun _ h => toClass IS_rdfs_Class h) (fun _ h => toClass IS_rdf_List h)
  hasSelf := vp (n := .empty) (cA := .cls) (cB := .res) IS_hasSelf rfl
    (fun _ h => toClass IS_Restriction h) (fun _ _ => trivial)
  hasValue := vp (n := .empty) (cA := .cls) (cB := .res) IS_Owl_hasValue rfl
    (fun _ h => toClass IS_Restriction h) (fun _ _ => trivial)
  imports := vp (n := .empty) (cA := .res) (cB := .res) IS_imports (toClass IS_OntologyProperty rfl)
    (fun _ h => toClass IS_Ontology h) (fun _ h => toClass IS_Ontology h)
  incompatibleWith := vp (n := .empty) (cA := .res) (cB := .res) IS_incompatibleWith ⟨toClass IS_OntologyProperty rfl, toClass IS_AnnotationProperty rfl⟩
    (fun _ h => toClass IS_Ontology h) (fun _ h => toClass IS_Ontology h)
  intersectionOf := vp (n := .resNil) (cA := .cls) (cB := .odp) IS_intersectionOf rfl
    (fun _ h => toClass IS_rdfs_Class h) (fun _ h => toClass IS_rdf_List h)
  inverseOf := vp (n := .inv) (cA := .prop) (cB := .prop) IS_inverseOf rfl
    (fun _ h => iP h) (fun _ h => iP h)
  isDefinedBy := vp (n := .empty) (cA := .res) (cB := .res) IS_rdfs_isDefinedBy (toClass IS_AnnotationProperty rfl)
    (fun _ _ => trivial) (fun _ _ => trivial)
  label := vp (n := .empty) (cA := .res) (cB := .lit) IS_rdfs_label (toClass IS_AnnotationProperty rfl)
    (fun _ _ => trivial) (fun _ h => toClass IS_rdfs_Literal h)
  maxCardinality := vp (n := .maxCard) (cA := .cls) (cB := .lit) IS_maxCardinality rfl
    (fun _ h => toClass IS_Restriction h) (fun _ h => toClass IS_nonNegativeInteger h)
  maxQualifiedCardinality := vp (n := .empty) (cA := .cls) (cB := .lit) IS_maxQualifiedCardinality rfl
    (fun _ h => toClass IS_Restriction h) (fun _ h => toClass IS_nonNegativeInteger h)
  members := vp (n := .resNil) (cA := .res) (cB := .odp) IS_members rfl
    (fun _ _ => trivial) (fun _ h => toClass IS_rdf_List h)
  minCardinality := vp (n := .empty) (cA := .cls) (cB := .lit) IS_minCardinality rfl
    (fun _ h => toClass IS_Restriction h) (fun _ h => toClass IS_nonNegativeInteger h)
  minQualifiedCardinality := vp (n := .empty) (cA := .cls) (cB := .lit) IS_minQualifiedCardinality rfl
    (fun _ h => toClass IS_Restriction h) (fun _ h => toClass IS_nonNegativeInteger h)
  onClass := vp (n := .empty) (cA := .cls) (cB := .cls) IS_onClass rfl
    (fun _ h => toClass IS_Restriction h) (fun _ h => toClass IS_rdfs_Class h)
  onDataRange := vp (n := .empty) (cA := .cls) (cB := .dtc) IS_onDataRange rfl
    (fun _ h => toClass IS_Restriction h) (fun _ h => toClass IS_rdfs_Datatype h)
  onDatatype := vp (n := .empty) (cA := .dtc) (cB := .dtc) IS_onDatatype rfl
    (fun _ h => toClass IS_rdfs_Datatype h) (fun _ h => toClass IS_rdfs_Datatype h)
  oneOf := vp (n := .unionE) (cA := .cls) (cB := .odp) IS_oneOf rfl
    (fun _ h => toClass IS_rdfs_Class h) (fun _ h => toClass IS_rdf_List h)
  onProperty := vp (n := .resNil) (cA := .cls) (cB := .prop) IS_onProperty rfl
    (fun _ h => toClass IS_Restriction h) (fun _ h => iP h)
  onProperties := vp (n := .empty) (cA := .cls) (cB := .odp) IS_onProperties rfl
    (fun _ h => toClass IS_Restriction h) (fun _ h => toClass IS_rdf_List h)
  priorVersion := vp (n := .empty) (cA := .res) (cB := .res) IS_priorVersion ⟨toClass IS_OntologyProperty rfl, toClass IS_AnnotationProperty rfl⟩
    (fun _ h => toClass IS_Ontology h) (fun _ h => toClass IS_Ontology h)
  propertyChainAxiom := vp (n := .empty) (cA := .prop) (cB := .odp) IS_propertyChainAxiom rfl
    (fun _ h => iP h) (fun _ h => toClass IS_rdf_List h)
  propertyDisjointWith := vp (n := .pdisj) (cA := .prop) (cB := .prop) IS_propertyDisjointWith rfl
    (fun _ h => iP h) (fun _ h => iP h)
  qualifiedCardinality := vp (n := .empty) (cA := .cls) (cB := .lit) IS_qualifiedCardinality rfl
    (fun _ h => toClass IS_Restriction h) (fun _ h => toClass IS_nonNegativeInteger h)
  sameAs := vp (n := .sameAs) (cA := .res) (cB := .res) IS_Owl_sameAs rfl
    (fun _ _ => trivial) (fun _ _ => trivial)
  seeAlso := vp (n := .empty) (cA := .res) (cB := .res) IS_rdfs_seeAlso (toClass IS_AnnotationProperty rfl)
    (fun _ _ => trivial) (fun _ _ => trivial)
  someValuesFrom := vp (n := .empty) (cA := .cls) (cB := .cls) IS_someValuesFrom rfl
    (fun _ h => toClass IS_Restriction h) (fun _ h => toClass IS_rdfs_Class h)
  sourceIndividual := vp (n := .src) (cA := .res) (cB := .res) IS_sourceIndividual rfl
    (fun _ h => toClass IS_NegativePropertyAssertion h) (fun _ _ => trivial)
  targetIndividual := vp (n := .tgt) (cA := .res) (cB := .res) IS_targetIndividual rfl
    (fun _ h => toClass IS_NegativePropertyAssertion h) (fun _ _ => trivial)
  targetValue := vp (n := .tval) (cA := .res) (cB := .lit) IS_targetValue rfl
    (fun _ h => toClass IS_NegativePropertyAssertion h) (fun _ h => toClass IS_rdfs_Literal h)
  unionOf := vp (n := .unionE) (cA := .cls) (cB := .odp) IS_unionOf rfl
    (fun _ h => toClass IS_rdfs_Class h) (fun _ h => toClass IS_rdf_List h)
  versionInfo := vp (n := .empty) (cA := .res) (cB := .res) IS_versionInfo (toClass IS_AnnotationProperty rfl)
    (fun _ _ => trivial) (fun _ _ => trivial)
  versionIRI := vp (n := .empty) (cA := .res) (cB := .res) IS_versionIRI (toClass IS_OntologyProperty rfl)
    (fun _ h => toClass IS_Ontology h) (fun _ h => toClass IS_Ontology h)
  withRestrictions := vp (n := .empty) (cA := .dtc) (cB := .odp) IS_withRestrictions rfl
    (fun _ h => toClass IS_rdfs_Datatype h) (fun _ h => toClass IS_rdf_List h)
  bottomDataProperty := ⟨(by
      show S.InClass (IS bottomDataProperty) _; rw [IS_bottomDataProperty]
      exact toClass IS_DatatypeProperty rfl),
    fun x y h => by rw [iext_iff IS_bottomDataProperty, ext_empty] at h; cases h⟩
  bottomObjectProperty := ⟨by show S.IP (IS bottomObjectProperty); rw [IS_bottomObjectProperty]; rfl,
    fun x y h => by rw [iext_iff IS_bottomObjectProperty, ext_empty] at h; cases h⟩
  topDataProperty := ⟨(by
      show S.InClass (IS topDataProperty) _; rw [IS_topDataProperty]
      exact toClass IS_DatatypeProperty rfl),
    fun x y => by
      rw [iext_iff IS_topDataProperty, ext_topD]
      exact ⟨fun h => ⟨trivial, toClass IS_rdfs_Literal h⟩, fun h => ofClass IS_rdfs_Literal h.2⟩⟩
  topObjectProperty := ⟨by show S.IP (IS topObjectProperty); rw [IS_topObjectProperty]; rfl,
    fun x y => by rw [iext_iff IS_topObjectProperty]; simp [ext_top]⟩

/-! ## Rows on named elements -/

theorem sIC (x : E) : S.IC x ↔ ∃ n, x = .nm n ∧ isClass n = true := IC_iff x
theorem sIC_nm (n : Nm) : S.IC (.nm n) ↔ isClass n = true := by rw [sIC]; simp
theorem sIn (x : E) (n : Nm) : S.InClass x (.nm n) ↔ mem x n = true := inClass_nm x n
theorem sIP (x : E) : S.IP x ↔ ∃ n, x = .nm n ∧ isProp n = true := IP_iff x
theorem sIP_nm (n : Nm) : S.IP (.nm n) ↔ isProp n = true := Iff.rfl
theorem sIEXT (n : Nm) (x y : E) : S.IEXT (.nm n) x y ↔ extB x n y = true := Iff.rfl

theorem noExt {e : IRI} (h : IS e = .nm .empty) {x y : E} (hx : S.IEXT (S.IS e) x y) : False := by
  have := (iext_iff h x y).1 hx; simp [ext_empty] at this

/-- An "iff" row of a table on names. -/
theorem relRow {e : IRI} {n : Nm} (h : IS e = .nm n) (hg : grp n ≠ 0) {Φ : E → E → Prop}
    (hnm : ∀ a b, Φ a b → ∃ c d, a = .nm c ∧ b = .nm d)
    (hrel : ∀ c d, relN n c d = true ↔ Φ (.nm c) (.nm d)) (a b : E) :
    S.IEXT (S.IS e) a b ↔ Φ a b := by
  rw [iext_iff h, ext_rel hg, relE_iff]
  constructor
  · rintro ⟨c, d, rfl, rfl, hr⟩; exact (hrel c d).1 hr
  · intro hΦ
    obtain ⟨c, d, rfl, rfl⟩ := hnm a b hΦ
    exact ⟨c, d, rfl, rfl, (hrel c d).2 hΦ⟩

theorem nmIC {a b : E} (ha : S.IC a) (hb : S.IC b) : ∃ c d, a = .nm c ∧ b = .nm d := by
  obtain ⟨c, rfl, -⟩ := (sIC a).1 ha; obtain ⟨d, rfl, -⟩ := (sIC b).1 hb; exact ⟨c, d, rfl, rfl⟩

theorem nmIP {a b : E} (ha : S.IP a) (hb : S.IP b) : ∃ c d, a = .nm c ∧ b = .nm d := by
  obtain ⟨c, rfl, -⟩ := (sIP a).1 ha; obtain ⟨d, rfl, -⟩ := (sIP b).1 hb; exact ⟨c, d, rfl, rfl⟩

theorem IL_nni (k : Nat) : IL (nni k) = some (.num k) := by
  simp only [nni, IL]
  rw [if_neg (by decide), if_pos trivial]
  unfold nniVal
  rw [show (toString k).toNat? = some k from Nat.toNat?_repr k]
  simp

theorem nilClass {e : IRI} {n t : Nm} (h : IS e = .nm n) (hg : grp n ≠ 0)
    (hrel : ∀ a, relN n a .empty = (a == t)) {z : E} {P : Nm → Prop}
    (hP : ∀ c, isClass c = true → (P c ↔ c = t)) (ht : isClass t = true) :
    S.IEXT (S.IS e) z (.nm .empty) ↔ S.IC z ∧ ∃ c, z = .nm c ∧ P c := by
  rw [iext_iff h, ext_rel hg, relE_iff]
  constructor
  · rintro ⟨a, b, rfl, hb, hr⟩
    cases hb; rw [hrel] at hr; rw [beq_iff_eq] at hr; subst hr
    exact ⟨(sIC_nm _).2 ht, _, rfl, (hP _ ht).2 rfl⟩
  · rintro ⟨hz, c, rfl, hc⟩
    have hcl := (sIC_nm c).1 hz
    exact ⟨c, .empty, rfl, rfl, by rw [hrel, (hP c hcl).1 hc]; simp⟩

theorem boolean_ok : Boolean S where
  intersectionOf := fun z l cs hl => by
    obtain ⟨rfl, rfl⟩ := listOf hl
    rw [nilClass IS_intersectionOf (by decide) (fun a => by cases a <;> rfl)
      (P := fun c => ∀ x, mem x c = true) (fun c hc => res_iff c hc) rfl]
    constructor
    · rintro ⟨hz, c, rfl, hc⟩
      exact ⟨hz, by simp, fun y _ => by rw [sIn]; simp [hc y]⟩
    · rintro ⟨hz, -, h⟩
      obtain ⟨c, rfl, -⟩ := (sIC z).1 hz
      exact ⟨hz, c, rfl, fun x => (sIn x c).1 ((h x trivial).2 (by simp))⟩
  intersectionOfData := fun z l ds hd hl => absurd (listOf hl).1 hd
  unionOf := fun z l cs hl => by
    obtain ⟨rfl, rfl⟩ := listOf hl
    rw [nilClass IS_unionOf (by decide) (fun a => by cases a <;> rfl)
      (P := fun c => ∀ x, mem x c = false) (fun c hc => nothing_iff c hc) rfl]
    constructor
    · rintro ⟨hz, c, rfl, hc⟩
      exact ⟨hz, by simp, fun y => by rw [sIn]; simp [hc y]⟩
    · rintro ⟨hz, -, h⟩
      obtain ⟨c, rfl, -⟩ := (sIC z).1 hz
      refine ⟨hz, c, rfl, fun x => ?_⟩
      have := h x; rw [sIn] at this; simpa using this
  unionOfData := fun z l ds hd hl => absurd (listOf hl).1 hd
  complementOf := relRow IS_complementOf (by decide) (fun a b h => nmIC h.1 h.2.1) fun c d => by
    rw [compl_iff, sIC_nm, sIC_nm]
    simp only [sIn]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      forall_congr' fun x => by simp [iR]
  datatypeComplementOf := fun z d => by
    refine ⟨fun h => (noExt (e := datatypeComplementOf) IS_datatypeComplementOf h).elim, fun ⟨hz, hd, h⟩ => ?_⟩
    obtain ⟨a, rfl, ha⟩ := nm_of_mem (ofClass IS_rdfs_Datatype hz) (by decide)
    obtain ⟨b, rfl, hb⟩ := nm_of_mem (ofClass IS_rdfs_Datatype hd) (by decide)
    have h2 : (allK.all fun k => memK k a == (memK k .lit && !memK k b)) = true :=
      (all_mem fun k => memK k a == (memK k .lit && !memK k b)).1 fun x => by
        have := h x
        rw [sIn, show LV S x ↔ mem x .lit = true from class_iff IS_rdfs_Literal x, sIn] at this
        show (mem x a == (mem x .lit && !mem x b)) = true
        cases h1 : mem x a <;> cases h2 : mem x .lit <;> cases h3 : mem x b <;> simp_all
    have : allNm.all (fun a => allNm.all fun b => !(memN a .dtc && memN b .dtc) ||
        !allK.all fun k => memK k a == (memK k .lit && !memK k b)) = true := by decide +kernel
    have := allNm_all.1 (allNm_all.1 this a) b
    simp [ha, hb, h2] at this


theorem enumeration_ok : Enumeration S where
  oneOf := fun z l as hl => by
    obtain ⟨rfl, rfl⟩ := listOf hl
    rw [nilClass IS_oneOf (by decide) (fun a => by cases a <;> rfl)
      (P := fun c => ∀ x, mem x c = false) (fun c hc => nothing_iff c hc) rfl]
    constructor
    · rintro ⟨hz, c, rfl, hc⟩
      exact ⟨hz, fun y => by rw [sIn]; simp [hc y]⟩
    · rintro ⟨hz, h⟩
      obtain ⟨c, rfl, -⟩ := (sIC z).1 hz
      refine ⟨hz, c, rfl, fun x => ?_⟩
      have := h x; rw [sIn] at this; simpa using this
  oneOfData := fun z l vs hv hl => absurd (listOf hl).1 hv

theorem atMost_empty (x : E) (k : Nat) : AtMost S (.nm .empty) x k := by
  intro ys _ hy
  cases ys with
  | nil => simp
  | cons y _ =>
    have : extB x .empty y = true := hy y (by simp)
    simp [ext_empty] at this

theorem restrictions_ok : Restrictions S where
  someValuesFrom := fun _ _ _ h => (noExt (e := someValuesFrom) IS_someValuesFrom h).elim
  someValuesFromN := fun _ _ _ _ hl => by have := (listOf hl).1; simp at this
  allValuesFrom := fun _ _ _ h => (noExt (e := allValuesFrom) IS_allValuesFrom h).elim
  allValuesFromN := fun _ _ _ _ hl => by have := (listOf hl).1; simp at this
  hasValue := fun _ _ _ h => (noExt (e := Owl.hasValue) IS_Owl_hasValue h).elim
  hasSelf := fun _ _ _ h => (noExt (e := hasSelf) IS_hasSelf h).elim
  minCardinality := fun _ _ _ _ _ h => (noExt (e := minCardinality) IS_minCardinality h).elim
  maxCardinality := fun z k n p hn hm ho x => by
    have hm' := (iext_iff IS_maxCardinality z n).1 hm
    obtain ⟨rfl, rfl⟩ := (ext_maxCard z n).1 hm'
    have hk : k = 1 := by
      have : IL (nni k) = some (.num 1) := hn
      rw [IL_nni] at this; injection this with h; injection h
    subst hk
    have ho' := (iext_iff IS_onProperty _ p).1 ho
    rw [ext_rel (by decide), relE_iff] at ho'
    obtain ⟨a, b, ha, rfl, hr⟩ := ho'
    cases ha
    have hb : b = .empty := by revert hr; cases b <;> decide
    subst hb
    exact ⟨fun _ => ⟨trivial, atMost_empty x 1⟩, fun _ => (sIn x .res).2 (mem_res x)⟩
  cardinality := fun _ _ _ _ _ h => (noExt (e := cardinality) IS_cardinality h).elim
  minQCardClass := fun _ _ _ _ _ _ h => (noExt (e := minQualifiedCardinality) IS_minQualifiedCardinality h).elim
  minQCardData := fun _ _ _ _ _ _ h => (noExt (e := minQualifiedCardinality) IS_minQualifiedCardinality h).elim
  maxQCardClass := fun _ _ _ _ _ _ h => (noExt (e := maxQualifiedCardinality) IS_maxQualifiedCardinality h).elim
  maxQCardData := fun _ _ _ _ _ _ h => (noExt (e := maxQualifiedCardinality) IS_maxQualifiedCardinality h).elim
  qCardClass := fun _ _ _ _ _ _ h => (noExt (e := qualifiedCardinality) IS_qualifiedCardinality h).elim
  qCardData := fun _ _ _ _ _ _ h => (noExt (e := qualifiedCardinality) IS_qualifiedCardinality h).elim

theorem rdfsVocab_ok : RDFSVocab S where
  subClassOf := relRow IS_rdfs_subClassOf (by decide) (fun a b h => nmIC h.1 h.2.1) fun c d => by
    rw [subC_iff, sIC_nm, sIC_nm]; simp only [sIn]
  subPropertyOf := relRow IS_rdfs_subPropertyOf (by decide) (fun a b h => nmIP h.1 h.2.1)
    fun c d => by rw [subP_iff]; rfl
  domain := relRow IS_rdfs_domain (by decide)
    (fun a b h => by
      obtain ⟨c, rfl, -⟩ := (sIP a).1 h.1; obtain ⟨d, rfl, -⟩ := (sIC b).1 h.2.1
      exact ⟨c, d, rfl, rfl⟩)
    fun c d => by
      simp only [relN, Bool.and_eq_true, sIP_nm, sIC_nm, sIn, sIEXT]
      constructor
      · rintro ⟨⟨hc, hd⟩, h⟩; exact ⟨hc, hd, fun x y hx => dom_sound hc hd h hx⟩
      · rintro ⟨hc, hd, h⟩; exact ⟨⟨hc, hd⟩, dom_complete hc hd h⟩
  range := relRow IS_rdfs_range (by decide)
    (fun a b h => by
      obtain ⟨c, rfl, -⟩ := (sIP a).1 h.1; obtain ⟨d, rfl, -⟩ := (sIC b).1 h.2.1
      exact ⟨c, d, rfl, rfl⟩)
    fun c d => by
      simp only [relN, Bool.and_eq_true, sIP_nm, sIC_nm, sIn, sIEXT]
      constructor
      · rintro ⟨⟨hc, hd⟩, h⟩; exact ⟨hc, hd, fun x y hx => rng_sound hc hd h hx⟩
      · rintro ⟨hc, hd, h⟩; exact ⟨⟨hc, hd⟩, rng_complete hc hd h⟩

theorem equivalence_ok : Equivalence S where
  sameAs := fun x y => by rw [iext_iff IS_Owl_sameAs, ext_sameAs]; exact ⟨fun h => ⟨h, trivial⟩, And.left⟩
  differentFrom := fun x y => by
    rw [iext_iff IS_differentFrom, ext_diff]; exact ⟨fun h => ⟨h, trivial, trivial⟩, And.left⟩
  equivalentClass := relRow IS_equivalentClass (by decide) (fun a b h => nmIC h.1 h.2.1)
    fun c d => by rw [eqC_iff, sIC_nm, sIC_nm]; simp only [sIn]
  disjointWith := relRow IS_disjointWith (by decide) (fun a b h => nmIC h.1 h.2.1)
    fun c d => by rw [disj_iff, sIC_nm, sIC_nm]; simp only [sIn]
  equivalentProperty := relRow IS_equivalentProperty (by decide) (fun a b h => nmIP h.1 h.2.1)
    fun c d => by rw [eqP_iff]; rfl
  propertyDisjointWith := relRow IS_propertyDisjointWith (by decide) (fun a b h => nmIP h.1 h.2.1)
    fun c d => by rw [pdisj_iff]; rfl
  disjointUnionOf := fun c l cs hl => by
    obtain ⟨rfl, rfl⟩ := listOf hl
    rw [nilClass IS_disjointUnionOf (by decide) (fun a => by cases a <;> rfl)
      (P := fun c => ∀ x, mem x c = false) (fun c hc => nothing_iff c hc) rfl]
    constructor
    · rintro ⟨hz, c, rfl, hc⟩
      exact ⟨hz, by simp, fun y => by rw [sIn]; simp [hc y], List.Pairwise.nil⟩
    · rintro ⟨hz, -, h, -⟩
      obtain ⟨c, rfl, -⟩ := (sIC c).1 hz
      refine ⟨hz, c, rfl, fun x => ?_⟩
      have := h x; rw [sIn] at this; simpa using this

theorem members_res : S.IEXT (S.IS members) (.nm .res) (.nm .empty) := by
  rw [iext_iff IS_members, ext_rel (by decide)]; rfl

theorem distinct_res : S.IEXT (S.IS distinctMembers) (.nm .res) (.nm .empty) := by
  rw [iext_iff IS_distinctMembers, ext_rel (by decide)]; rfl

theorem nary_ok : NAry S where
  allDifferentMembers := fun _ _ _ hl _ _ => by rw [(listOf hl).1]; exact List.nodup_nil
  allDifferentMembers_ex := fun _ _ hl _ => by
    rw [(listOf hl).2]; exact ⟨.nm .res, trivial, toClass IS_AllDifferent rfl, members_res⟩
  allDifferentDistinct := fun _ _ _ hl _ _ => by rw [(listOf hl).1]; exact List.nodup_nil
  allDifferentDistinct_ex := fun _ _ hl _ => by
    rw [(listOf hl).2]; exact ⟨.nm .res, trivial, toClass IS_AllDifferent rfl, distinct_res⟩
  allDisjointClasses := fun _ _ _ hl _ _ => by rw [(listOf hl).1]; simp
  allDisjointClasses_ex := fun _ _ hl _ _ => by
    rw [(listOf hl).2]; exact ⟨.nm .res, trivial, toClass IS_AllDisjointClasses rfl, members_res⟩
  allDisjointProperties := fun _ _ _ hl _ _ => by rw [(listOf hl).1]; simp
  allDisjointProperties_ex := fun _ _ hl _ _ => by
    rw [(listOf hl).2]; exact ⟨.nm .res, trivial, toClass IS_AllDisjointProperties rfl, members_res⟩

theorem chains_ok : Chains S where
  propertyChainAxiom := fun _ _ _ hp hl => absurd (listOf hl).1 hp

theorem inverse_ok : Inverse S where
  inverseOf := relRow IS_inverseOf (by decide) (fun a b h => nmIP h.1 h.2.1)
    fun c d => by rw [inv_iff]; rfl

/-- A characteristic row, from the table of its flag. -/
theorem charRow {e : IRI} {c : Nm} (h : IS e = .nm c) (flag : Nm → Bool)
    (hm : ∀ n, memN n c = flag n) (hk : (memK .str c || memK .lang c || memK .dir c ||
      memK .val c || memK .wit c) = false) (hcl : allNm.all (fun n => isProp n || !flag n) = true)
    (F : E → Prop) (hF : ∀ n, isProp n = true → (flag n = true ↔ F (.nm n))) (p : E) :
    S.InClass p (S.IS e) ↔ S.IP p ∧ F p := by
  rw [class_iff h]
  constructor
  · intro hp
    obtain ⟨n, rfl, hn⟩ := nm_of_mem hp hk
    rw [hm] at hn
    have hpn : isProp n = true := by
      have := allNm_all.1 hcl n; simpa [hn] using this
    exact ⟨hpn, (hF n hpn).1 hn⟩
  · rintro ⟨hp, hf⟩
    obtain ⟨n, rfl, hn⟩ := (sIP p).1 hp
    show memN n c = true
    rw [hm]; exact (hF n hn).2 hf

theorem ir_row (n : Nm) (hn : isProp n = true) :
    irrB n = true ↔ ∀ x, ¬ S.IEXT (.nm n) x x := by
  rw [ir_iff n hn]
  constructor
  · intro h x hx
    have := h x
    rw [show extB x n x = true from hx] at this
    cases this
  · intro h x
    cases hx : extB x n x
    · rfl
    · exact absurd hx (h x)

theorem as_row (n : Nm) (hn : isProp n = true) :
    asymB n = true ↔ ∀ x y, S.IEXT (.nm n) x y → ¬ S.IEXT (.nm n) y x := by
  rw [as_iff n hn]
  constructor
  · intro h x y hx hy
    have := h x y hx
    rw [show extB y n x = true from hy] at this
    cases this
  · intro h x y hx
    cases hy : extB y n x
    · rfl
    · exact absurd hy (h x y hx)

theorem characteristics_ok : Characteristics S where
  functional := charRow IS_FunctionalProperty funB (fun _ => rfl) rfl (by decide +kernel) _
    fun n hn => fn_iff n hn
  inverseFunctional := charRow IS_InverseFunctionalProperty ifunB (fun _ => rfl) rfl
    (by decide +kernel) _ fun n hn => ifn_iff n hn
  reflexive := charRow IS_ReflexiveProperty reflB (fun _ => rfl) rfl (by decide +kernel) _
    fun n hn => (rf_iff n hn).trans ⟨fun h x _ => h x, fun h x => h x trivial⟩
  irreflexive := charRow IS_IrreflexiveProperty irrB (fun _ => rfl) rfl (by decide +kernel) _
    fun n hn => ir_row n hn
  symmetric := charRow IS_SymmetricProperty symB (fun _ => rfl) rfl (by decide +kernel) _
    fun n hn => sy_iff n hn
  asymmetric := charRow IS_AsymmetricProperty asymB (fun _ => rfl) rfl (by decide +kernel) _
    fun n hn => as_row n hn
  transitive := charRow IS_TransitiveProperty transB (fun _ => rfl) rfl (by decide +kernel) _
    fun n hn => tr_iff n hn

theorem keys_ok : Keys S where
  hasKey := fun c l ps hl => by
    obtain ⟨rfl, rfl⟩ := listOf hl
    rw [nilClass (t := .nothing) IS_hasKey (by decide) (fun a => by cases a <;> rfl)
      (P := fun c => ∀ x y, mem x c = true → mem y c = true → x = y)
      (fun c hc => ⟨fun h => Classical.byContradiction fun hn => by
          obtain ⟨x, y, hxy, hx, hy⟩ := two_inst c hc hn
          exact hxy (h x y hx hy),
        fun h => by subst h; intro x y hx; rw [(nothing_iff .nothing rfl).2 rfl x] at hx; cases hx⟩) rfl]
    constructor
    · rintro ⟨hz, c, rfl, hc⟩
      exact ⟨hz, by simp, fun x y hx hy _ => hc x y ((sIn x c).1 hx) ((sIn y c).1 hy)⟩
    · rintro ⟨hz, -, h⟩
      obtain ⟨c, rfl, -⟩ := (sIC c).1 hz
      exact ⟨hz, c, rfl, fun x y hx hy => h x y ((sIn x c).2 hx) ((sIn y c).2 hy) (by simp)⟩

theorem npa_ok : NPA S where
  individual := fun z a p b hs ha ht => by
    have hs' := (ext_src _ _).1 ((iext_iff IS_sourceIndividual z a).1 hs)
    have ha' := (ext_asrt _ _).1 ((iext_iff IS_assertionProperty z p).1 ha)
    have ht' := (ext_tgt _ _).1 ((iext_iff IS_targetIndividual z b).1 ht)
    obtain ⟨a1, m1, b1, rfl, rfl, -, -⟩ := hs'
    obtain ⟨a2, m2, b2, h2, rfl, -, hn⟩ := ha'
    obtain ⟨a3, m3, b3, h3, rfl, -, -⟩ := ht'
    cases h2; cases h3
    intro h; change extB _ _ _ = true at h; rw [hn] at h; cases h
  individual_ex := fun a p b _ hp _ hn => by
    obtain ⟨m, rfl, hm⟩ := (sIP p).1 hp
    have hn' : extB a m b = false := by cases h : extB a m b; rfl; exact absurd h hn
    refine ⟨.w a (.nm m) b, trivial, ?_, ?_, ?_⟩
    · rw [iext_iff IS_sourceIndividual, ext_src]; exact ⟨a, m, b, rfl, rfl, hm, hn'⟩
    · rw [iext_iff IS_assertionProperty, ext_asrt]; exact ⟨a, m, b, rfl, rfl, hm, hn'⟩
    · rw [iext_iff IS_targetIndividual, ext_tgt]; exact ⟨a, m, b, rfl, rfl, hm, hn'⟩
  value := fun z a p v hs ha ht => by
    have hs' := (ext_src _ _).1 ((iext_iff IS_sourceIndividual z a).1 hs)
    have ha' := (ext_asrt _ _).1 ((iext_iff IS_assertionProperty z p).1 ha)
    have ht' := (ext_tval _ _).1 ((iext_iff IS_targetValue z v).1 ht)
    obtain ⟨a1, m1, b1, rfl, rfl, -, -⟩ := hs'
    obtain ⟨a2, m2, b2, h2, rfl, -, -⟩ := ha'
    obtain ⟨a3, b3, h3, rfl, -⟩ := ht'
    cases h2; cases h3
    refine ⟨toClass IS_DatatypeProperty rfl, fun h => ?_⟩
    change extB _ _ _ = true at h; simp [ext_empty] at h
  value_ex := fun a p v _ hp hv hn => by
    obtain ⟨m, rfl, hm⟩ := nm_of_mem (ofClass IS_DatatypeProperty hp) (by decide)
    have : m = .empty ∨ m = .topD := by revert hm; cases m <;> decide
    rcases this with rfl | rfl
    · refine ⟨.w a (.nm .empty) v, trivial, ?_, ?_, ?_⟩
      · rw [iext_iff IS_sourceIndividual, ext_src]; exact ⟨a, .empty, v, rfl, rfl, rfl, ext_empty a v⟩
      · rw [iext_iff IS_assertionProperty, ext_asrt]
        exact ⟨a, .empty, v, rfl, rfl, rfl, ext_empty a v⟩
      · rw [iext_iff IS_targetValue, ext_tval]
        exact ⟨a, v, rfl, rfl, ofClass IS_rdfs_Literal hv⟩
    · exact absurd ((ext_topD a v).2 (ofClass IS_rdfs_Literal hv)) hn

theorem numbers_ok : Numbers S where
  nni_def := fun k => ⟨.num k, IL_nni k⟩
  nni_inj := fun k k' n h h' => by
    have h1 : IL (nni k) = some n := h; have h2 : IL (nni k') = some n := h'
    rw [IL_nni] at h1 h2; rw [← h2] at h1; injection h1 with h1; injection h1
  true_def := ⟨.tru, by show IL boolTrue = _; simp [boolTrue, IL]; decide⟩
  true_ne := fun k t n ht hn => by
    have h1 : IL boolTrue = some t := ht; have h2 : IL (nni k) = some n := hn
    rw [IL_nni] at h2
    have : IL boolTrue = some .tru := by simp [boolTrue, IL]; decide
    rw [this] at h1; injection h1 with h1; injection h2 with h2; subst h1 h2; simp
  apart := fun l k n hl hn => by
    have h0 : IL l = some n := hn
    have hb : IL boolTrue = some .tru := by simp [boolTrue, IL]; decide
    have key : ∀ v, (v = E.tru ∨ ∃ k, v = E.num k) → IL l ≠ some v := by
      rintro v hv h
      cases l with
      | typed s dt =>
        simp only [Literal.IsRecognized] at hl; subst hl
        simp only [IL, ite_true, strVal] at h
        split at h
        · simp at h; subst h; simp at hv
        · simp at h
      | lang s t => simp [IL] at h; subst h; simp at hv
      | dirLang s t d => simp [IL] at h; subst h; simp at hv
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h' : IL (nni k) = some n := h
      rw [IL_nni] at h'; injection h' with h'; subst h'
      exact key _ (.inr ⟨k, rfl⟩) h0
    · have h' : IL boolTrue = some n := h
      rw [hb] at h'; injection h' with h'; subst h'
      exact key _ (.inl rfl) h0


/-- An IRI triple holds, read off the tables. -/
noncomputable def holdsB (a : IRI × IRI × IRI) : Bool :=
  match IS a.2.1 with
  | .nm n => isProp n && extB (IS a.1) n (IS a.2.2)
  | _ => false

theorem holds_of (a : IRI × IRI × IRI) (h : holdsB a = true) : S.HoldsIRI a := by
  unfold holdsB at h
  split at h
  · next n hn =>
    simp only [Bool.and_eq_true] at h
    show IP (IS a.2.1) ∧ IEXT (IS a.2.1) (IS a.1) (IS a.2.2)
    rw [hn]; exact h
  · cases h

theorem mem_strC (x : E) : mem x .strC = true ↔ ∃ s, strVal s = some x := by
  cases x with
  | nm n => simp only [mem_nm, strVal]; constructor
            · intro h; exfalso; revert h; cases n <;> decide
            · rintro ⟨s, hs⟩; split at hs <;> simp at hs
  | str s =>
    simp only [mem, kind, strVal]
    constructor
    · intro h; split at h
      · exact ⟨s, by simp [*]⟩
      · simp [memK] at h
    · rintro ⟨s', hs⟩; split at hs
      · simp at hs; subst hs; simp [*, memK]
      · simp at hs
  | lang s t => simp only [mem, kind, strVal]; constructor
                · intro h; split at h <;> simp [memK] at h
                · rintro ⟨s', hs⟩; split at hs <;> simp at hs
  | dir s t d => simp only [mem, kind, strVal]; constructor
                 · intro h; split at h <;> simp [memK] at h
                 · rintro ⟨s', hs⟩; split at hs <;> simp at hs
  | num k => simp only [mem, kind, strVal, memK]; constructor
             · intro h; simp at h
             · rintro ⟨s', hs⟩; split at hs <;> simp at hs
  | tru => simp only [mem, kind, strVal, memK]; constructor
           · intro h; simp at h
           · rintro ⟨s', hs⟩; split at hs <;> simp at hs
  | w a p b => simp only [mem, kind, strVal, memK]; constructor
               · intro h; simp at h
               · rintro ⟨s', hs⟩; split at hs <;> simp at hs

theorem mem_langC (x : E) : mem x .langC = true ↔ ∃ s t : String, x = .lang s t.toLower := by
  cases x with
  | nm n => simp only [mem_nm]; constructor
            · intro h; exfalso; revert h; cases n <;> decide
            · rintro ⟨s, t, h⟩; cases h
  | lang s t =>
    simp only [mem, kind]
    constructor
    · intro h; split at h
      · next ht => obtain ⟨t', rfl⟩ := ht; exact ⟨s, t', rfl⟩
      · simp [memK] at h
    · rintro ⟨s', t', h⟩; injection h with h1 h2; subst h1 h2
      rw [if_pos ⟨t', rfl⟩]; rfl
  | str s => simp only [mem, kind]; constructor
             · intro h; split at h <;> simp [memK] at h
             · rintro ⟨_, _, h⟩; cases h
  | dir s t d => simp only [mem, kind]; constructor
                 · intro h; split at h <;> simp [memK] at h
                 · rintro ⟨_, _, h⟩; cases h
  | num k => simp [mem, kind, memK]
  | tru => simp [mem, kind, memK]
  | w a p b => simp [mem, kind, memK]

theorem mem_dirC (x : E) : mem x .dirC = true ↔
    ∃ (s t : String) (d : Direction), x = .dir s t.toLower d := by
  cases x with
  | nm n => simp only [mem_nm]; constructor
            · intro h; exfalso; revert h; cases n <;> decide
            · rintro ⟨s, t, d, h⟩; cases h
  | dir s t d =>
    simp only [mem, kind]
    constructor
    · intro h; split at h
      · next ht => obtain ⟨t', rfl⟩ := ht; exact ⟨s, t', d, rfl⟩
      · simp [memK] at h
    · rintro ⟨s', t', d', h⟩; injection h with h1 h2 h3; subst h1 h2 h3
      rw [if_pos ⟨t', rfl⟩]; rfl
  | str s => simp only [mem, kind]; constructor
             · intro h; split at h <;> simp [memK] at h
             · rintro ⟨_, _, _, h⟩; cases h
  | lang s t => simp only [mem, kind]; constructor
                · intro h; split at h <;> simp [memK] at h
                · rintro ⟨_, _, _, h⟩; cases h
  | num k => simp [mem, kind, memK]
  | tru => simp [mem, kind, memK]
  | w a p b => simp [mem, kind, memK]

theorem rdf_ok : RDFConditions fullModel where
  IP_iff := fun x => (mem_prop x).symm.trans (class_iff IS_rdf_Property x).symm
  string_class := fun x => (class_iff IS_xsd_string x).trans (mem_strC x)
  langString_class := fun x => (class_iff IS_rdf_langString x).trans (mem_langC x)
  dirLangString_class := fun x => (class_iff IS_rdf_dirLangString x).trans (mem_dirC x)
  axioms := by
    have : rdfAxioms.all holdsB = true := by decide +kernel
    intro a ha; exact holds_of a (List.all_eq_true.1 this a ha)
  axioms_member := fun n => by
    apply holds_of; unfold holdsB; simp only [IS_member, IS_rdf_type, IS_rdf_Property]; decide

theorem rdfs_ok : RDFSConditions fullModel where
  resource := fun x => ⟨fun _ => trivial, fun _ => toClass IS_rdfs_Resource (mem_res x)⟩
  langString_ext := fun x => (class_iff IS_rdf_langString x).trans <| (mem_langC x).trans
    ⟨fun ⟨s, t, h⟩ => ⟨s, t, h ▸ rfl⟩, fun ⟨s, t, h⟩ => ⟨s, t, by injection h with h; exact h.symm⟩⟩
  dirLangString_ext := fun x => (class_iff IS_rdf_dirLangString x).trans <| (mem_dirC x).trans
    ⟨fun ⟨s, t, d, h⟩ => ⟨s, t, d, h ▸ rfl⟩,
     fun ⟨s, t, d, h⟩ => ⟨s, t, d, by injection h with h; exact h.symm⟩⟩
  string_ext := fun x => (class_iff IS_xsd_string x).trans (mem_strC x)
  datatypes := ⟨toClass IS_rdfs_Datatype (show mem (IS xsd.string) .dtc = true by rw [IS_xsd_string]; rfl),
    toClass IS_rdfs_Datatype (show mem (IS rdf.langString) .dtc = true by rw [IS_rdf_langString]; rfl),
    toClass IS_rdfs_Datatype (show mem (IS rdf.dirLangString) .dtc = true by rw [IS_rdf_dirLangString]; rfl)⟩
  domain := fun x y u v h hu => ((rdfsVocab_ok.domain x y).1 h).2.2 u v hu
  range := fun x y u v h hu => ((rdfsVocab_ok.range x y).1 h).2.2 u v hu
  subProp_refl := fun x hx => (rdfsVocab_ok.subPropertyOf x x).2 ⟨hx, hx, fun _ _ h => h⟩
  subProp_trans := fun x y z h1 h2 => by
    obtain ⟨hx, -, h1⟩ := (rdfsVocab_ok.subPropertyOf x y).1 h1
    obtain ⟨-, hz, h2⟩ := (rdfsVocab_ok.subPropertyOf y z).1 h2
    exact (rdfsVocab_ok.subPropertyOf x z).2 ⟨hx, hz, fun u v h => h2 u v (h1 u v h)⟩
  subProp_ext := fun x y h => (rdfsVocab_ok.subPropertyOf x y).1 h
  class_resource := fun x hx => (rdfsVocab_ok.subClassOf x _).2
    ⟨hx, toClass IS_rdfs_Class (show mem (IS rdfs.Resource) .cls = true by rw [IS_rdfs_Resource]; rfl),
     fun u _ => toClass IS_rdfs_Resource (mem_res u)⟩
  subClass_refl := fun x hx => (rdfsVocab_ok.subClassOf x x).2 ⟨hx, hx, fun _ h => h⟩
  subClass_trans := fun x y z h1 h2 => by
    obtain ⟨hx, -, h1⟩ := (rdfsVocab_ok.subClassOf x y).1 h1
    obtain ⟨-, hz, h2⟩ := (rdfsVocab_ok.subClassOf y z).1 h2
    exact (rdfsVocab_ok.subClassOf x z).2 ⟨hx, hz, fun u h => h2 u (h1 u h)⟩
  subClass_ext := fun x y h => (rdfsVocab_ok.subClassOf x y).1 h
  cmp := fun x hx => by
    obtain ⟨m, rfl, hm⟩ := nm_of_mem (ofClass IS_rdfs_ContainerMembershipProperty hx) (by decide)
    have hp : isProp m = true := by
      have : allNm.all (fun m => !memN m .odp || isProp m) = true := by decide +kernel
      simpa [hm] using allNm_all.1 this m
    refine (rdfsVocab_ok.subPropertyOf _ _).2 ⟨hp, ?_, fun u v _ => ?_⟩
    · show IP (IS rdfs.member); rw [IS_rdfs_member]; rfl
    · show IEXT (IS rdfs.member) u v; rw [IS_rdfs_member]; exact ext_top u v
  datatype_literal := fun x hx => by
    obtain ⟨m, rfl, hm⟩ := nm_of_mem (ofClass IS_rdfs_Datatype hx) (by decide)
    have : allNm.all (fun m => !memN m .dtc || (isClass m && clsSub m .lit)) = true := by
      decide +kernel
    have h2 : isClass m = true ∧ clsSub m .lit = true := by simpa [hm] using allNm_all.1 this m
    exact (rdfsVocab_ok.subClassOf _ _).2 ⟨(sIC_nm m).2 h2.1,
      toClass IS_rdfs_Class (show mem (IS rdfs.Literal) .cls = true by rw [IS_rdfs_Literal]; rfl),
      fun u hu => toClass IS_rdfs_Literal (mem_sub h2.2 ((sIn u m).1 hu))⟩
  proposition := fun x y z _ _ _ => toClass IS_rdfs_Proposition (mem_res _)
  axioms := by
    have : rdfsAxioms.all holdsB = true := by decide +kernel
    intro a ha; exact holds_of a (List.all_eq_true.1 this a ha)
  axioms_member := fun n => by
    refine ⟨holds_of _ ?_, holds_of _ ?_, holds_of _ ?_⟩ <;> unfold holdsB <;>
      simp only [IS_member, IS_rdf_type, IS_rdfs_domain, IS_rdfs_range, IS_rdfs_Resource,
        IS_rdfs_ContainerMembershipProperty] <;> decide

/-! ## The model, a satisfied graph and a non-entailment -/

-- @tg: verifies:: [[openspec:owl-rl#Full OWL non-vacuity#A model of the full conditions]] {level: unit}
/-- The model is an interpretation of the full OWL 2 RDF-Based conditions. -/
theorem fullModel_isOWLFull : fullModel.IsOWLFull :=
  ⟨⟨rdf_ok, rdfs_ok⟩,
   { univ := univ_ok, vocabClasses := vocabClasses_ok, vocabProps := vocabProps_ok,
     boolean := boolean_ok, enumeration := enumeration_ok, restrictions := restrictions_ok,
     rdfsVocab := rdfsVocab_ok, equivalence := equivalence_ok, nary := nary_ok,
     chains := chains_ok, inverse := inverse_ok, characteristics := characteristics_ok,
     keys := keys_ok, npa := npa_ok, numbers := numbers_ok }⟩

private def T (s p o : IRI) : Triple := ⟨.iri s, .iri p, .iri o⟩

/-- A graph that uses the vocabulary the model merges: `owl:sameAs`, `owl:inverseOf`, an empty
`owl:unionOf`, and an `owl:maxCardinality` restriction on `owl:Thing`. -/
def sample : Graph := Graph.ofList
  [ T exA Owl.sameAs exA, T exP inverseOf exP, T Nothing unionOf rdf.nil,
    ⟨.iri Thing, .iri maxCardinality, .lit (nni 1)⟩, T Thing onProperty exP ]

theorem holdsT {s p o : IRI} (A : BlankNode → fullModel.Dom) (h : holdsB (s, p, o) = true) :
    fullModel.Holds A (T s p o) :=
  (S.holds_iri_iff A s p o).2 (holds_of _ h)

-- @tg: verifies:: [[openspec:owl-rl#Full OWL non-vacuity#A model of the full conditions]] {level: unit}
/-- The model satisfies `sample`. -/
theorem fullModel_sample : fullModel.IsOWLFull ∧ fullModel.Satisfies sample := by
  refine ⟨fullModel_isOWLFull, fun _ => .tru, fun _ => trivial, fun t ht => ?_⟩
  simp only [sample, Graph.mem_ofList, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact holdsT _ (by decide +kernel)
  · exact holdsT _ (by decide +kernel)
  · exact holdsT _ (by decide +kernel)
  · refine ⟨.nm .res, .nm .maxCard, .num 1, ?_, ?_, ?_, rfl, ?_⟩
    · show some (IS Thing) = _; rw [IS_Thing]; rfl
    · show some (IS maxCardinality) = _; rw [IS_maxCardinality]; rfl
    · exact IL_nni 1
    · show extB (.nm .res) .maxCard (.num 1) = true; exact (ext_maxCard _ _).2 ⟨rfl, rfl⟩
  · exact holdsT _ (by decide +kernel)

-- @tg: verifies:: [[openspec:owl-rl#Full OWL non-vacuity#A non-entailment under the full conditions]] {level: unit}
/-- `{ex:a rdf:type ex:C} ⊭ {ex:a owl:sameAs ex:b}` under the full conditions: in the model
`ex:a` is in `ex:C` and is not `ex:b`. -/
theorem not_full_entails :
    ¬ (Graph.ofList [⟨.iri exA, .iri rdf.type, .iri exC⟩]).OWLFullEntails
      (Graph.ofList [⟨.iri exA, .iri Owl.sameAs, .iri exB⟩]) := fun h => by
  have hg : fullModel.Satisfies (Graph.ofList [⟨.iri exA, .iri rdf.type, .iri exC⟩]) :=
    ⟨fun _ => .tru, fun _ => trivial, fun t ht => by
      rw [Graph.mem_ofList, List.mem_singleton] at ht; subst ht
      exact holdsT _ (by decide +kernel)⟩
  obtain ⟨A, -, hA⟩ := h fullModel fullModel_isOWLFull hg
  have := (S.holds_iri_iff A exA Owl.sameAs exB).1
    (hA _ (Graph.mem_ofList.2 (List.mem_singleton.2 rfl))) |>.2
  have h2 : IS exA = IS exB := (ext_sameAs _ _).1 ((iext_iff IS_Owl_sameAs _ _).1 this)
  rw [IS_exA, IS_exB] at h2
  cases h2

end LeanRDF.Owl.Tests.FullModel
