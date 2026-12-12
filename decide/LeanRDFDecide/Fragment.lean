import LeanRDFDecide.Decide

/-!
# The decidable fragment

`Fragment r g q` is the conjunction of eleven conditions, D1 to D11, on which
`decideEntailment r g q` is never UNKNOWN (`decideEntailment_complete`). Each is decidable, and
`fragmentFailure` names the first that fails. Each condition is traced, in the design of
`add-rdfs-decision-procedure`, to the simplification or model feature that needs it. D9 reads
the closure `C_g`, D8 the closure `C_m` with the seeds, and D11 both; the procedure computes
them anyway.
-/

namespace LeanRDF.Decide

open Vocab Model Canonical

/-- The positions of the triples of a graph. -/
def positions (g : Graph) : List Term := g.toList.flatMap fun t => [t.s, t.p, t.o]

/-- The atoms of a graph: its IRIs, blank nodes and literals, at any depth. -/
def graphAtoms (g : Graph) : List Term := (positions g).flatMap atoms

/-- The IRIs of a graph. -/
def atomIris (g : Graph) : List IRI := (graphAtoms g).filterMap fun | .iri i => some i | _ => none

/-- The literals of a graph. -/
def atomLits (g : Graph) : List Literal := (graphAtoms g).filterMap fun | .lit l => some l | _ => none

/-- The IRIs of the axiomatic triples of `rdfsRules`. -/
def axiomIris : List IRI :=
  (Semantics.rdfAxioms ++ Semantics.rdfsAxioms ++ Semantics.datatypeAxioms).flatMap
    fun a => [a.1, a.2.1, a.2.2]

/-- An IRI of the `rdf:` or `rdfs:` namespace. -/
def isVocab (i : IRI) : Bool := i.val.startsWith rdfNS || i.val.startsWith rdfsNS

/-- The prefix of the representative terms. -/
def repPrefix : String := "urn:leanrdf:model:"

/-- The lexical form of a literal. -/
def _root_.LeanRDF.Literal.lex : Literal → String
  | .typed s _ | .lang s _ | .dirLang s _ _ => s

/-- A language tag, if the literal has one. -/
def _root_.LeanRDF.Literal.tag? : Literal → Option String
  | .lang _ t | .dirLang _ t _ => some t
  | _ => none

/-- An ill-typed `xsd:string` literal. -/
def illTypedLit : Literal → Bool
  | .typed s dt => dt == xsd.string && !Xsd.isStringLexical s
  | _ => false

/-- D1, simple: every triple of the query is well-formed. -/
def D1 (r : CRegime) (q : Graph) : Prop := r = .simple → ∀ t ∈ q.toList, t.WellFormed

/-- D2: no triple term occurs in the data or the query. -/
def D2 (g q : Graph) : Prop := g.Basic ∧ q.Basic

/-- D3: every language tag of the data and the query is lowercase. -/
def D3 (g q : Graph) : Prop :=
  ∀ l ∈ atomLits g ++ atomLits q, ∀ t, l.tag? = some t → t.toLower = t

/-- D4: no IRI or lexical form of the data or the query is a representative. -/
def D4 (g q : Graph) : Prop :=
  (∀ i ∈ atomIris g ++ atomIris q, ¬ i.val.startsWith repPrefix ∧ i ≠ repCmp) ∧
    ∀ l ∈ atomLits g ++ atomLits q, ¬ (Literal.lex l).startsWith repPrefix

/-- D5, rdf and rdfs: every IRI of the data or the query in `rdf:_` is some `rdf:_n`, `n ≥ 1`,
and the predicate of a triple of the data. -/
def D5 (r : CRegime) (g q : Graph) : Prop :=
  r ≠ .simple → ∀ i ∈ atomIris g ++ atomIris q, isMemberIri i = true →
    (containerIndex? i).isSome ∧ ∃ t ∈ g.toList, t.p = .iri i

/-- D6, rdf and rdfs: every literal of the data or the query is the object of a triple of the
data. -/
def D6 (r : CRegime) (g q : Graph) : Prop :=
  r ≠ .simple → ∀ l ∈ atomLits g ++ atomLits q, ∃ t ∈ g.toList, t.o = .lit l

/-- D7, rdfs: every IRI of the query occurs in the data or in an axiomatic triple. -/
def D7 (r : CRegime) (g q : Graph) : Prop :=
  r = .rdfs → ∀ i ∈ atomIris q, i ∈ atomIris g ∨ i ∈ axiomIris

/-- The class of literals of a recognized datatype. -/
def datatypeOk (D : IRI) (x : Term) : Bool :=
  match x with
  | .lit (.typed _ dt) => D == xsd.string && dt == xsd.string
  | .lit (.lang _ _) => D == rdf.langString
  | .lit (.dirLang _ _ _) => D == rdf.dirLangString
  | _ => false

/-- D8, rdf and rdfs: in the closure with the seeds, the classes of the recognized datatypes hold only literals
of their datatype. -/
def D8 (r : CRegime) (C : Array Triple) : Prop :=
  r ≠ .simple → ∀ t ∈ C.toList, t.p = .iri rdf.type →
    ∀ D ∈ [xsd.string, rdf.langString, rdf.dirLangString], t.o = .iri D → datatypeOk D t.s = true

/-- A query triple anchors a blank node: the node is its subject or object, and its predicate an
IRI that, for rdf and rdfs, is not vocabulary and, for rdfs, has no vocabulary subproperty in
the closure. -/
def Anchors (r : CRegime) (C : Array Triple) (b : BlankNode) (t : Triple) : Prop :=
  (t.s = .bnode b ∨ t.o = .bnode b) ∧ ∃ p, t.p = .iri p ∧
    (r = .simple ∨ (isVocab p = false ∧
      (r = .rdfs → ∀ u ∈ C.toList, u.p = .iri rdfs.subPropertyOf → u.o = .iri p →
        ∀ x, u.s = .iri x → isVocab x = false)))

/-- D9: every blank node of the query is anchored by a query triple. -/
def D9 (r : CRegime) (C : Array Triple) (q : Graph) : Prop :=
  ∀ b ∈ queryBnodes q, ∃ t ∈ q.toList, Anchors r C b t

/-- D10, simple: no literal of the data is an ill-typed `xsd:string`. -/
def D10 (r : CRegime) (g : Graph) : Prop := r = .simple → ∀ l ∈ atomLits g, illTypedLit l = false

/-- A representative term: one of `fixedTerms`, or `repProp`. -/
def isRepTerm (x : Term) : Bool := fixedTerms.contains x || x == .iri repProp

/-- A triple with a representative term at a position. -/
def hasRep (t : Triple) : Bool := isRepTerm t.s || isRepTerm t.p || isRepTerm t.o

/-- The IRI predicates of a graph. -/
def queryPreds (q : Graph) : List IRI :=
  q.toList.filterMap fun t => match t.p with | .iri p => some p | _ => none

/-- D11: the seeds are conservative. Every triple of `C_m` free of representatives is in `C_g`,
and no triple of `C_m` with one has a predicate of `q`, except, for rdf and rdfs, a vocabulary
IRI. -/
def D11 (r : CRegime) (Cg : Array Triple) (Cm : List Triple) (q : Graph) : Prop :=
  (∀ t ∈ Cm, hasRep t = false → t ∈ Cg.toList) ∧
  ∀ t ∈ Cm, hasRep t = true → ∀ p, t.p = .iri p → p ∈ queryPreds q → r ≠ .simple ∧ isVocab p = true

/-- D11, decided through a hash set of `C_g`. -/
def d11B (r : CRegime) (Cg : Array Triple) (Cm : List Triple) (q : Graph) : Bool :=
  let H : Std.HashSet Triple := Std.HashSet.ofList Cg.toList
  let qp := queryPreds q
  Cm.all fun t =>
    if hasRep t then
      match t.p with
      | .iri p => !qp.contains p || (decide (r ≠ .simple) && isVocab p)
      | _ => true
    else H.contains t

theorem d11B_iff {r : CRegime} {Cg : Array Triple} {Cm : List Triple} {q : Graph} :
    d11B r Cg Cm q = true ↔ D11 r Cg Cm q := by
  unfold d11B D11
  simp only [List.all_eq_true]
  constructor
  · intro h
    refine ⟨fun t ht hr => ?_, fun t ht hr p hp hq => ?_⟩
    · have := h t ht
      rw [hr] at this
      simpa [Std.HashSet.contains_ofList, List.contains_iff_mem] using this
    · have := h t ht
      rw [hr, hp] at this
      simp only [if_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
        decide_eq_true_eq] at this
      rcases this with h1 | h1
      · have : (queryPreds q).contains p = true := List.contains_iff_mem.2 hq
        rw [this] at h1; cases h1
      · exact h1
  · rintro ⟨h1, h2⟩ t ht
    cases hr : hasRep t
    · simpa [Std.HashSet.contains_ofList, List.contains_iff_mem] using h1 t ht hr
    · simp only [if_true]
      split
      · rename_i p hp
        by_cases hq : p ∈ queryPreds q
        · have := h2 t ht hr p hp hq
          simp [this.1, this.2]
        · simp [List.contains_iff_mem, hq]
      · rfl

instance (r : CRegime) (Cg : Array Triple) (Cm : List Triple) (q : Graph) :
    Decidable (D11 r Cg Cm q) := decidable_of_iff _ d11B_iff

instance (r : CRegime) (C : Array Triple) (b : BlankNode) (t : Triple) : Decidable (Anchors r C b t) := by
  unfold Anchors
  match h : t.p with
  | .iri p =>
    exact decidable_of_iff ((t.s = .bnode b ∨ t.o = .bnode b) ∧ (r = .simple ∨ (isVocab p = false ∧
      (r = .rdfs → ∀ u ∈ C.toList, u.p = .iri rdfs.subPropertyOf → u.o = .iri p →
        ∀ x ∈ (match u.s with | .iri x => [x] | _ => []), isVocab x = false))))
      (by
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨h1, p, rfl, h2.imp id fun ⟨a, b⟩ => ⟨a, fun hr u hu h3 h4 x hx => b hr u hu h3 h4 x
            (by rw [hx]; simp)⟩⟩
        · rintro ⟨h1, p', hp, h2⟩
          cases hp
          refine ⟨h1, h2.imp id fun ⟨a, b⟩ => ⟨a, fun hr u hu h3 h4 x hx => ?_⟩⟩
          cases hs : u.s <;> rw [hs] at hx <;> simp at hx
          subst hx; exact b hr u hu h3 h4 _ hs)
  | .bnode _ | .lit _ | .triple _ _ _ =>
    exact isFalse fun ⟨_, p, hp, _⟩ => by cases hp

instance (r : CRegime) (q : Graph) : Decidable (D1 r q) := by unfold D1; infer_instance
instance (g q : Graph) : Decidable (D2 g q) := by unfold D2; infer_instance
instance (g q : Graph) : Decidable (D3 g q) := by
  unfold D3
  exact decidable_of_iff (∀ l ∈ atomLits g ++ atomLits q, ∀ t ∈ l.tag?.toList, t.toLower = t)
    (by simp)
instance (g q : Graph) : Decidable (D4 g q) := by unfold D4; infer_instance
instance (r : CRegime) (g q : Graph) : Decidable (D5 r g q) := by unfold D5; infer_instance
instance (r : CRegime) (g q : Graph) : Decidable (D6 r g q) := by unfold D6; infer_instance
instance (r : CRegime) (g q : Graph) : Decidable (D7 r g q) := by unfold D7; infer_instance
instance (r : CRegime) (C : Array Triple) : Decidable (D8 r C) := by
  unfold D8
  exact decidable_of_iff (r ≠ .simple → ∀ t ∈ C.toList, t.p = .iri rdf.type →
    ∀ D ∈ [xsd.string, rdf.langString, rdf.dirLangString], t.o = .iri D → datatypeOk D t.s = true)
    Iff.rfl
instance (r : CRegime) (C : Array Triple) (q : Graph) : Decidable (D9 r C q) := by
  unfold D9; infer_instance
instance (r : CRegime) (g : Graph) : Decidable (D10 r g) := by unfold D10; infer_instance

/-- The closure the fragment reads. -/
def closureOf (r : CRegime) (g : Graph) : Array Triple := (saturate (rulesOf r) g).concl

-- @tg: implements:: [[openspec:entailment-decision#Decidable fragment]]
/-- The fragment on which the decision procedure is complete. -/
structure Fragment (r : CRegime) (g q : Graph) : Prop where
  d1 : D1 r q
  d2 : D2 g q
  d3 : D3 g q
  d4 : D4 g q
  d5 : D5 r g q
  d6 : D6 r g q
  d7 : D7 r g q
  d8 : D8 r (modelClosure r g q).toArray
  d9 : D9 r (closureOf r g) q
  d10 : D10 r g
  d11 : D11 r (closureOf r g) (modelClosure r g q) q

/-- The conditions with their names and descriptions, decided, in order. -/
def fragmentChecks (r : CRegime) (g q : Graph) : List (String × Bool) :=
  let C := closureOf r g
  let Cm := modelClosure r g q
  [("D1: every query triple is well-formed", decide (D1 r q)),
   ("D2: no triple term in the data or the query", decide (D2 g q)),
   ("D3: every language tag is lowercase", decide (D3 g q)),
   ("D4: no representative IRI or lexical form", decide (D4 g q)),
   ("D5: every rdf:_n is a container IRI used as a predicate of the data", decide (D5 r g q)),
   ("D6: every literal is the object of a triple of the data", decide (D6 r g q)),
   ("D7: every query IRI occurs in the data or the axioms", decide (D7 r g q)),
   ("D8: the datatype classes hold only their literals", decide (D8 r Cm.toArray)),
   ("D9: every query blank node is anchored by a non-vocabulary property", decide (D9 r C q)),
   ("D10: no ill-typed xsd:string in the data", decide (D10 r g)),
   ("D11: the representatives add no fact to the data's terms", decide (D11 r C Cm q))]

/-- The first condition of the fragment that fails, if any. -/
def fragmentFailure (r : CRegime) (g q : Graph) : Option String :=
  ((fragmentChecks r g q).find? (!·.2)).map (·.1)

/-- The fragment, decided. -/
def fragment? (r : CRegime) (g q : Graph) : Bool := (fragmentFailure r g q).isNone

theorem fragment?_iff {r : CRegime} {g q : Graph} : fragment? r g q = true ↔ Fragment r g q := by
  simp only [fragment?, fragmentFailure, Option.isNone_iff_eq_none, Option.map_eq_none_iff,
    List.find?_eq_none, fragmentChecks, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Bool.not_eq_true', decide_eq_false_iff_not, Decidable.not_not]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

instance (r : CRegime) (g q : Graph) : Decidable (Fragment r g q) :=
  decidable_of_iff _ fragment?_iff

end LeanRDF.Decide
