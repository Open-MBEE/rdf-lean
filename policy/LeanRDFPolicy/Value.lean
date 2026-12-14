import LeanRDFPolicy.Vocab

/-!
# Value classes

A value class `C pol:onProperty p ; pol:operator op ; pol:value v` is the class of the subjects
`x` of an asserted triple `x p o` such that the comparison guard `Guard.valueCompare op` of
`add-value-comparison-guards` holds of `o` and `v`: both are literals with values in the
recognized datatypes, and the values stand in `op` under the semantic order `DValue.Lt`.
`valueFacts g` are the typing triples `x rdf:type C`, computed with `Guard.check`;
`mem_valueFacts` states their meaning through `Guard.check_iff`. Only asserted triples of `p`
are compared.
-/

namespace LeanRDF.Policy

/-- A value class as declared in a policy base. -/
structure ValueClass where
  cls : IRI
  prop : IRI
  op : CmpOp
  value : Literal
  deriving DecidableEq, Repr

/-- The `(class, property)` pairs of `pol:onProperty`. -/
def onPropertyOf (ts : List Triple) : List (IRI × IRI) :=
  ts.filterMap fun t =>
    match t.s, t.p, t.o with
    | .iri c, .iri p, .iri q => if p = onProperty then some (c, q) else none
    | _, _, _ => none

/-- The operators of a class. -/
def operatorsOf (ts : List Triple) (c : IRI) : List CmpOp :=
  ts.filterMap fun t =>
    match t.s, t.p, t.o with
    | .iri c', .iri p, .iri o => if c' = c ∧ p = operator then opOf? o else none
    | _, _, _ => none

/-- The constants of a class. -/
def valuesOf (ts : List Triple) (c : IRI) : List Literal :=
  ts.filterMap fun t =>
    match t.s, t.p, t.o with
    | .iri c', .iri p, .lit l => if c' = c ∧ p = value then some l else none
    | _, _, _ => none

/-- The value classes declared in a graph. -/
def valueClasses (g : Graph) : List ValueClass :=
  let ts := g.toList
  (onPropertyOf ts).flatMap fun (c, p) =>
    (operatorsOf ts c).flatMap fun op => (valuesOf ts c).map fun v => ⟨c, p, op, v⟩

/-- The guard of a value class, over the variable `v` of the compared object. -/
def ValueClass.guard (vc : ValueClass) : Guard := .valueCompare vc.op (.var "v") (.lit vc.value)

/-- The guard holds of an object. -/
def ValueClass.accepts (vc : ValueClass) (o : Term) : Bool := vc.guard.check fun _ => o

/-- The typing triples of a value class over a list of triples. -/
def ValueClass.facts (vc : ValueClass) (ts : List Triple) : List Triple :=
  ts.filterMap fun t =>
    if t.p = .iri vc.prop ∧ vc.accepts t.o = true then
      some ⟨t.s, .iri Vocab.rdf.type, .iri vc.cls⟩
    else none

-- @tg: implements:: [[openspec:policy-decisions#Value constraints]]
/-- The value facts of a graph: every member of every value class it declares. -/
def valueFacts (g : Graph) : List Triple := (valueClasses g).flatMap (·.facts g.toList)

/-- The guard of a value class means the comparison of the values. -/
theorem ValueClass.accepts_iff (vc : ValueClass) (o : Term) :
    vc.accepts o = true ↔
      ∃ a b, o.dvalue? = some a ∧ vc.value.dvalue? = some b ∧ vc.op.Holds a b := by
  unfold accepts
  rw [Guard.check_iff]
  simp only [guard, Guard.Holds, GArg.value?, GArg.term, Term.dvalue?]

-- @tg: implements:: [[openspec:policy-decisions#Value constraints]] {note: "the meaning of the value facts"}
/-- A value fact types the subject of an asserted triple of the class's attribute whose value
stands in the class's comparison to its constant, and nothing else. -/
theorem mem_valueFacts {g : Graph} {t : Triple} :
    t ∈ valueFacts g ↔ ∃ vc ∈ valueClasses g, ∃ x o, ⟨x, .iri vc.prop, o⟩ ∈ g ∧
      (∃ a b, o.dvalue? = some a ∧ vc.value.dvalue? = some b ∧ vc.op.Holds a b) ∧
      t = ⟨x, .iri Vocab.rdf.type, .iri vc.cls⟩ := by
  simp only [valueFacts, List.mem_flatMap, ValueClass.facts, List.mem_filterMap]
  constructor
  · rintro ⟨vc, hvc, u, hu, hf⟩
    split at hf
    · rename_i hc
      cases hf
      refine ⟨vc, hvc, u.s, u.o, ?_, (ValueClass.accepts_iff vc u.o).1 hc.2, rfl⟩
      have : u = ⟨u.s, .iri vc.prop, u.o⟩ := by cases u; simp only at hc ⊢; rw [hc.1]
      rw [← this]; exact Graph.mem_toList.1 hu
    · cases hf
  · rintro ⟨vc, hvc, x, o, hx, hv, rfl⟩
    refine ⟨vc, hvc, ⟨x, .iri vc.prop, o⟩, Graph.mem_toList.2 hx, ?_⟩
    simp only [(ValueClass.accepts_iff vc o).2 hv, and_self, ite_true]

/-- A declared value class has its three triples in the graph. -/
theorem mem_valueClasses {g : Graph} {vc : ValueClass} (h : vc ∈ valueClasses g) :
    ⟨.iri vc.cls, .iri onProperty, .iri vc.prop⟩ ∈ g ∧
    (∃ o, opOf? o = some vc.op ∧ (⟨.iri vc.cls, .iri operator, .iri o⟩ : Triple) ∈ g) ∧
    ⟨.iri vc.cls, .iri value, .lit vc.value⟩ ∈ g := by
  simp only [valueClasses, List.mem_flatMap, List.mem_map] at h
  obtain ⟨⟨c, p⟩, hp, op, hop, v, hv, rfl⟩ := h
  simp only [onPropertyOf, operatorsOf, valuesOf, List.mem_filterMap] at hp hop hv
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨t, ht, he⟩ := hp
    rcases t with ⟨s, p', o⟩
    cases s <;> cases p' <;> cases o <;> simp only [reduceCtorEq] at he
    split at he
    · rename_i hpe; cases he; subst hpe; exact Graph.mem_toList.1 ht
    · cases he
  · obtain ⟨t, ht, he⟩ := hop
    rcases t with ⟨s, p', o⟩
    cases s <;> cases p' <;> cases o <;> simp only [reduceCtorEq] at he
    split at he
    · rename_i hpe; obtain ⟨rfl, rfl⟩ := hpe; exact ⟨_, he, Graph.mem_toList.1 ht⟩
    · cases he
  · obtain ⟨t, ht, he⟩ := hv
    rcases t with ⟨s, p', o⟩
    cases s <;> cases p' <;> cases o <;> simp only [reduceCtorEq] at he
    split at he
    · rename_i hpe; obtain ⟨rfl, rfl⟩ := hpe; cases he; exact Graph.mem_toList.1 ht
    · cases he

/-- The constants of declared value classes that have no value in a recognized datatype. -/
def valuelessConstants (g : Graph) : List ValueClass :=
  (valueClasses g).filter fun vc => vc.value.dvalue?.isNone

end LeanRDF.Policy
