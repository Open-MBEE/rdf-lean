module
public import LeanRDF.Core.Dataset

@[expose] public section

/-!
# Skolemization

Skolemization replaces blank nodes by IRIs minted for them, and RDF 1.1 Concepts §3.5 recommends
the well-known path `/.well-known/genid/` for such IRIs, so that a system can recognize them and
turn them back into blank nodes. `skolemize` acts in every position of a triple or quad and inside
triple terms at any depth. `unskolemize` acts in the same positions except the predicate: a
predicate of RDF is an IRI and never stands for a blank node. They are inverse on data whose
subjects, objects and graph names have no skolem IRI of the same authority and whose predicates
have no blank node (`SkolemFree`), and skolemized data has no blank node (`Ground`).
-/

namespace LeanRDF

-- @tg: implements:: [[openspec:datasets#Skolemization]]
/-- The prefix of the skolem IRIs of an authority such as `http://example.org` (RDF 1.1 Concepts
§3.5, RFC 8615). -/
def skolemPrefix (base : String) : String := base ++ "/.well-known/genid/"

/-- The skolem IRI of a blank-node label. -/
def skolemIRI (base label : String) : IRI := ⟨skolemPrefix base ++ label⟩

/-- The blank-node label of a skolem IRI under `base`; `none` for any other IRI. -/
def skolemLabel? (base : String) (i : IRI) : Option String :=
  let p := (skolemPrefix base).toList
  if p.isPrefixOf i.val.toList then some (String.ofList (i.val.toList.drop p.length)) else none

theorem skolemLabel?_skolemIRI (base label : String) :
    skolemLabel? base (skolemIRI base label) = some label := by
  simp [skolemLabel?, skolemIRI, String.toList_append]

namespace Term

/-- Replace every blank node of a term by its skolem IRI. -/
def skolemize (base : String) : Term → Term
  | .bnode b => .iri (skolemIRI base b.label)
  | .triple s p o => .triple (skolemize base s) (skolemize base p) (skolemize base o)
  | t => t

/-- Replace every skolem IRI of a term under `base` by the blank node it stands for. The predicate
of a triple term is left as it is. -/
def unskolemize (base : String) : Term → Term
  | .iri i => match skolemLabel? base i with
    | some l => .bnode ⟨l⟩
    | none => .iri i
  | .triple s p o => .triple (unskolemize base s) p (unskolemize base o)
  | t => t

/-- The term has no blank node, at any depth. -/
def Ground : Term → Prop
  | .bnode _ => False
  | .triple s p o => Ground s ∧ Ground p ∧ Ground o
  | _ => True

/-- The term is not a skolem IRI under `base`; in a triple term, the subject and the object are
`SkolemFree` and the predicate has no blank node. -/
def SkolemFree (base : String) : Term → Prop
  | .iri i => skolemLabel? base i = none
  | .triple s p o => SkolemFree base s ∧ Ground p ∧ SkolemFree base o
  | _ => True

/-- `Ground` is decidable. -/
def decGround : (t : Term) → Decidable t.Ground
  | .bnode _ => isFalse id
  | .iri _ | .lit _ => isTrue trivial
  | .triple s p o =>
    have := decGround s
    have := decGround p
    have := decGround o
    inferInstanceAs (Decidable (Ground s ∧ Ground p ∧ Ground o))

instance : DecidablePred Ground := decGround

/-- `SkolemFree` is decidable. -/
def decSkolemFree (base : String) : (t : Term) → Decidable (t.SkolemFree base)
  | .iri i => inferInstanceAs (Decidable (skolemLabel? base i = none))
  | .bnode _ | .lit _ => isTrue trivial
  | .triple s p o =>
    have := decSkolemFree base s
    have := decGround p
    have := decSkolemFree base o
    inferInstanceAs (Decidable (SkolemFree base s ∧ Ground p ∧ SkolemFree base o))

instance (base : String) : DecidablePred (SkolemFree base) := decSkolemFree base

/-- Skolemization leaves a term without blank nodes as it is. -/
theorem skolemize_of_ground (base : String) (t : Term) (h : t.Ground) : t.skolemize base = t := by
  induction t with
  | bnode b => exact h.elim
  | triple s p o hs hp ho =>
    simp only [Ground] at h
    simp [skolemize, hs h.1, hp h.2.1, ho h.2.2]
  | _ => rfl

theorem unskolemize_skolemize (base : String) (t : Term) (h : t.SkolemFree base) :
    (t.skolemize base).unskolemize base = t := by
  induction t with
  | iri i => simp only [SkolemFree] at h; simp [skolemize, unskolemize, h]
  | bnode b => simp [skolemize, unskolemize, skolemLabel?_skolemIRI]
  | lit l => rfl
  | triple s p o hs hp ho =>
    simp only [SkolemFree] at h
    simp [skolemize, unskolemize, hs h.1, skolemize_of_ground base p h.2.1, ho h.2.2]

theorem ground_skolemize (base : String) (t : Term) : (t.skolemize base).Ground := by
  induction t with
  | triple s p o hs hp ho => exact ⟨hs, hp, ho⟩
  | _ => simp [skolemize, Ground]

end Term

namespace Triple

/-- Skolemize the three terms of a triple. -/
def skolemize (base : String) (t : Triple) : Triple :=
  ⟨t.s.skolemize base, t.p.skolemize base, t.o.skolemize base⟩

/-- Unskolemize the subject and the object of a triple; the predicate is left as it is. -/
def unskolemize (base : String) (t : Triple) : Triple :=
  ⟨t.s.unskolemize base, t.p, t.o.unskolemize base⟩

/-- The subject and the object have no skolem IRI under `base` and the predicate has no blank
node: the triples on which `unskolemize` undoes `skolemize`. -/
def SkolemFree (base : String) (t : Triple) : Prop :=
  t.s.SkolemFree base ∧ t.p.Ground ∧ t.o.SkolemFree base

/-- The triple has no blank node. -/
def Ground (t : Triple) : Prop := t.s.Ground ∧ t.p.Ground ∧ t.o.Ground

theorem unskolemize_skolemize (base : String) (t : Triple) (h : t.SkolemFree base) :
    (t.skolemize base).unskolemize base = t := by
  simp [skolemize, unskolemize, Term.unskolemize_skolemize, Term.skolemize_of_ground, h.1, h.2.1, h.2.2]

theorem ground_skolemize (base : String) (t : Triple) : (t.skolemize base).Ground :=
  ⟨Term.ground_skolemize base _, Term.ground_skolemize base _, Term.ground_skolemize base _⟩

end Triple

namespace Quad

/-- Skolemize the triple and the graph name of a quad. -/
def skolemize (base : String) (q : Quad) : Quad :=
  ofTriple (q.triple.skolemize base) (q.g.map (·.skolemize base))

/-- Unskolemize the triple and the graph name of a quad. -/
def unskolemize (base : String) (q : Quad) : Quad :=
  ofTriple (q.triple.unskolemize base) (q.g.map (·.unskolemize base))

/-- The triple of the quad is `SkolemFree` and so is the graph name. -/
def SkolemFree (base : String) (q : Quad) : Prop :=
  q.triple.SkolemFree base ∧ ∀ n, q.g = some n → n.SkolemFree base

/-- The quad has no blank node, the graph name included. -/
def Ground (q : Quad) : Prop := q.triple.Ground ∧ ∀ n, q.g = some n → n.Ground

theorem unskolemize_skolemize (base : String) (q : Quad) (h : q.SkolemFree base) :
    (q.skolemize base).unskolemize base = q := by
  obtain ⟨s, p, o, g⟩ := q
  obtain ⟨⟨hs, hp, ho⟩, hg⟩ := h
  have e := Term.unskolemize_skolemize base
  cases g with
  | none => simp [skolemize, unskolemize, ofTriple, triple, Triple.skolemize, Triple.unskolemize,
      e s hs, Term.skolemize_of_ground base p hp, e o ho]
  | some n => simp [skolemize, unskolemize, ofTriple, triple, Triple.skolemize, Triple.unskolemize,
      e s hs, Term.skolemize_of_ground base p hp, e o ho, e n (hg n rfl)]

theorem ground_skolemize (base : String) (q : Quad) : (q.skolemize base).Ground := by
  refine ⟨Triple.ground_skolemize base _, fun n hn => ?_⟩
  cases hg : q.g with
  | none => simp [skolemize, hg] at hn
  | some m =>
    simp only [skolemize, hg, Option.map_some, ofTriple_g, Option.some.injEq] at hn
    exact hn ▸ Term.ground_skolemize base m

end Quad

namespace Graph

/-- Skolemize every triple of a graph. -/
def skolemize (base : String) (g : Graph) : Graph := ofList (g.toList.map (·.skolemize base))

/-- Unskolemize every triple of a graph. -/
def unskolemize (base : String) (g : Graph) : Graph := ofList (g.toList.map (·.unskolemize base))

/-- Every triple of the graph is `SkolemFree`. -/
def SkolemFree (base : String) (g : Graph) : Prop := ∀ t, t ∈ g → t.SkolemFree base

/-- The graph has no blank node. -/
def Ground (g : Graph) : Prop := ∀ t, t ∈ g → t.Ground

theorem mem_skolemize {base : String} {g : Graph} {t : Triple} :
    t ∈ g.skolemize base ↔ ∃ u ∈ g, u.skolemize base = t := by
  simp [skolemize]

theorem mem_unskolemize {base : String} {g : Graph} {t : Triple} :
    t ∈ g.unskolemize base ↔ ∃ u ∈ g, u.unskolemize base = t := by
  simp [unskolemize]

/-- Skolemization is reversible on a `SkolemFree` graph. -/
theorem mem_unskolemize_skolemize {base : String} {g : Graph} (h : g.SkolemFree base)
    {t : Triple} : t ∈ (g.skolemize base).unskolemize base ↔ t ∈ g := by
  simp only [mem_unskolemize, mem_skolemize]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rwa [Triple.unskolemize_skolemize base u (h u hu)]
  · intro ht
    exact ⟨_, ⟨t, ht, rfl⟩, Triple.unskolemize_skolemize base t (h t ht)⟩

/-- A skolemized graph has no blank node. -/
theorem ground_skolemize (base : String) (g : Graph) : (g.skolemize base).Ground := by
  intro t ht
  obtain ⟨u, -, rfl⟩ := mem_skolemize.1 ht
  exact Triple.ground_skolemize base u

end Graph

namespace Dataset

/-- Skolemize every quad of a dataset. -/
def skolemize (base : String) (d : Dataset) : Dataset := ofList (d.toList.map (·.skolemize base))

/-- Unskolemize every quad of a dataset. -/
def unskolemize (base : String) (d : Dataset) : Dataset :=
  ofList (d.toList.map (·.unskolemize base))

/-- Every quad of the dataset is `SkolemFree`. -/
def SkolemFree (base : String) (d : Dataset) : Prop := ∀ q, q ∈ d → q.SkolemFree base

/-- The dataset has no blank node. -/
def Ground (d : Dataset) : Prop := ∀ q, q ∈ d → q.Ground

theorem mem_skolemize {base : String} {d : Dataset} {q : Quad} :
    q ∈ d.skolemize base ↔ ∃ r ∈ d, r.skolemize base = q := by
  simp [skolemize]

theorem mem_unskolemize {base : String} {d : Dataset} {q : Quad} :
    q ∈ d.unskolemize base ↔ ∃ r ∈ d, r.unskolemize base = q := by
  simp [unskolemize]

/-- Skolemization is reversible on a `SkolemFree` dataset. -/
theorem mem_unskolemize_skolemize {base : String} {d : Dataset} (h : d.SkolemFree base)
    {q : Quad} : q ∈ (d.skolemize base).unskolemize base ↔ q ∈ d := by
  simp only [mem_unskolemize, mem_skolemize]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    rwa [Quad.unskolemize_skolemize base r (h r hr)]
  · intro hq
    exact ⟨_, ⟨q, hq, rfl⟩, Quad.unskolemize_skolemize base q (h q hq)⟩

/-- A skolemized dataset has no blank node. -/
theorem ground_skolemize (base : String) (d : Dataset) : (d.skolemize base).Ground := by
  intro q hq
  obtain ⟨r, -, rfl⟩ := mem_skolemize.1 hq
  exact Quad.ground_skolemize base r

end Dataset

end LeanRDF
