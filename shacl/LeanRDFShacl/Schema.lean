module
public import LeanRDFShacl.Semantics

@[expose] public section

/-!
# Shape schemas

A `Schema` numbers its shapes and holds each shape reference as an index, so a shape may refer
to itself, directly or through other shapes. The tree type `Shape` stays as it is:
`Schema.ofShapes` numbers the subshapes of a list of trees, and `Schema.Rep` says which tree an
index stands for.

Each occurrence of a reference has a polarity (`Polarity`): positive when more conformance to
the referenced shape can only help the component hold, negative when it can only hurt, and
mixed for an `sh:xone` operand, which is both. A schema is stratified (`Schema.Stratified`)
when no cycle passes a negative or mixed edge; `stratify?` decides it and returns the levels
of a stratification.
-/

namespace LeanRDF.Shacl

/-! ## Schemas -/

/-- A constraint component whose shape references are of type `ρ`: indices into a schema
(`RComponent`), or the shape nodes of a shapes graph while it is read. -/
inductive RComp (ρ : Type) where
  | test (t : TermTest)
  | class_ (c : Term)
  | minCount (n : Nat)
  | maxCount (n : Nat)
  | uniqueLang
  | equals (p : IRI)
  | disjoint (p : IRI)
  | lessThan (p : IRI)
  | lessThanOrEquals (p : IRI)
  | not (s : ρ)
  | and (ss : List ρ)
  | or (ss : List ρ)
  | xone (ss : List ρ)
  | node (s : ρ)
  | property (s : ρ)
  | qualifiedMin (s : ρ) (n : Nat) (siblings : List ρ)
  | qualifiedMax (s : ρ) (n : Nat) (siblings : List ρ)
  | closed (allowed : List IRI)
  | hasValue (t : Term)
  deriving Inhabited

-- @tg: implements:: [[openspec:shacl-core#Shape schemas]]
/-- A component of a schema shape: its shape references are indices. -/
abbrev RComponent := RComp Nat

/-- A shape whose references are of type `ρ`. -/
structure RShapeOf (ρ : Type) where
  id : Term
  path : Option Path
  targets : List Target
  comps : List (RComp ρ)
  deactivated : Bool
  severity : Term
  messages : List Term

/-- A shape of a schema. -/
abbrev RShape := RShapeOf Nat

instance {ρ : Type} : Inhabited (RShapeOf ρ) :=
  ⟨⟨.iri default, none, [], [], false, .iri sh.Violation, []⟩⟩

/-- Shapes numbered by their position, with references held as indices. -/
structure Schema where
  shapes : Array RShape
  deriving Inhabited

namespace RComp

variable {ρ σ : Type}

/-- Replace each reference. -/
def map (f : ρ → σ) : RComp ρ → RComp σ
  | .test t => .test t
  | .class_ c => .class_ c
  | .minCount n => .minCount n
  | .maxCount n => .maxCount n
  | .uniqueLang => .uniqueLang
  | .equals p => .equals p
  | .disjoint p => .disjoint p
  | .lessThan p => .lessThan p
  | .lessThanOrEquals p => .lessThanOrEquals p
  | .not s => .not (f s)
  | .and ss => .and (ss.map f)
  | .or ss => .or (ss.map f)
  | .xone ss => .xone (ss.map f)
  | .node s => .node (f s)
  | .property s => .property (f s)
  | .qualifiedMin s n sibs => .qualifiedMin (f s) n (sibs.map f)
  | .qualifiedMax s n sibs => .qualifiedMax (f s) n (sibs.map f)
  | .closed a => .closed a
  | .hasValue t => .hasValue t

/-- Replace each reference, in a monad. -/
def mapM {m : Type → Type} [Monad m] (f : ρ → m σ) : RComp ρ → m (RComp σ)
  | .test t => pure (.test t)
  | .class_ c => pure (.class_ c)
  | .minCount n => pure (.minCount n)
  | .maxCount n => pure (.maxCount n)
  | .uniqueLang => pure .uniqueLang
  | .equals p => pure (.equals p)
  | .disjoint p => pure (.disjoint p)
  | .lessThan p => pure (.lessThan p)
  | .lessThanOrEquals p => pure (.lessThanOrEquals p)
  | .not s => return .not (← f s)
  | .and ss => return .and (← ss.mapM f)
  | .or ss => return .or (← ss.mapM f)
  | .xone ss => return .xone (← ss.mapM f)
  | .node s => return .node (← f s)
  | .property s => return .property (← f s)
  | .qualifiedMin s n sibs => return .qualifiedMin (← f s) n (← sibs.mapM f)
  | .qualifiedMax s n sibs => return .qualifiedMax (← f s) n (← sibs.mapM f)
  | .closed a => pure (.closed a)
  | .hasValue t => pure (.hasValue t)

/-- The references of a component, each once per occurrence. -/
def targets : RComp ρ → List ρ
  | .not s | .node s | .property s => [s]
  | .and ss | .or ss | .xone ss => ss
  | .qualifiedMin s _ sibs | .qualifiedMax s _ sibs => s :: sibs
  | _ => []

/-- The `sh:sourceConstraintComponent` of a component. -/
def iri : RComp ρ → IRI
  | .test t => t.iri
  | .class_ _ => cc "Class"
  | .minCount _ => cc "MinCount"
  | .maxCount _ => cc "MaxCount"
  | .uniqueLang => cc "UniqueLang"
  | .equals _ => cc "Equals"
  | .disjoint _ => cc "Disjoint"
  | .lessThan _ => cc "LessThan"
  | .lessThanOrEquals _ => cc "LessThanOrEquals"
  | .not _ => cc "Not"
  | .and _ => cc "And"
  | .or _ => cc "Or"
  | .xone _ => cc "Xone"
  | .node _ => cc "Node"
  | .property _ => cc "Property"
  | .qualifiedMin .. => cc "QualifiedMinCount"
  | .qualifiedMax .. => cc "QualifiedMaxCount"
  | .closed _ => cc "Closed"
  | .hasValue _ => cc "HasValue"

end RComp

namespace Schema

variable (σ : Schema)

/-- The number of shapes. -/
def size : Nat := σ.shapes.size

/-- The shape at an index; past the end, a shape with no component, to which everything
conforms. -/
def get (i : Nat) : RShape := σ.shapes.getD i default

theorem get_of_ge {i : Nat} (h : σ.size ≤ i) : σ.get i = default := by
  simp only [get, Array.getD, size] at *
  split
  · omega
  · rfl

theorem comps_of_ge {i : Nat} (h : σ.size ≤ i) : (σ.get i).comps = [] := by
  rw [get_of_ge σ h]; rfl

theorem lt_of_mem_comps {i : Nat} {c : RComponent} (h : c ∈ (σ.get i).comps) : i < σ.size := by
  apply Classical.byContradiction
  intro hn
  rw [comps_of_ge σ (Nat.le_of_not_lt hn)] at h
  exact absurd h List.not_mem_nil

end Schema

/-! ## Schemas of tree shapes -/

/-- Shapes numbered so far, each with the tree it stands for. -/
abbrev FlatAcc := List (RShape × Shape)

mutual
/-- Number a tree shape after its subshapes: the extended list of shapes, each with the tree
it stands for, and the index of the shape. Only a shape read with `top` keeps its targets. -/
def flatShape (top : Bool) (acc : FlatAcc) : Shape → FlatAcc × Nat
  | s@(.mk id path tg comps deact sev msgs) =>
    let r := flatComps acc comps
    (r.1 ++ [(⟨id, path, if top then tg else [], r.2, deact, sev, msgs⟩, s)], r.1.length)
def flatComps (acc : FlatAcc) : List Component → FlatAcc × List RComponent
  | [] => (acc, [])
  | c :: cs =>
    let r := flatComp acc c
    let r' := flatComps r.1 cs
    (r'.1, r.2 :: r'.2)
def flatComp (acc : FlatAcc) : Component → FlatAcc × RComponent
  | .test t => (acc, .test t)
  | .class_ c => (acc, .class_ c)
  | .minCount n => (acc, .minCount n)
  | .maxCount n => (acc, .maxCount n)
  | .uniqueLang => (acc, .uniqueLang)
  | .equals p => (acc, .equals p)
  | .disjoint p => (acc, .disjoint p)
  | .lessThan p => (acc, .lessThan p)
  | .lessThanOrEquals p => (acc, .lessThanOrEquals p)
  | .not s => let r := flatShape false acc s; (r.1, .not r.2)
  | .and ss => let r := flatList acc ss; (r.1, .and r.2)
  | .or ss => let r := flatList acc ss; (r.1, .or r.2)
  | .xone ss => let r := flatList acc ss; (r.1, .xone r.2)
  | .node s => let r := flatShape false acc s; (r.1, .node r.2)
  | .property s => let r := flatShape false acc s; (r.1, .property r.2)
  | .qualifiedMin s n sibs =>
    let r := flatShape false acc s
    let r' := flatList r.1 sibs
    (r'.1, .qualifiedMin r.2 n r'.2)
  | .qualifiedMax s n sibs =>
    let r := flatShape false acc s
    let r' := flatList r.1 sibs
    (r'.1, .qualifiedMax r.2 n r'.2)
  | .closed a => (acc, .closed a)
  | .hasValue t => (acc, .hasValue t)
def flatList (acc : FlatAcc) : List Shape → FlatAcc × List Nat
  | [] => (acc, [])
  | s :: ss =>
    let r := flatShape false acc s
    let r' := flatList r.1 ss
    (r'.1, r.2 :: r'.2)
end

/-- Number the trees of `S`, each keeping its targets, and their subshapes, without targets. -/
def flatShapes (S : List Shape) : FlatAcc :=
  S.foldl (fun acc s => (flatShape true acc s).1) []

/-- The schema of numbered shapes. -/
def FlatAcc.schema (acc : FlatAcc) : Schema := ⟨(acc.map (·.1)).toArray⟩

namespace Schema

-- @tg: implements:: [[openspec:shacl-core#Shape schemas]]
/-- The schema of a list of tree shapes: every subshape numbered, references as indices. -/
def ofShapes (S : List Shape) : Schema := (flatShapes S).schema

/-- The tree shape each index of `ofShapes S` stands for. -/
def subshapes (S : List Shape) : List Shape := (flatShapes S).map (·.2)

open Classical in
/-- The index of a subshape in `ofShapes S`: its first occurrence in `subshapes S`. -/
noncomputable def idx (S : List Shape) (s : Shape) : Nat := (subshapes S).findIdx (fun t => decide (t = s))

mutual
/-- Index `k` of `σ` stands for the tree `s`: the same node, path, flag, severity, messages and
components, with each reference an index standing for the referenced tree. Targets are not
compared. -/
def Rep (σ : Schema) (k : Nat) : Shape → Prop
  | .mk id path _ comps deact sev msgs =>
    k < σ.size ∧ (σ.get k).id = id ∧ (σ.get k).path = path ∧ (σ.get k).deactivated = deact ∧
      (σ.get k).severity = sev ∧ (σ.get k).messages = msgs ∧ CompsRep σ (σ.get k).comps comps
def CompsRep (σ : Schema) : List RComponent → List Component → Prop
  | [], [] => True
  | rc :: rcs, c :: cs => CompRep σ rc c ∧ CompsRep σ rcs cs
  | _, _ => False
def CompRep (σ : Schema) : RComponent → Component → Prop
  | .test t, .test t' => t = t'
  | .class_ c, .class_ c' => c = c'
  | .minCount n, .minCount n' => n = n'
  | .maxCount n, .maxCount n' => n = n'
  | .uniqueLang, .uniqueLang => True
  | .equals p, .equals p' => p = p'
  | .disjoint p, .disjoint p' => p = p'
  | .lessThan p, .lessThan p' => p = p'
  | .lessThanOrEquals p, .lessThanOrEquals p' => p = p'
  | .not j, .not s => Rep σ j s
  | .and js, .and ss => ListRep σ js ss
  | .or js, .or ss => ListRep σ js ss
  | .xone js, .xone ss => ListRep σ js ss
  | .node j, .node s => Rep σ j s
  | .property j, .property s => Rep σ j s
  | .qualifiedMin j n js, .qualifiedMin s n' ss => Rep σ j s ∧ n = n' ∧ ListRep σ js ss
  | .qualifiedMax j n js, .qualifiedMax s n' ss => Rep σ j s ∧ n = n' ∧ ListRep σ js ss
  | .closed a, .closed a' => a = a'
  | .hasValue t, .hasValue t' => t = t'
  | _, _ => False
def ListRep (σ : Schema) : List Nat → List Shape → Prop
  | [], [] => True
  | j :: js, s :: ss => Rep σ j s ∧ ListRep σ js ss
  | _, _ => False
end

end Schema

/-! ## Polarity and stratification -/

/-- The polarity of an occurrence of a shape reference. -/
inductive Polarity where
  | pos
  | neg
  | mixed
  deriving DecidableEq, Repr, Inhabited

namespace RComp

-- @tg: implements:: [[openspec:shacl-core#Shape reference polarity]]
/-- The references of a component with their polarities, one per occurrence: positive in
`sh:node`, `sh:property`, `sh:and`, `sh:or`, the qualified shape of `sh:qualifiedMinCount` and
the siblings of `sh:qualifiedMaxCount`; negative in `sh:not`, the qualified shape of
`sh:qualifiedMaxCount` and the siblings of `sh:qualifiedMinCount`; mixed in `sh:xone`. -/
def refs : RComponent → List (Nat × Polarity)
  | .not s => [(s, .neg)]
  | .and ss | .or ss => ss.map (·, .pos)
  | .xone ss => ss.map (·, .mixed)
  | .node s | .property s => [(s, .pos)]
  | .qualifiedMin s _ sibs => (s, .pos) :: sibs.map (·, .neg)
  | .qualifiedMax s _ sibs => (s, .neg) :: sibs.map (·, .pos)
  | _ => []

/-- The indices read positively: the positive and mixed references. -/
def posRefs (c : RComponent) : List Nat := (c.refs.filter (·.2 != .neg)).map (·.1)

/-- The indices read negatively: the negative and mixed references. -/
def negRefs (c : RComponent) : List Nat := (c.refs.filter (·.2 != .pos)).map (·.1)

theorem mem_posRefs {c : RComponent} {j : Nat} :
    j ∈ c.posRefs ↔ (j, .pos) ∈ c.refs ∨ (j, .mixed) ∈ c.refs := by
  simp only [posRefs, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨j', p⟩, ⟨h, hp⟩, rfl⟩
    cases p
    · exact .inl h
    · exact absurd rfl hp
    · exact .inr h
  · rintro (h | h)
    · exact ⟨_, ⟨h, by simp⟩, rfl⟩
    · exact ⟨_, ⟨h, by simp⟩, rfl⟩

theorem mem_negRefs {c : RComponent} {j : Nat} :
    j ∈ c.negRefs ↔ (j, .neg) ∈ c.refs ∨ (j, .mixed) ∈ c.refs := by
  simp only [negRefs, List.mem_map, List.mem_filter, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨j', p⟩, ⟨h, hp⟩, rfl⟩
    cases p
    · exact absurd rfl hp
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact ⟨_, ⟨h, by simp⟩, rfl⟩
    · exact ⟨_, ⟨h, by simp⟩, rfl⟩

end RComp

namespace Schema

variable (σ : Schema)

-- @tg: implements:: [[openspec:shacl-core#Shape reference polarity]]
/-- The reference edges of a schema, one per occurrence: from shape, to shape, polarity. -/
def refs : List (Nat × Nat × Polarity) :=
  (List.range σ.size).flatMap fun i => ((σ.get i).comps.flatMap RComp.refs).map fun (j, p) => (i, j, p)

theorem mem_refs {i j : Nat} {p : Polarity} :
    (i, j, p) ∈ σ.refs ↔ ∃ c ∈ (σ.get i).comps, (j, p) ∈ c.refs := by
  simp only [refs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨i', -, ⟨j', p'⟩, hm, rfl, rfl, rfl⟩
    exact hm
  · rintro ⟨c, hc, hr⟩
    exact ⟨i, σ.lt_of_mem_comps hc, (j, p), ⟨c, hc, hr⟩, rfl, rfl, rfl⟩

/-- An edge read positively (positive or mixed). -/
def PosEdge (i j : Nat) : Prop := (i, j, .pos) ∈ σ.refs ∨ (i, j, .mixed) ∈ σ.refs

/-- An edge read negatively (negative or mixed). -/
def NegEdge (i j : Nat) : Prop := (i, j, .neg) ∈ σ.refs ∨ (i, j, .mixed) ∈ σ.refs

/-- An edge of any polarity. -/
def Edge (i j : Nat) : Prop := ∃ p, (i, j, p) ∈ σ.refs

/-- What a shape reaches through references, in zero or more steps. -/
inductive Reach : Nat → Nat → Prop
  | refl {i : Nat} : Reach i i
  | tail {i j k : Nat} : Reach i j → σ.Edge j k → Reach i k

-- @tg: implements:: [[openspec:shacl-core#Shape reference polarity]]
/-- A schema is stratified when no cycle passes a negative or mixed edge. -/
def Stratified : Prop := ∀ a b, σ.NegEdge a b → ¬ σ.Reach b a

/-- Levels of a stratification: a positive edge never climbs, a negative or mixed edge goes
strictly down. -/
def IsStratification (lv : Nat → Nat) : Prop :=
  ∀ i j p, (i, j, p) ∈ σ.refs → (p = .pos → lv j ≤ lv i) ∧ (p ≠ .pos → lv j < lv i)

variable {σ}

theorem PosEdge.edge {i j : Nat} (h : σ.PosEdge i j) : σ.Edge i j := by
  rcases h with h | h
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

theorem NegEdge.edge {i j : Nat} (h : σ.NegEdge i j) : σ.Edge i j := by
  rcases h with h | h
  · exact ⟨_, h⟩
  · exact ⟨_, h⟩

theorem Reach.single {i j : Nat} (h : σ.Edge i j) : σ.Reach i j := .tail .refl h

theorem Reach.trans {i j k : Nat} (h₁ : σ.Reach i j) (h₂ : σ.Reach j k) : σ.Reach i k := by
  induction h₂ with
  | refl => exact h₁
  | tail _ he ih => exact .tail ih he

theorem Reach.head {i j k : Nat} (he : σ.Edge i j) (h : σ.Reach j k) : σ.Reach i k :=
  (Reach.single he).trans h

/-- A shape `k` lies below `i` in the stratification order: a path from `i` to `k` passes a
negative or mixed edge. -/
def Above (σ : Schema) (i k : Nat) : Prop := ∃ a b, σ.Reach i a ∧ σ.NegEdge a b ∧ σ.Reach b k

theorem Above.trans {i k l : Nat} (h₁ : σ.Above i k) (h₂ : σ.Above k l) : σ.Above i l := by
  obtain ⟨a, b, h1, h2, h3⟩ := h₁
  obtain ⟨a', b', h1', h2', h3'⟩ := h₂
  exact ⟨a', b', h1.trans ((Reach.head h2.edge h3).trans h1'), h2', h3'⟩

theorem Above.irrefl (hs : σ.Stratified) (k : Nat) : ¬ σ.Above k k := by
  rintro ⟨a, b, h1, h2, h3⟩
  exact hs a b h2 (h3.trans h1)

/-! ## Deciding stratification -/

variable (σ)

/-- The nodes of the reference graph: the shapes and every referenced index. -/
def nodes : List Nat := List.range σ.size ++ σ.refs.map (·.2.1)

/-- The successors of a shape in the reference graph. -/
def succ (i : Nat) : List Nat := (σ.refs.filter (·.1 == i)).map (·.2.1)

theorem mem_succ {i j : Nat} : j ∈ σ.succ i ↔ σ.Edge i j := by
  simp only [succ, List.mem_map, List.mem_filter, beq_iff_eq, Edge]
  constructor
  · rintro ⟨⟨i', j', p⟩, ⟨h, rfl⟩, rfl⟩; exact ⟨p, h⟩
  · rintro ⟨p, h⟩; exact ⟨_, ⟨h, rfl⟩, rfl⟩

theorem succ_mem_nodes {i j : Nat} (h : j ∈ σ.succ i) : j ∈ σ.nodes := by
  obtain ⟨p, hp⟩ := (mem_succ σ).1 h
  exact List.mem_append_right _ (List.mem_map.2 ⟨_, hp, rfl⟩)

/-- Add the successors of every element until nothing changes, at most `n` times. -/
def closureN (step : Nat → List Nat) : Nat → List Nat → List Nat
  | 0, S => S
  | n + 1, S =>
    let S' := addNew S (S.flatMap step)
    if S'.length = S.length then S else closureN step n S'

/-- What `i` reaches, computed. -/
def reachList (i : Nat) : List Nat := closureN (σ.succ) (σ.nodes.length + 1) [i]

variable {σ}

theorem closureN_spec {x : Nat} :
    ∀ (n : Nat) (S : List Nat), x ∈ S → (∀ z ∈ S, σ.Reach x z) → S.Nodup → (∀ z ∈ S, z ∈ x :: σ.nodes) →
      (x :: σ.nodes).length < n + S.length →
      x ∈ closureN σ.succ n S ∧ (∀ z ∈ closureN σ.succ n S, σ.Reach x z) ∧
        (∀ y ∈ closureN σ.succ n S, ∀ z ∈ σ.succ y, z ∈ closureN σ.succ n S) := by
  intro n
  induction n with
  | zero =>
    intro S hx hr hnd hsub hlen
    have := List.Nodup.length_le_of_subset hnd hsub
    exact absurd hlen (by simp at hlen ⊢; omega)
  | succ n ih =>
    intro S hx hr hnd hsub hlen
    simp only [closureN]
    split
    · rename_i heq
      refine ⟨hx, hr, fun y hy z hz => ?_⟩
      apply Classical.byContradiction
      intro hn
      have := length_addNew_lt (acc := S) (List.mem_flatMap.2 ⟨y, hy, hz⟩) hn
      omega
    · rename_i hne
      have hle := length_addNew_le (acc := S) (l := S.flatMap σ.succ)
      refine ih _ (mem_addNew.2 (.inl hx)) ?_ (nodup_addNew hnd) ?_ (by omega)
      · intro z hz
        rcases mem_addNew.1 hz with hz | hz
        · exact hr z hz
        · obtain ⟨y, hy, hz⟩ := List.mem_flatMap.1 hz
          exact .tail (hr y hy) ((mem_succ σ).1 hz)
      · intro z hz
        rcases mem_addNew.1 hz with hz | hz
        · exact hsub z hz
        · obtain ⟨y, -, hz⟩ := List.mem_flatMap.1 hz
          exact List.mem_cons_of_mem _ (succ_mem_nodes σ hz)

theorem mem_reachList {i k : Nat} : k ∈ σ.reachList i ↔ σ.Reach i k := by
  obtain ⟨h1, h2, h3⟩ := closureN_spec (σ := σ) (x := i) (σ.nodes.length + 1) [i]
    (List.mem_singleton.2 rfl) (fun z hz => by rw [List.mem_singleton.1 hz]; exact .refl)
    (List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩)
    (fun z hz => by rw [List.mem_singleton.1 hz]; exact List.mem_cons_self) (by simp)
  refine ⟨h2 k, fun h => ?_⟩
  induction h with
  | refl => exact h1
  | tail _ he ih => exact h3 _ ih _ ((mem_succ σ).2 he)

theorem Reach.mem_nodes {i k : Nat} (h : σ.Reach i k) : k = i ∨ k ∈ σ.nodes := by
  cases h with
  | refl => exact .inl rfl
  | tail _ he =>
    obtain ⟨p, hp⟩ := he
    exact .inr (List.mem_append_right _ (List.mem_map.2 ⟨_, hp, rfl⟩))

theorem Above.mem_nodes {i k : Nat} (h : σ.Above i k) : k ∈ σ.nodes := by
  obtain ⟨a, b, -, hn, hr⟩ := h
  rcases hr.mem_nodes with rfl | h
  · obtain ⟨p, hp⟩ := hn.edge
    exact List.mem_append_right _ (List.mem_map.2 ⟨_, hp, rfl⟩)
  · exact h

/-! ## Counting with filters -/

theorem length_filter_le_of_imp {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = true → q a = true) → (l.filter p).length ≤ (l.filter q).length
  | [], _ => by simp
  | a :: l, h => by
    have ih := length_filter_le_of_imp (l := l) (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha := h a List.mem_cons_self
    simp only [List.filter_cons]
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

theorem length_filter_lt_of_imp {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ a ∈ l, p a = true → q a = true) → ∀ {b : α}, b ∈ l → q b = true →
      p b = false → (l.filter p).length < (l.filter q).length
  | [], _, _, hb, _, _ => absurd hb List.not_mem_nil
  | a :: l, h, b, hb, hq, hp => by
    have hle := length_filter_le_of_imp (l := l) (fun c hc => h c (List.mem_cons_of_mem _ hc))
    have ha := h a List.mem_cons_self
    rcases List.mem_cons.1 hb with rfl | hb
    · simp only [List.filter_cons, hp, hq]; simp; omega
    · have ih := length_filter_lt_of_imp (fun c hc => h c (List.mem_cons_of_mem _ hc)) hb hq hp
      simp only [List.filter_cons]
      cases hpa : p a <;> cases hqa : q a <;> simp_all <;> omega

theorem eq_of_length_filter_eq {α : Type} {p q : α → Bool} {l : List α}
    (h : ∀ a ∈ l, p a = true → q a = true) (hl : (l.filter p).length = (l.filter q).length) :
    ∀ a ∈ l, q a = true → p a = true := by
  intro a ha hq
  cases hp : p a
  · exact absurd hl (Nat.ne_of_lt (length_filter_lt_of_imp h ha hq hp))
  · rfl

/-! ## The levels of a stratification -/

variable (σ)

/-- The negative and mixed edges. -/
def negEdges : List (Nat × Nat × Polarity) := σ.refs.filter (·.2.2 != .pos)

/-- The level of a shape: the number of nodes below it. -/
def level (reach : Nat → List Nat) (i : Nat) : Nat :=
  (σ.nodes.filter fun k => (negEdges σ).any fun e => (reach i).contains e.1 && (reach e.2.1).contains k).length

-- @tg: implements:: [[openspec:shacl-core#Shape reference polarity]]
/-- Decide stratification: the levels of a stratification, or `none` when a cycle passes a
negative or mixed edge. -/
def stratify? : Option (Nat → Nat) :=
  let rs := (List.range (σ.nodes.length + σ.size)).map σ.reachList
  let reach (i : Nat) : List Nat := rs[i]?.getD (σ.reachList i)
  if (negEdges σ).all (fun e => !(reach e.2.1).contains e.1) then some (level σ reach) else none

variable {σ}

theorem mem_negEdges {a b : Nat} : (∃ p, (a, b, p) ∈ negEdges σ) ↔ σ.NegEdge a b := by
  simp only [negEdges, List.mem_filter, bne_iff_ne, ne_eq, NegEdge]
  constructor
  · rintro ⟨p, h, hp⟩
    cases p
    · exact absurd rfl hp
    · exact .inl h
    · exact .inr h
  · rintro (h | h)
    · exact ⟨_, h, by simp⟩
    · exact ⟨_, h, by simp⟩

theorem reach_getD (n i : Nat) :
    (((List.range n).map σ.reachList)[i]?).getD (σ.reachList i) = σ.reachList i := by
  rw [List.getElem?_map]
  cases h : (List.range n)[i]? with
  | none => rfl
  | some k =>
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 h
    simp

theorem level_spec {k i : Nat} (reach : Nat → List Nat) (hr : ∀ i, reach i = σ.reachList i) :
    ((negEdges σ).any fun e => (reach i).contains e.1 && (reach e.2.1).contains k) = true ↔
      σ.Above i k := by
  simp only [List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem, hr, mem_reachList, Above]
  constructor
  · rintro ⟨⟨a, b, p⟩, he, h1, h2⟩
    exact ⟨a, b, h1, mem_negEdges.1 ⟨p, he⟩, h2⟩
  · rintro ⟨a, b, h1, hn, h2⟩
    obtain ⟨p, hp⟩ := mem_negEdges.2 hn
    exact ⟨(a, b, p), hp, h1, h2⟩

-- @tg: implements:: [[openspec:shacl-core#Shape reference polarity]]
/-- What `stratify?` returns is a stratification, and the schema is stratified. -/
theorem stratify?_sound {lv : Nat → Nat} (h : σ.stratify? = some lv) :
    σ.Stratified ∧ σ.IsStratification lv := by
  simp only [stratify?] at h
  split at h
  · rename_i hall
    cases h
    have hr : ∀ i, (((List.range (σ.nodes.length + σ.size)).map σ.reachList)[i]?).getD (σ.reachList i) =
        σ.reachList i := fun i => reach_getD _ i
    have hs : σ.Stratified := by
      intro a b hn hreach
      obtain ⟨p, hp⟩ := mem_negEdges.2 hn
      have := List.all_eq_true.1 hall _ hp
      have hm := mem_reachList.2 hreach
      rw [← List.contains_iff_mem] at hm
      simp only [hr, hm, Bool.not_true, Bool.false_eq_true] at this
    refine ⟨hs, fun i j p hij => ⟨fun hp => ?_, fun hp => ?_⟩⟩
    · apply length_filter_le_of_imp
      intro k _ hk
      rw [level_spec _ hr] at hk ⊢
      obtain ⟨a, b, h1, h2, h3⟩ := hk
      exact ⟨a, b, Reach.head ⟨p, hij⟩ h1, h2, h3⟩
    · have hn : σ.NegEdge i j := by
        cases p
        · exact absurd rfl hp
        · exact .inl hij
        · exact .inr hij
      apply length_filter_lt_of_imp (b := j)
      · intro k _ hk
        rw [level_spec _ hr] at hk ⊢
        obtain ⟨a, b, h1, h2, h3⟩ := hk
        exact ⟨a, b, Reach.head ⟨p, hij⟩ h1, h2, h3⟩
      · have hA : σ.Above i j := ⟨i, j, .refl, hn, .refl⟩
        exact hA.mem_nodes
      · rw [level_spec _ hr]; exact ⟨i, j, .refl, hn, .refl⟩
      · apply Bool.eq_false_iff.2
        intro hb
        rw [level_spec _ hr] at hb
        exact Above.irrefl hs j hb
  · cases h

-- @tg: implements:: [[openspec:shacl-core#Shape reference polarity]]
/-- A stratified schema gets a stratification. -/
theorem stratify?_complete (h : σ.Stratified) : σ.stratify?.isSome := by
  simp only [stratify?]
  have hr : ∀ i, (((List.range (σ.nodes.length + σ.size)).map σ.reachList)[i]?).getD (σ.reachList i) =
      σ.reachList i := fun i => reach_getD _ i
  split
  · rfl
  · rename_i hn
    refine absurd (List.all_eq_true.2 fun ⟨a, b, p⟩ he => ?_) hn
    simp only [hr, Bool.not_eq_eq_eq_not, Bool.not_true]
    apply Bool.eq_false_iff.2
    intro hm
    exact h a b (mem_negEdges.1 ⟨p, he⟩) (mem_reachList.1 (List.contains_iff_mem.1 hm))

end Schema

end LeanRDF.Shacl
