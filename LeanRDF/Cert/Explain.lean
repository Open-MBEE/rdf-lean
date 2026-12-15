module
public import LeanRDF.Cert.Minimize

@[expose] public section

/-!
# Faithful explanations

An explanation is read off a certificate, never written beside it: its steps are the nodes of
the certificate, one step per node, with the node's id, conclusion, rule and premises, and a kind
that says whether the node is a fact of the data, an instance of a rule of the regime, or an
instance of a domain rule (an assumption). Its goals are the instances of the query triples
under the certificate's mapping, each with the first step that concludes it.

`explain_faithful` is the faithfulness theorem: for a certificate accepted by `checkQuery`, the
explanation of its minimization has only steps that are nodes of the original certificate, every
step's conclusion is derivable (`Derives`), so it is entailed by the soundness theorem of the
regime, and every query triple has a step. `explain_faithful_clash` is the same for clash
certificates. Rendering an explanation as text or JSON is untrusted glue in `leanrdf-check`; it
prints these steps and nothing else.
-/

namespace LeanRDF.Cert

/-- What justifies a step. -/
inductive StepKind where
  /-- A triple of the data. -/
  | fact
  /-- An instance of a rule of the regime. -/
  | rule
  /-- An instance of a domain rule: an assumption the verdict rests on. -/
  | domainRule
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A step of an explanation: a node of the certificate, with its kind. -/
structure Step where
  id : Nat
  conclusion : Triple
  rule : String
  premises : List Nat
  kind : StepKind
  deriving Repr, BEq, Inhabited

/-- A goal of an explanation: the instance of a query triple, and the step that concludes it. -/
structure Goal where
  triple : Triple
  step : Option Nat
  deriving Repr, BEq, Inhabited

/-- An explanation: the steps, the goals, the clash of a clash certificate, and the domain rules
the steps use. -/
structure Explanation where
  steps : List Step
  goals : List Goal
  clash : Option ClashRef
  assumptions : List String
  deriving Repr, Inhabited

/-- The step of a node, given the names of the domain rules. -/
def Step.ofNode (domain : List String) (n : Node) : Step :=
  { id := n.id, conclusion := n.conclusion, rule := n.rule, premises := n.premises,
    kind := if n.rule == "fact" then .fact
      else if domain.contains n.rule then .domainRule else .rule }

-- @tg: implements:: [[openspec:certificates#Faithful explanations]]
/-- The explanation of a certificate for the query `q`, given the names of the domain rules: one
step per node, and one goal per query triple. -/
def explanationOf (domain : List String) (q : Graph) (c : Certificate) : Explanation :=
  let steps := c.nodes.map (Step.ofNode domain)
  let mu := c.muFast
  { steps
    goals := q.toList.map fun t =>
      let t' := t.instantiate mu
      { triple := t', step := (c.nodes.find? (·.conclusion == t')).map (·.id) }
    clash := c.clash
    assumptions := ((steps.filter (·.kind == .domainRule)).map (·.rule)).eraseDups }

/-- The steps of an explanation are the nodes of the certificate. -/
theorem mem_explanationOf_steps {domain : List String} {q : Graph} {c : Certificate} {s : Step} :
    s ∈ (explanationOf domain q c).steps ↔ ∃ n ∈ c.nodes, s = Step.ofNode domain n := by
  simp [explanationOf, eq_comm]

/-- A goal with a step names a step that concludes it. -/
theorem explanationOf_goal {domain : List String} {q : Graph} {c : Certificate} {G : Goal}
    {k : Nat} (hG : G ∈ (explanationOf domain q c).goals) (hk : G.step = some k) :
    ∃ s ∈ (explanationOf domain q c).steps, s.id = k ∧ s.conclusion = G.triple := by
  simp only [explanationOf, List.mem_map] at hG
  obtain ⟨t, -, rfl⟩ := hG
  simp only [Option.map_eq_some_iff] at hk
  obtain ⟨n, hn, rfl⟩ := hk
  have hmem := List.mem_of_find?_eq_some hn
  have hc := List.find?_some hn
  exact ⟨Step.ofNode domain n, List.mem_map.2 ⟨n, hmem, rfl⟩, rfl, by simpa [Step.ofNode] using hc⟩

/-- Every step of the explanation of an accepted certificate concludes a derivable triple. -/
theorem explanationOf_derives {rules : List Rule} {g : Graph} {domain : List String} {q : Graph}
    {c : Certificate} {ts : Array Triple} (h : checkCert rules g c = .ok ts) :
    ∀ s ∈ (explanationOf domain q c).steps, Derives rules g s.conclusion := by
  intro s hs
  obtain ⟨n, hn, rfl⟩ := mem_explanationOf_steps.1 hs
  obtain ⟨hconcl, -⟩ := checkNodes_spec h
  apply checkCert_sound h
  rw [← Array.mem_toList_iff, hconcl]
  exact List.mem_append_right _ (List.mem_map.2 ⟨n, hn, rfl⟩)

/-- The goals of an explanation are the instances of the query triples, in order. -/
theorem explanationOf_goals_triples (domain : List String) (q : Graph) (c : Certificate) :
    (explanationOf domain q c).goals.map (·.triple) = q.toList.map (·.instantiate c.mu) := by
  simp [explanationOf, Function.comp_def, Certificate.muFast_eq]

/-- Every goal of the explanation of an accepted query certificate has a step. -/
theorem explanationOf_goal_some {rules : List Rule} {g q : Graph} {domain : List String}
    {c : Certificate} (h : checkQuery rules g q c = .ok ()) :
    ∀ G ∈ (explanationOf domain q c).goals, ∃ s ∈ (explanationOf domain q c).steps,
      G.step = some s.id ∧ s.conclusion = G.triple := by
  intro G hG
  unfold checkQuery at h
  split at h
  · cases h
  rename_i ts hts
  simp only at h
  split at h
  · rename_i hall
    obtain ⟨hconcl, -⟩ := checkNodes_spec hts
    simp only [explanationOf, List.mem_map] at hG
    obtain ⟨t, ht, rfl⟩ := hG
    have := List.all_eq_true.1 hall t ht
    rw [Std.HashSet.contains_ofList, List.contains_iff_mem, hconcl] at this
    simp only [List.nil_append, List.mem_map] at this
    obtain ⟨n₀, hn₀, hc₀⟩ := this
    cases hf : c.nodes.find? (·.conclusion == t.instantiate c.muFast) with
    | none =>
      have := List.find?_eq_none.1 hf n₀ hn₀
      simp [hc₀] at this
    | some n =>
      refine ⟨Step.ofNode domain n, List.mem_map.2 ⟨n, List.mem_of_find?_eq_some hf, rfl⟩, ?_, ?_⟩
      · simp [Step.ofNode]
      · have := List.find?_some hf
        simpa [Step.ofNode] using this
  · cases h

-- @tg: implements:: [[openspec:certificates#Faithful explanations]]
/-- Faithfulness: the explanation of the minimization of a certificate accepted for `q` shows
only nodes of the certificate (same conclusion and rule), every step concludes a derivable
triple, so an entailed one by the regime's soundness theorem, and every query triple has a step
that concludes its instance. -/
theorem explain_faithful {rules : List Rule} {g q : Graph} {domain : List String} {c : Certificate}
    (h : checkQuery rules g q c = .ok ()) :
    let e := explanationOf domain q (c.minimize q)
    (∀ s ∈ e.steps, ∃ n ∈ c.nodes, s.conclusion = n.conclusion ∧ s.rule = n.rule) ∧
    (∀ s ∈ e.steps, Derives rules g s.conclusion) ∧
    (∀ G ∈ e.goals, ∃ s ∈ e.steps, G.step = some s.id ∧ s.conclusion = G.triple) ∧
    e.goals.map (·.triple) = q.toList.map (·.instantiate c.mu) := by
  have hm := minimize_accepted (q := q) h
  refine ⟨?_, ?_, explanationOf_goal_some hm, ?_⟩
  · intro s hs
    obtain ⟨n', hn', rfl⟩ := mem_explanationOf_steps.1 hs
    obtain ⟨n, hn, hc, hr, -⟩ := minimize_node hn'
    exact ⟨n, hn, hc, hr⟩
  · unfold checkQuery at hm
    split at hm
    · cases hm
    rename_i ts hts
    exact explanationOf_derives hts
  · rw [explanationOf_goals_triples]
    rfl

-- @tg: implements:: [[openspec:certificates#Faithful explanations]]
/-- Faithfulness for a clash certificate: the explanation of its minimization shows only nodes
of the certificate, every step concludes a derivable triple, and the clash is kept. -/
theorem explain_faithful_clash {rules : List Rule} {clashes : List ClashRule} {g q : Graph}
    {domain : List String} {c : Certificate} (h : checkClash rules clashes g c = .ok ()) :
    let e := explanationOf domain q (c.minimize q)
    (∀ s ∈ e.steps, ∃ n ∈ c.nodes, s.conclusion = n.conclusion ∧ s.rule = n.rule) ∧
    (∀ s ∈ e.steps, Derives rules g s.conclusion) ∧
    e.clash = (c.minimize q).clash ∧ checkClash rules clashes g (c.minimize q) = .ok () := by
  have hm := minimize_accepted_clash (q := q) h
  refine ⟨?_, ?_, rfl, hm⟩
  · intro s hs
    obtain ⟨n', hn', rfl⟩ := mem_explanationOf_steps.1 hs
    obtain ⟨n, hn, hc, hr, -⟩ := minimize_node hn'
    exact ⟨n, hn, hc, hr⟩
  · unfold checkClash at hm
    split at hm
    · cases hm
    rename_i ts hts
    exact explanationOf_derives hts

end LeanRDF.Cert
