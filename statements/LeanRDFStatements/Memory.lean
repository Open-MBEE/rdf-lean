import LeanRDFStatements.Decode

/-!
# Certified memory

A memory certificate is a certificate of the core checker together with *citations*: pairs of a
node id and the eid of a statement record that the node's fact comes from. `checkMem rules sg v
q mc` checks every citation against the statement graph `sg` in the view `v`, then runs the core
checker on the export `sg.toRDF v`. An accepted check is therefore a theorem about that view's
export (`checkMem_sound`), and, through the exact decoder, about an exported file itself
(`checkMemRDF_sound`).

A certificate is *strict* in a view when each of its `fact` nodes is cited by a live record, or is
the reifying or a clock triple of a record, which every view exports. For strict certificates,
`impact v₁ v₂` is exact: a strict certificate accepted in `v₁` and not impacted is accepted in
`v₂` (`unimpacted_checks`), and an impacted one is rejected in `v₂` (`impacted_rejected`).

The core checker and its theorems are unchanged: citations live beside the certificate.
-/

namespace LeanRDF.Statements

open Cert

/-! ## Citations -/

-- @tg: implements:: [[openspec:certified-memory#Citations]]
/-- A citation: the node `node` of a certificate is the base triple of the record `eid`. -/
structure Citation where
  node : Nat
  eid : Nat
  deriving DecidableEq, Repr, Inhabited

-- @tg: implements:: [[openspec:certified-memory#Citations]]
/-- A memory certificate: a certificate and its citations. -/
structure MemCert where
  cert : Certificate
  citations : List Citation := []
  deriving Repr, Inhabited

namespace Citation

/-- How a citation reads in messages: `[node, eid]`, as in the envelope. -/
def tag (ct : Citation) : String := s!"citation [{ct.node}, {ct.eid}]"

/-- A citation is accepted against `sg`, `v` and the certificate `c`: its eid names a record of
`sg` that is live in `v`, and its node is a `fact` node whose conclusion is that record's base
triple. -/
def Accepted (sg : StatementGraph) (v : View) (c : Certificate) (ct : Citation) : Prop :=
  ∃ r, sg.find? ct.eid = some r ∧ r.live v = true ∧
    ∃ n, c.nodes.find? (·.id == ct.node) = some n ∧ n.rule = "fact" ∧ n.conclusion = r.base

end Citation

-- @tg: implements:: [[openspec:certified-memory#Citations]]
/-- Check one citation; the error names it. -/
def checkCitation (sg : StatementGraph) (v : View) (c : Certificate) (ct : Citation) :
    Except String Unit :=
  match sg.find? ct.eid with
  | none => .error s!"{ct.tag}: eid {ct.eid} is not in the store"
  | some r =>
    if r.live v then
      match c.nodes.find? (·.id == ct.node) with
      | none => .error s!"{ct.tag}: node {ct.node} is not in the certificate"
      | some n =>
        if n.rule = "fact" then
          if n.conclusion = r.base then .ok ()
          else .error s!"{ct.tag}: node {ct.node} is not the base triple of eid {ct.eid}"
        else .error s!"{ct.tag}: node {ct.node} is derived ({n.rule}), not a fact"
    else .error s!"{ct.tag}: eid {ct.eid} is not live in the view"

theorem checkCitation_ok {sg : StatementGraph} {v : View} {c : Certificate} {ct : Citation} :
    checkCitation sg v c ct = .ok () ↔ ct.Accepted sg v c := by
  unfold checkCitation Citation.Accepted
  constructor
  · intro h
    split at h
    · cases h
    rename_i r hr
    split at h
    · rename_i hl
      split at h
      · cases h
      rename_i n hn
      split at h
      · rename_i hf
        split at h
        · rename_i hc; exact ⟨r, hr, hl, n, hn, hf, hc⟩
        · cases h
      · cases h
    · cases h
  · rintro ⟨r, hr, hl, n, hn, hf, hc⟩
    simp [hr, hl, hn, hf, hc]

/-- Check the citations in order; the first rejected one is the error. -/
def checkCitations (sg : StatementGraph) (v : View) (c : Certificate) :
    List Citation → Except String Unit
  | [] => .ok ()
  | ct :: cts =>
    match checkCitation sg v c ct with
    | .error e => .error e
    | .ok () => checkCitations sg v c cts

theorem checkCitations_ok {sg : StatementGraph} {v : View} {c : Certificate} :
    ∀ {cts : List Citation}, checkCitations sg v c cts = .ok () ↔ ∀ ct ∈ cts, ct.Accepted sg v c
  | [] => by simp [checkCitations]
  | ct :: cts => by
    simp only [checkCitations, List.mem_cons, forall_eq_or_imp]
    split
    · rename_i e he
      constructor
      · intro h; cases h
      · rintro ⟨h, -⟩; rw [checkCitation_ok.2 h] at he; cases he
    · rename_i he
      rw [checkCitations_ok]
      exact ⟨fun h => ⟨checkCitation_ok.1 he, h⟩, fun h => h.2⟩

/-! ## The view-relative check -/

-- @tg: implements:: [[openspec:certified-memory#View-relative check]]
/-- The memory check: every citation is accepted against `sg` and `v`, and the certificate is
accepted for `q` over the export of `sg` in `v`. -/
def checkMem (rules : List Rule) (sg : StatementGraph) (v : View) (q : Graph) (mc : MemCert) :
    Except String Unit :=
  match checkCitations sg v mc.cert mc.citations with
  | .error e => .error e
  | .ok () => checkQuery rules (sg.toRDF v) q mc.cert

-- @tg: implements:: [[openspec:certified-memory#View-relative check]]
/-- `checkMem` accepts exactly when every citation is accepted and `checkQuery` accepts on the
export. -/
theorem checkMem_ok {rules : List Rule} {sg : StatementGraph} {v : View} {q : Graph} {mc : MemCert} :
    checkMem rules sg v q mc = .ok () ↔
      (∀ ct ∈ mc.citations, ct.Accepted sg v mc.cert) ∧
        checkQuery rules (sg.toRDF v) q mc.cert = .ok () := by
  unfold checkMem
  split
  · rename_i e he
    constructor
    · intro h; cases h
    · rintro ⟨h, -⟩; rw [checkCitations_ok.2 h] at he; cases he
  · rename_i he
    exact ⟨fun h => ⟨checkCitations_ok.1 he, h⟩, fun h => h.2⟩

/-- `checkMem` as a Boolean, for tests. -/
def checkMemB (rules : List Rule) (sg : StatementGraph) (v : View) (q : Graph) (mc : MemCert) : Bool :=
  (checkMem rules sg v q mc).toBool

theorem checkMemB_ok {rules : List Rule} {sg : StatementGraph} {v : View} {q : Graph} {mc : MemCert}
    (h : checkMemB rules sg v q mc = true) : checkMem rules sg v q mc = .ok () := by
  unfold checkMemB at h
  cases hc : checkMem rules sg v q mc with
  | ok u => rfl
  | error e => rw [hc] at h; simp [Except.toBool] at h

/-! ## Soundness -/

-- @tg: implements:: [[openspec:certified-memory#Memory soundness]]
/-- An accepted memory check proves that the view's export RDFS-entails the query. -/
theorem checkMem_sound {sg : StatementGraph} {v : View} {q : Graph} {mc : MemCert}
    (h : checkMem RDFS.rdfsRules sg v q mc = .ok ()) : (sg.toRDF v).RDFSEntails q :=
  checkQuery_sound (checkMem_ok.1 h).2

-- @tg: implements:: [[openspec:certified-memory#Memory soundness]]
/-- The same under `rdfRules`: RDF entailment of the query by the view's export. -/
theorem checkMem_sound_rdf {sg : StatementGraph} {v : View} {q : Graph} {mc : MemCert}
    (h : checkMem RDFS.rdfRules sg v q mc = .ok ()) : (sg.toRDF v).RDFEntails q :=
  checkQuery_sound_rdf (checkMem_ok.1 h).2

-- @tg: implements:: [[openspec:certified-memory#Memory soundness]]
/-- The same under `simpleRules`, for a well-formed query: simple entailment. -/
theorem checkMem_sound_simple {sg : StatementGraph} {v : View} {q : Graph} {mc : MemCert}
    (hq : ∀ t ∈ q, t.WellFormed) (h : checkMem RDFS.simpleRules sg v q mc = .ok ()) :
    (sg.toRDF v).SimpleEntails q :=
  checkQuery_sound_simple hq (checkMem_ok.1 h).2

-- @tg: implements:: [[openspec:certified-memory#Memory soundness]]
/-- Every citation of an accepted memory check names a record of `sg`, live in `v`, whose base
triple is the conclusion of the cited `fact` node. -/
theorem checkMem_cites {rules : List Rule} {sg : StatementGraph} {v : View} {q : Graph}
    {mc : MemCert} (h : checkMem rules sg v q mc = .ok ()) :
    ∀ ct ∈ mc.citations, ∃ r ∈ sg.records, r.eid = ct.eid ∧ r.live v = true ∧
      ∃ n ∈ mc.cert.nodes, n.id = ct.node ∧ n.rule = "fact" ∧ n.conclusion = r.base := by
  intro ct hct
  obtain ⟨r, hr, hl, n, hn, hf, hc⟩ := (checkMem_ok.1 h).1 ct hct
  obtain ⟨hmem, he⟩ := StatementGraph.mem_of_find? hr
  exact ⟨r, hmem, he, hl, n, List.mem_of_find?_eq_some hn, by simpa using List.find?_some hn, hf, hc⟩

/-! ## Membership is all that matters -/

/-- Satisfaction of a graph depends only on its members. -/
theorem SimpleInterp.satisfies_congr {I : SimpleInterp} {g h : Graph} (e : ∀ t, t ∈ g ↔ t ∈ h) :
    I.Satisfies g ↔ I.Satisfies h := by
  unfold SimpleInterp.Satisfies
  simp only [e]

-- @tg: implements:: [[openspec:certified-memory#Checks on exported files]]
/-- RDFS entailment depends only on the members of the entailing graph. -/
theorem rdfsEntails_congr {g h q : Graph} (e : ∀ t, t ∈ g ↔ t ∈ h) :
    g.RDFSEntails q ↔ h.RDFSEntails q := by
  unfold Graph.RDFSEntails
  simp only [SimpleInterp.satisfies_congr e]

/-- RDF entailment depends only on the members of the entailing graph. -/
theorem rdfEntails_congr {g h q : Graph} (e : ∀ t, t ∈ g ↔ t ∈ h) :
    g.RDFEntails q ↔ h.RDFEntails q := by
  unfold Graph.RDFEntails
  simp only [SimpleInterp.satisfies_congr e]

/-- Simple entailment depends only on the members of the entailing graph. -/
theorem simpleEntails_congr {g h q : Graph} (e : ∀ t, t ∈ g ↔ t ∈ h) :
    g.SimpleEntails q ↔ h.SimpleEntails q := by
  unfold Graph.SimpleEntails
  simp only [SimpleInterp.satisfies_congr e]

-- @tg: implements:: [[openspec:certified-memory#Checks on exported files]]
/-- A memory check of the records decoded from an exported file proves that the file's graph
itself RDFS-entails the query: `decode` makes the export and the file have the same members
(`toRDF_decode`), and entailment depends only on members. -/
theorem checkMemRDF_sound {v : View} {g q : Graph} {sg : StatementGraph} {mc : MemCert}
    (hd : decode v g = .ok sg) (h : checkMem RDFS.rdfsRules sg v q mc = .ok ()) :
    g.RDFSEntails q :=
  (rdfsEntails_congr (toRDF_decode hd).2).1 (checkMem_sound h)

/-- The same in RDF entailment. -/
theorem checkMemRDF_sound_rdf {v : View} {g q : Graph} {sg : StatementGraph} {mc : MemCert}
    (hd : decode v g = .ok sg) (h : checkMem RDFS.rdfRules sg v q mc = .ok ()) :
    g.RDFEntails q :=
  (rdfEntails_congr (toRDF_decode hd).2).1 (checkMem_sound_rdf h)

/-! ## The checker reads the graph only through its facts -/

/-- A graph is consulted by the checker only to test that the conclusion of a `fact` node is a
member. Two graphs that agree on the facts of the nodes `ns` are the same to it. -/
def FactsAgree (g h : Graph) (ns : List Cert.Node) : Prop :=
  ∀ n ∈ ns, n.rule = "fact" → (n.conclusion ∈ g ↔ n.conclusion ∈ h)

theorem checkNode_congr {rules : List Rule} {g h : Graph} {done : Array Triple} {n : Cert.Node}
    (e : n.rule = "fact" → (n.conclusion ∈ g ↔ n.conclusion ∈ h)) :
    checkNode rules g done n = checkNode rules h done n := by
  unfold checkNode
  by_cases hf : n.rule = "fact"
  · simp only [hf, e hf]
  · simp only [hf, ↓reduceIte]

theorem checkNodes_congr {rules : List Rule} {g h : Graph} :
    ∀ {ns : List Cert.Node} {done : Array Triple}, FactsAgree g h ns →
      checkNodes rules g ns done = checkNodes rules h ns done
  | [], _, _ => rfl
  | n :: ns, done, e => by
    simp only [checkNodes]
    rw [checkNode_congr (e n (List.mem_cons_self ..))]
    split
    · rfl
    · exact checkNodes_congr fun m hm => e m (List.mem_cons_of_mem _ hm)

-- @tg: implements:: [[openspec:certified-memory#Retraction impact]]
/-- `checkCert` depends on the graph only through the membership of `fact` conclusions. -/
theorem checkCert_congr {rules : List Rule} {g h : Graph} {c : Certificate}
    (e : FactsAgree g h c.nodes) : checkCert rules g c = checkCert rules h c :=
  checkNodes_congr e

theorem checkQuery_congr {rules : List Rule} {g h q : Graph} {c : Certificate}
    (e : FactsAgree g h c.nodes) : checkQuery rules g q c = checkQuery rules h q c := by
  unfold checkQuery
  rw [checkCert_congr e]

/-! ## Strict citations -/

/-- A triple every view exports for a record: its reifying triple or a clock. -/
def Record.always (r : Record) (t : Triple) : Bool := t == r.reifying || r.clocks.contains t

/-- A node is strict: it is no fact, or it is cited by a record live in `v` whose base triple it
is, or it is the reifying or a clock triple of a record. -/
def nodeStrict (sg : StatementGraph) (v : View) (cts : List Citation) (n : Cert.Node) : Bool :=
  n.rule != "fact" ||
    cts.any (fun ct => ct.node == n.id &&
      match sg.find? ct.eid with
      | some r => r.live v && n.conclusion == r.base
      | none => false) ||
    sg.records.any (·.always n.conclusion)

-- @tg: implements:: [[openspec:certified-memory#Strict citations]]
/-- Whether a memory certificate is strict in `v`. -/
def isStrict (sg : StatementGraph) (v : View) (mc : MemCert) : Bool :=
  mc.cert.nodes.all (nodeStrict sg v mc.citations)

-- @tg: implements:: [[openspec:certified-memory#Strict citations]]
/-- Strictness: every `fact` node is cited by a record live in `v` whose base triple it is, or is
the reifying or a clock triple of a record of `sg`. -/
def Strict (sg : StatementGraph) (v : View) (mc : MemCert) : Prop :=
  ∀ n ∈ mc.cert.nodes, n.rule = "fact" →
    (∃ ct ∈ mc.citations, ct.node = n.id ∧
      ∃ r, sg.find? ct.eid = some r ∧ r.live v = true ∧ n.conclusion = r.base) ∨
    ∃ r ∈ sg.records, n.conclusion = r.reifying ∨ n.conclusion ∈ r.clocks

-- @tg: implements:: [[openspec:certified-memory#Strict citations]]
/-- `isStrict` decides `Strict`. -/
theorem isStrict_iff {sg : StatementGraph} {v : View} {mc : MemCert} :
    isStrict sg v mc = true ↔ Strict sg v mc := by
  unfold isStrict Strict
  simp only [List.all_eq_true]
  refine forall_congr' fun n => forall_congr' fun _ => ?_
  unfold nodeStrict
  by_cases hf : n.rule = "fact"
  · have hcit : (mc.citations.any fun ct => ct.node == n.id &&
          match sg.find? ct.eid with
          | some r => r.live v && n.conclusion == r.base
          | none => false) = true ↔
        ∃ ct ∈ mc.citations, ct.node = n.id ∧
          ∃ r, sg.find? ct.eid = some r ∧ r.live v = true ∧ n.conclusion = r.base := by
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      refine exists_congr fun ct => and_congr_right fun _ => and_congr_right fun _ => ?_
      cases sg.find? ct.eid with
      | none => simp
      | some r => simp
    have hal : sg.records.any (·.always n.conclusion) = true ↔
        ∃ r ∈ sg.records, n.conclusion = r.reifying ∨ n.conclusion ∈ r.clocks := by
      simp [Record.always, List.any_eq_true]
    simp only [hf, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, hcit, hal, true_implies]
  · simp [hf]

/-- The facts of a strict certificate are in the export of the view. -/
private theorem always_mem {sg : StatementGraph} {v : View} {r : Record} (hr : r ∈ sg.records)
    {t : Triple} (h : t = r.reifying ∨ t ∈ r.clocks) : t ∈ sg.toRDF v :=
  StatementGraph.mem_toRDF.2 ⟨r, hr, Record.mem_triples.2 (by rcases h with h | h <;> simp [h])⟩

private theorem base_mem {sg : StatementGraph} {v : View} {r : Record} (hr : r ∈ sg.records)
    (hl : r.live v = true) : r.base ∈ sg.toRDF v :=
  StatementGraph.mem_toRDF.2 ⟨r, hr, Record.mem_triples.2 (.inr (.inr ⟨hl, rfl⟩))⟩

/-! ## Retraction impact -/

/-- A citation loses its support from `v₁` to `v₂`: its record is live in `v₁` and not in `v₂`. -/
def lost (sg : StatementGraph) (v₁ v₂ : View) (ct : Citation) : Bool :=
  match sg.find? ct.eid with
  | some r => r.live v₁ && !r.live v₂
  | none => false

/-- A certificate is impacted from `v₁` to `v₂`: one of its citations loses its support. -/
def impacted (sg : StatementGraph) (v₁ v₂ : View) (mc : MemCert) : Bool :=
  mc.citations.any (lost sg v₁ v₂)

-- @tg: implements:: [[openspec:certified-memory#Retraction impact]]
/-- The certificates of `cs` with a citation whose record is live in `v₁` and not in `v₂`. -/
def impact (sg : StatementGraph) (v₁ v₂ : View) (cs : List MemCert) : List MemCert :=
  cs.filter (impacted sg v₁ v₂)

theorem mem_impact {sg : StatementGraph} {v₁ v₂ : View} {cs : List MemCert} {mc : MemCert} :
    mc ∈ impact sg v₁ v₂ cs ↔ mc ∈ cs ∧ ∃ ct ∈ mc.citations, ∃ r, sg.find? ct.eid = some r ∧
      r.live v₁ = true ∧ r.live v₂ = false := by
  unfold impact impacted
  simp only [List.mem_filter, List.any_eq_true]
  refine and_congr_right fun _ => exists_congr fun ct => and_congr_right fun _ => ?_
  unfold lost
  cases sg.find? ct.eid with
  | none => simp
  | some r => simp

-- @tg: implements:: [[openspec:certified-memory#Retraction impact]]
/-- A strict certificate accepted in `v₁` and not impacted from `v₁` to `v₂` is accepted in
`v₂`: its cited records are still live, and every other fact is a reifying or clock triple,
which every view exports; the checker reads the graph only through those facts. -/
theorem unimpacted_checks {rules : List Rule} {sg : StatementGraph} {v₁ v₂ : View} {q : Graph}
    {mc : MemCert} (hs : isStrict sg v₁ mc = true) (h₁ : checkMem rules sg v₁ q mc = .ok ())
    (hn : mc ∉ impact sg v₁ v₂ [mc]) : checkMem rules sg v₂ q mc = .ok () := by
  have keep : ∀ ct ∈ mc.citations, ∀ r, sg.find? ct.eid = some r → r.live v₁ = true →
      r.live v₂ = true := by
    intro ct hct r hr hl
    cases h2 : r.live v₂ with
    | true => rfl
    | false => exact absurd (mem_impact.2 ⟨List.mem_singleton_self _, ct, hct, r, hr, hl, h2⟩) hn
  obtain ⟨hcit, hq⟩ := checkMem_ok.1 h₁
  refine checkMem_ok.2 ⟨fun ct hct => ?_, ?_⟩
  · obtain ⟨r, hr, hl, rest⟩ := hcit ct hct
    exact ⟨r, hr, keep ct hct r hr hl, rest⟩
  · rw [checkQuery_congr (h := sg.toRDF v₁)]
    · exact hq
    · intro n hnode hf
      rcases isStrict_iff.1 hs n hnode hf with ⟨ct, hct, -, r, hr, hl, hc⟩ | ⟨r, hr, ha⟩
      · have hmem := (StatementGraph.mem_of_find? hr).1
        rw [hc]
        exact iff_of_true (base_mem hmem (keep ct hct r hr hl)) (base_mem hmem hl)
      · exact iff_of_true (always_mem hr ha) (always_mem hr ha)

-- @tg: implements:: [[openspec:certified-memory#Retraction impact]]
/-- Conversely, an impacted certificate is rejected in `v₂`: the citation that lost its support
is not accepted there. So for a certificate accepted in `v₁`, impact is exact. -/
theorem impacted_rejected {rules : List Rule} {sg : StatementGraph} {v₁ v₂ : View} {q : Graph}
    {mc : MemCert} (hi : mc ∈ impact sg v₁ v₂ [mc]) : checkMem rules sg v₂ q mc ≠ .ok () := by
  intro h
  obtain ⟨-, ct, hct, r, hr, -, h2⟩ := mem_impact.1 hi
  obtain ⟨r', hr', hl', -⟩ := (checkMem_ok.1 h).1 ct hct
  rw [hr] at hr'
  cases hr'
  rw [h2] at hl'
  cases hl'

end LeanRDF.Statements
