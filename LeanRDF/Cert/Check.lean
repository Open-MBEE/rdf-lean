module
public import LeanRDF.Cert.Match
public import LeanRDF.Cert.Envelope
public import LeanRDF.Core.Index
public import LeanRDF.Entailment.Soundness

@[expose] public section

/-!
# Certificates and the checker

A certificate is a proof DAG: nodes numbered from 0, each a conclusion with the rule that
justifies it and the ids of its premises, which must be earlier nodes. The checker accepts a
node when it is a fact of the graph, or when matching the rule's body against the premises
yields an instance whose head is the conclusion. `check_sound` and `checkQuery_sound` turn an
accepted certificate into `Derives` and into RDFS entailment; `checkQuery_sound_rdf` and
`checkQuery_sound_simple` do the same for the RDF and simple regimes.
-/

namespace LeanRDF.Cert

/-- A node of a proof DAG. `rule` is `"fact"` for a triple of the graph. -/
structure Node where
  id : Nat
  conclusion : Triple
  rule : String
  premises : List Nat
  deriving Repr, BEq, DecidableEq, Inhabited

-- @tg: implements:: [[openspec:inconsistency#Clash certificates]]
/-- The clash of a clash certificate: a clash rule and the ids of its premise nodes, in the
rule's body order. -/
structure ClashRef where
  rule : String
  premises : List Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A certificate: the DAG, the ids of its goal nodes and an instance mapping for the blank
nodes of the query (RDF 1.1 Semantics §5.3); unmapped blank nodes map to themselves. -/
structure Certificate where
  version : Nat := 1
  nodes : List Node
  goals : List Nat
  mapping : List (BlankNode × Term) := []
  /-- The envelope of a version-2 certificate. The checker never reads it. -/
  envelope : Option Envelope := none
  /-- The clash of a clash certificate (version 2 only): the graph has no model. -/
  clash : Option ClashRef := none
  deriving Repr, BEq, Inhabited

/-- The instance mapping of a certificate. -/
def Certificate.mu (c : Certificate) (b : BlankNode) : Term :=
  ((c.mapping.find? (·.1 == b)).map (·.2)).getD (.bnode b)

theorem find?_map_eq_lookup {β : Type} (l : List (BlankNode × β)) (b : BlankNode) :
    (l.find? (·.1 == b)).map (·.2) = l.lookup b := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨k, v⟩ := p
    by_cases h : k = b
    · subst h; simp
    · have h1 : (k == b) = false := by simpa using h
      have h2 : (b == k) = false := by simpa using fun e => h e.symm
      simp only [List.find?_cons, h1, List.lookup, h2]
      exact ih

/-- The instance mapping of a certificate as a function that looks blank nodes up in a hash
map built once; equal to `Certificate.mu` (`muFast_eq`). -/
def Certificate.muFast (c : Certificate) : BlankNode → Term :=
  let m := Index.assocMap c.mapping
  fun b => (m[b]?).getD (.bnode b)

theorem Certificate.muFast_eq (c : Certificate) : c.muFast = c.mu := by
  funext b
  simp only [Certificate.muFast, Certificate.mu, Index.getElem?_assocMap, find?_map_eq_lookup]

/-- The conclusions of the premise ids; each id must name an already accepted node. -/
def premiseTriples (done : Array Triple) : List Nat → Except String (List Triple)
  | [] => .ok []
  | i :: is =>
    match done[i]? with
    | none => .error s!"premise {i} is not an earlier node"
    | some t =>
      match premiseTriples done is with
      | .error e => .error e
      | .ok ts => .ok (t :: ts)

theorem premiseTriples_mem {done : Array Triple} {is : List Nat} {ps : List Triple}
    (h : premiseTriples done is = .ok ps) : ∀ p ∈ ps, p ∈ done := by
  induction is generalizing ps with
  | nil => cases h; intro p hp; exact absurd hp List.not_mem_nil
  | cons i is ih =>
    simp only [premiseTriples] at h
    split at h
    · cases h
    rename_i t ht
    split at h
    · cases h
    rename_i ts hts
    cases h
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Array.mem_of_getElem? ht
    · exact ih hts p hp

/-- Check one node against the nodes accepted before it. -/
def checkNode (rules : List Rule) (g : Graph) (done : Array Triple) (n : Node) :
    Except String Triple :=
  if n.id ≠ done.size then .error s!"node {n.id}: expected id {done.size}"
  else if n.rule = "fact" then
    if n.premises = [] ∧ n.conclusion ∈ g then .ok n.conclusion
    else .error s!"node {n.id}: not a fact of the graph"
  else
    match rules.find? (·.name == n.rule) with
    | none => .error s!"node {n.id}: unknown rule {n.rule}"
    | some r =>
      match premiseTriples done n.premises with
      | .error e => .error s!"node {n.id}: {e}"
      | .ok ps =>
        match matchBody [] r.body ps with
        | none => .error s!"node {n.id}: premises do not match the body of {r.name}"
        | some σ =>
          if r.guards.all (·.check σ.toSubst) ∧ r.head.apply σ.toSubst = n.conclusion then
            .ok n.conclusion
          else .error s!"node {n.id}: a guard fails or the conclusion is not the head of {r.name}"

/-- An accepted node is derivable when every earlier accepted node is. -/
theorem checkNode_sound {rules : List Rule} {g : Graph} {done : Array Triple} {n : Node}
    {t : Triple} (hdone : ∀ u ∈ done, Derives rules g u) (h : checkNode rules g done n = .ok t) :
    Derives rules g t := by
  unfold checkNode at h
  split at h
  · cases h
  split at h
  · split at h
    · rename_i hf; cases h; exact .fact hf.2
    · cases h
  split at h
  · cases h
  rename_i r hr
  split at h
  · cases h
  rename_i ps hps
  split at h
  · cases h
  rename_i σ hσ
  split at h
  · rename_i hok
    obtain ⟨hguards, hhead⟩ := hok
    cases h
    have d := Derives.apply r σ.toSubst (List.mem_of_find?_eq_some hr)
      (fun gd hgd => Guard.check_sound (List.all_eq_true.1 hguards gd hgd))
      (fun b hb => by
        obtain ⟨p, hp, hfit⟩ := (matchBody_spec hσ).2 b hb
        rw [hfit.apply]
        exact hdone p (premiseTriples_mem hps p hp))
    rw [hhead] at d
    exact d
  · cases h

/-- Check the nodes in order, accumulating accepted conclusions. -/
def checkNodes (rules : List Rule) (g : Graph) : List Node → Array Triple → Except String (Array Triple)
  | [], done => .ok done
  | n :: ns, done =>
    match checkNode rules g done n with
    | .error e => .error e
    | .ok t => checkNodes rules g ns (done.push t)

theorem checkNodes_sound {rules : List Rule} {g : Graph} {ns : List Node} {done out : Array Triple}
    (hdone : ∀ u ∈ done, Derives rules g u) (h : checkNodes rules g ns done = .ok out) :
    ∀ u ∈ out, Derives rules g u := by
  induction ns generalizing done with
  | nil => cases h; exact hdone
  | cons n ns ih =>
    simp only [checkNodes] at h
    split at h
    · cases h
    rename_i t ht
    refine ih (fun u hu => ?_) h
    rcases Array.mem_push.1 hu with hu | rfl
    · exact hdone u hu
    · exact checkNode_sound hdone ht

-- @tg: implements:: [[openspec:certificates#Checker]]
/-- Check every node of a certificate; the result lists the accepted conclusions by id. -/
def checkCert (rules : List Rule) (g : Graph) (c : Certificate) : Except String (Array Triple) :=
  checkNodes rules g c.nodes #[]

/-- Check a certificate and return the conclusion of its first goal. -/
def check (rules : List Rule) (g : Graph) (c : Certificate) : Except String Triple :=
  match checkCert rules g c with
  | .error e => .error e
  | .ok ts =>
    match c.goals with
    | [] => .error "no goal"
    | i :: _ =>
      match ts[i]? with
      | some t => .ok t
      | none => .error s!"goal {i} is not a node"

theorem checkCert_sound {rules : List Rule} {g : Graph} {c : Certificate} {ts : Array Triple}
    (h : checkCert rules g c = .ok ts) : ∀ u ∈ ts, Derives rules g u :=
  checkNodes_sound (fun u hu => absurd hu (by simp)) h

-- @tg: implements:: [[openspec:certificates#Checker soundness]]
/-- Soundness of the checker: an accepted certificate yields a derivation of its goal. -/
theorem check_sound {rules : List Rule} {g : Graph} {c : Certificate} {t : Triple}
    (h : check rules g c = .ok t) : Derives rules g t := by
  unfold check at h
  split at h
  · cases h
  rename_i ts hts
  split at h
  · cases h
  split at h
  · rename_i ht; cases h; exact checkCert_sound hts _ (Array.mem_of_getElem? ht)
  · cases h

/-- `check` as a Boolean against an expected goal, for `native_decide` in tests. -/
def checkB (rules : List Rule) (g : Graph) (c : Certificate) (t : Triple) : Bool :=
  match check rules g c with
  | .ok u => u == t
  | .error _ => false

theorem checkB_sound {rules : List Rule} {g : Graph} {c : Certificate} {t : Triple}
    (h : checkB rules g c t = true) : Derives rules g t := by
  unfold checkB at h
  split at h
  · rename_i u hu
    have : u = t := by simpa using h
    subst this
    exact check_sound hu
  · cases h

/-- Check a certificate for a query graph: every triple of the query, instantiated by the
certificate's mapping, must be an accepted conclusion. The accepted conclusions are put in a
hash set and the mapping in a hash map, once, so the check is linear in the query and the
certificate. -/
def checkQuery (rules : List Rule) (g q : Graph) (c : Certificate) : Except String Unit :=
  match checkCert rules g c with
  | .error e => .error e
  | .ok ts =>
    let done : Std.HashSet Triple := Std.HashSet.ofList ts.toList
    let mu := c.muFast
    if q.toList.all (fun t => done.contains (t.instantiate mu)) then .ok ()
    else .error "a query triple is not among the certified conclusions"

theorem checkQuery_derives {rules : List Rule} {g q : Graph} {c : Certificate}
    (h : checkQuery rules g q c = .ok ()) : ∀ t ∈ q, Derives rules g (t.instantiate c.mu) := by
  unfold checkQuery at h
  split at h
  · cases h
  rename_i ts hts
  simp only at h
  split at h
  · rename_i hall
    intro t ht
    have := List.all_eq_true.1 hall t (Graph.mem_toList.2 ht)
    rw [Std.HashSet.contains_ofList, List.contains_iff_mem, Array.mem_toList_iff,
      Certificate.muFast_eq] at this
    exact checkCert_sound hts _ this
  · cases h

/-- Soundness for queries: a certificate accepted for `q` under `rdfsRules` proves that `g`
RDFS-entails `q`. -/
theorem checkQuery_sound {g q : Graph} {c : Certificate}
    (h : checkQuery RDFS.rdfsRules g q c = .ok ()) : g.RDFSEntails q :=
  Derives.sound_graph c.mu (checkQuery_derives h)

-- @tg: implements:: [[openspec:certificates#Checker soundness]] {since: "0.2.0"}
/-- Soundness for queries in RDF entailment: a certificate accepted for `q` under `rdfRules`
proves that `g` RDF-entails `q`. -/
theorem checkQuery_sound_rdf {g q : Graph} {c : Certificate}
    (h : checkQuery RDFS.rdfRules g q c = .ok ()) : g.RDFEntails q :=
  Derives.sound_graph_rdf c.mu (checkQuery_derives h)

/-- Soundness for queries in simple entailment: a certificate accepted for a well-formed `q`
under `simpleRules`, that is one whose nodes are facts, proves that `g` simply entails `q`. -/
theorem checkQuery_sound_simple {g q : Graph} {c : Certificate} (hq : ∀ t ∈ q, t.WellFormed)
    (h : checkQuery RDFS.simpleRules g q c = .ok ()) : g.SimpleEntails q :=
  Derives.sound_graph_simple c.mu hq fun t ht => Derives.mem_of_nil (checkQuery_derives h t ht)

/-- `checkQuery` as a Boolean, for `native_decide` in tests. -/
def checkQueryB (rules : List Rule) (g q : Graph) (c : Certificate) : Bool :=
  (checkQuery rules g q c).toBool

theorem checkQueryB_ok {rules : List Rule} {g q : Graph} {c : Certificate}
    (h : checkQueryB rules g q c = true) : checkQuery rules g q c = .ok () := by
  unfold checkQueryB at h
  cases hq : checkQuery rules g q c with
  | ok u => rfl
  | error e => rw [hq] at h; simp [Except.toBool] at h

theorem checkQueryB_sound {g q : Graph} {c : Certificate}
    (h : checkQueryB RDFS.rdfsRules g q c = true) : g.RDFSEntails q :=
  checkQuery_sound (checkQueryB_ok h)

/-! ## Checking modulo values -/

open Xsd

theorem _root_.LeanRDF.Term.isSubject_vnorm (ds : List DType) (t : Term) :
    (t.vnorm ds).isSubject = t.isSubject := by
  cases t <;> rfl

theorem _root_.LeanRDF.Term.isPredicate_vnorm (ds : List DType) (t : Term) :
    (t.vnorm ds).isPredicate = t.isPredicate := by
  cases t <;> rfl

theorem _root_.LeanRDF.Term.isObject_vnorm (ds : List DType) (t : Term) :
    (t.vnorm ds).isObject = t.isObject := by
  induction t with
  | triple s p o _ _ ho =>
    simp only [Term.vnorm, Term.isObject, Term.isSubject_vnorm, Term.isPredicate_vnorm, ho]
  | _ => rfl

/-- Value normalization keeps a query well formed. -/
theorem _root_.LeanRDF.Graph.wellFormed_vnorm {ds : List DType} {q : Graph}
    (hq : ∀ t ∈ q, t.WellFormed) : ∀ t ∈ q.vnorm ds, t.WellFormed := by
  intro t ht
  obtain ⟨u, hu, rfl⟩ := Graph.mem_vnorm.1 ht
  have := hq u hu
  simp only [Triple.WellFormed, Triple.vnorm, Term.isSubject_vnorm, Term.isPredicate_vnorm,
    Term.isObject_vnorm] at this ⊢
  exact this

-- @tg: implements:: [[openspec:certificates#Checking modulo values]]
/-- Check a certificate for `q` over `g` modulo the values of the recognized datatypes `ds`: the
certificate is checked by `checkQuery` against the value normalizations of both graphs, so its
fact nodes are triples of `g.vnorm ds` and its goals instances of `q.vnorm ds`. -/
def checkQueryOver (ds : List DType) (rules : List Rule) (g q : Graph) (c : Certificate) :
    Except String Unit :=
  checkQuery rules (g.vnorm ds) (q.vnorm ds) c

-- @tg: implements:: [[openspec:certificates#Checking modulo values]]
/-- Soundness over recognized datatypes: a certificate accepted for `q` under `rdfsRulesOver ds`
proves that `g` RDFS-entails `q` recognizing `ds`. -/
theorem checkQueryOver_sound {ds : List DType} {g q : Graph} {c : Certificate}
    (h : checkQueryOver ds (RDFS.rdfsRulesOver ds) g q c = .ok ()) : g.RDFSEntailsOver ds q := by
  intro I hI hg
  apply (I.satisfies_vnorm q).1
  exact Derives.satisfies_graph rdfsRulesOver_sound c.mu (checkQuery_derives h) I.toSimpleInterp
    hI.toRDFSXsdCore (fun _ hx => hI.1.1.IP_IR hx) ((I.satisfies_vnorm g).2 hg)

-- @tg: implements:: [[openspec:certificates#Checking modulo values]]
/-- Soundness over recognized datatypes in RDF entailment: a certificate accepted for `q` under
`rdfRulesOver ds` proves that `g` RDF-entails `q` recognizing `ds`. -/
theorem checkQueryOver_sound_rdf {ds : List DType} {g q : Graph} {c : Certificate}
    (h : checkQueryOver ds (RDFS.rdfRulesOver ds) g q c = .ok ()) : g.RDFEntailsOver ds q := by
  intro I hI hg
  apply (I.satisfies_vnorm q).1
  exact Derives.satisfies_graph rdfRulesOver_sound c.mu (checkQuery_derives h) I.toSimpleInterp
    hI.toRDFXsdCore (fun _ hx => RDFConditions.IP_IR hI.1 hx) ((I.satisfies_vnorm g).2 hg)

-- @tg: implements:: [[openspec:certificates#Checking modulo values]]
/-- Soundness over recognized datatypes in D-entailment: a certificate accepted for a
well-formed `q` under `simpleRules`, one of fact nodes of `g.vnorm ds`, proves that `g`
D-entails `q` recognizing `ds`. -/
theorem checkQueryOver_sound_d {ds : List DType} {g q : Graph} {c : Certificate}
    (hq : ∀ t ∈ q, t.WellFormed) (h : checkQueryOver ds RDFS.simpleRules g q c = .ok ()) :
    g.DEntailsOver ds q := by
  intro I hg
  apply (I.satisfies_vnorm q).1
  exact checkQuery_sound_simple (Graph.wellFormed_vnorm hq) h I.toSimpleInterp
    ((I.satisfies_vnorm g).2 hg)

-- @tg: implements:: [[openspec:rdfs-entailment#Value comparison guards]] {note: "domain rules"}
/-- Soundness over recognized datatypes with domain rules, such as rules with comparison guards:
a certificate accepted under `rdfsRulesOver ds ++ extra`, where every rule of `extra` is sound
in the RDFS interpretations recognizing `ds` of a class `C`, proves that every such
interpretation in `C` that satisfies `g` satisfies `q`. -/
theorem checkQueryOver_sound_with {ds : List DType} {extra : List Rule} {C : SimpleInterp → Prop}
    (hx : ∀ r ∈ extra, r.SoundIn (fun I => RDFSXsdCore ds I ∧ C I)) {g q : Graph}
    {c : Certificate} (h : checkQueryOver ds (RDFS.rdfsRulesOver ds ++ extra) g q c = .ok ()) :
    ∀ I : XsdInterp ds, I.IsRDFS → C I.toSimpleInterp → I.Satisfies g → I.Satisfies q := by
  intro I hI hC hg
  apply (I.satisfies_vnorm q).1
  exact Derives.satisfies_graph (C := fun I => RDFSXsdCore ds I ∧ C I) (fun r hr => by
      rcases List.mem_append.1 hr with hr | hr
      · exact (rdfsRulesOver_sound r hr).mono fun _ h => h.1
      · exact hx r hr) c.mu (checkQuery_derives h) I.toSimpleInterp
    ⟨hI.toRDFSXsdCore, hC⟩ (fun _ hx => hI.1.1.IP_IR hx) ((I.satisfies_vnorm g).2 hg)

/-- `checkQueryOver` as a Boolean, for `native_decide` in tests. -/
def checkQueryOverB (ds : List DType) (rules : List Rule) (g q : Graph) (c : Certificate) : Bool :=
  (checkQueryOver ds rules g q c).toBool

theorem checkQueryOverB_ok {ds : List DType} {rules : List Rule} {g q : Graph} {c : Certificate}
    (h : checkQueryOverB ds rules g q c = true) : checkQueryOver ds rules g q c = .ok () :=
  checkQueryB_ok h

end LeanRDF.Cert
