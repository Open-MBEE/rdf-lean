module
public import LeanRDF.Cert.Check
public import LeanRDF.Cert.Clash

@[expose] public section

/-!
# The kernel checker

A copy of the checker that the kernel can evaluate, for `decide +kernel` on concrete data. The
compiled checker (`LeanRDF.Cert.Check`) runs over `Graph`, a hash set of triples, and the kernel
cannot reduce `String.hash`. This one runs over `List Triple`: membership is `List.contains`
under the derived `DecidableEq Triple`, the accepted conclusions are a list, the mapping is
`Certificate.mu` (a list lookup), and the results are `Option` and `Bool`, with no error
strings.

It accepts only rules whose guards are kernel-safe (`Guard.kernelSafe`): the guards whose check
only matches a term and compares an IRI. `containerMembership` and `illTypedString` call
`String.drop`, `String.toNat?` and `Xsd.isStringLexical`, and the value guards (`valueIn`,
`containsIllTyped`, `valueCompare`) read lexical forms; the kernel reduces none of them.

The kernel checker has no soundness proof of its own: `checkK_ok`, `checkQueryK_ok` and
`checkClashK_ok` prove that it accepts only what the compiled checker accepts, and the soundness
theorems are corollaries of `check_sound`, `checkQuery_sound*` and `checkClash_sound*`.
-/

namespace LeanRDF.Cert

/-- A guard the kernel can evaluate: it matches on a term and at most compares an IRI with
`xsd:string`. -/
def _root_.LeanRDF.Guard.kernelSafe : Guard → Bool
  | .stringLiteral _ | .langLiteral _ | .dirLangLiteral _ => true
  | .containerMembership _ | .illTypedString _ | .valueIn _ _ | .containsIllTyped _ _
  | .valueCompare _ _ _ => false

/-- The conclusions of the premise ids, over a list of accepted conclusions. -/
def premiseTriplesK (done : List Triple) : List Nat → Option (List Triple)
  | [] => some []
  | i :: is =>
    match done[i]? with
    | none => none
    | some t =>
      match premiseTriplesK done is with
      | none => none
      | some ts => some (t :: ts)

theorem premiseTriplesK_ok {done : List Triple} {is : List Nat} {ps : List Triple}
    (h : premiseTriplesK done is = some ps) : premiseTriples done.toArray is = .ok ps := by
  induction is generalizing ps with
  | nil => cases h; rfl
  | cons i is ih =>
    simp only [premiseTriplesK] at h
    split at h
    · cases h
    rename_i t ht
    split at h
    · cases h
    rename_i ts hts
    cases h
    have ht' : done.toArray[i]? = some t := by simpa using ht
    simp only [premiseTriples, ht', ih hts]

/-- Check one node against the nodes accepted before it; a rule with a guard that is not
kernel-safe is rejected. -/
def checkNodeK (rules : List Rule) (gl : List Triple) (done : List Triple) (n : Node) :
    Option Triple :=
  if n.id ≠ done.length then none
  else if n.rule = "fact" then
    if n.premises = [] ∧ gl.contains n.conclusion = true then some n.conclusion else none
  else
    match rules.find? (·.name == n.rule) with
    | none => none
    | some r =>
      if r.guards.all Guard.kernelSafe then
        match premiseTriplesK done n.premises with
        | none => none
        | some ps =>
          match matchBody [] r.body ps with
          | none => none
          | some σ =>
            if r.guards.all (·.check σ.toSubst) ∧ r.head.apply σ.toSubst = n.conclusion then
              some n.conclusion
            else none
      else none

/-- Check the nodes in order, appending accepted conclusions. -/
def checkNodesK (rules : List Rule) (gl : List Triple) : List Node → List Triple → Option (List Triple)
  | [], done => some done
  | n :: ns, done =>
    match checkNodeK rules gl done n with
    | none => none
    | some t => checkNodesK rules gl ns (done ++ [t])

-- @tg: implements:: [[openspec:kernel-check#Kernel checker]]
/-- Check every node of a certificate; the result lists the accepted conclusions by id. -/
def checkCertK (rules : List Rule) (gl : List Triple) (c : Certificate) : Option (List Triple) :=
  checkNodesK rules gl c.nodes []

-- @tg: implements:: [[openspec:kernel-check#Kernel checker]]
/-- Check a certificate against an expected goal: the conclusion of its first goal is `t`. -/
def checkK (rules : List Rule) (gl : List Triple) (c : Certificate) (t : Triple) : Bool :=
  match checkCertK rules gl c with
  | none => false
  | some ts =>
    match c.goals with
    | [] => false
    | i :: _ => ts[i]? == some t

-- @tg: implements:: [[openspec:kernel-check#Kernel checker]]
/-- Check a certificate for a query: every query triple, instantiated by the certificate's
mapping, is an accepted conclusion. -/
def checkQueryK (rules : List Rule) (gl ql : List Triple) (c : Certificate) : Bool :=
  match checkCertK rules gl c with
  | none => false
  | some ts => ql.all fun t => ts.contains (t.instantiate c.mu)

-- @tg: implements:: [[openspec:kernel-check#Small certificates]]
/-- A certificate small enough for a kernel proof: at most 64 data triples, 8 query triples and
32 nodes, and every rule a node names, other than `fact`, has only kernel-safe guards. The bounds
were fixed by measuring `decide +kernel` on `rdfs11` chains (`Tests/Cert/Kernel.lean`). -/
def Certificate.isSmallK (rules : List Rule) (gl ql : List Triple) (c : Certificate) : Bool :=
  gl.length ≤ 64 && ql.length ≤ 8 && c.nodes.length ≤ 32 &&
    c.nodes.all fun n => n.rule == "fact" ||
      match rules.find? (·.name == n.rule) with
      | some r => r.guards.all Guard.kernelSafe
      | none => false

/-! ## Refinement -/

theorem checkNodeK_ok {rules : List Rule} {gl done : List Triple} {n : Node} {t : Triple}
    (h : checkNodeK rules gl done n = some t) :
    checkNode rules (Graph.ofList gl) done.toArray n = .ok t := by
  unfold checkNodeK at h
  unfold checkNode
  have hsize : done.toArray.size = done.length := List.size_toArray
  split at h
  · cases h
  rename_i hid
  rw [hsize, ite_eq_right hid]
  split at h
  · rename_i hf
    rw [ite_eq_left hf]
    split at h
    · rename_i hp
      cases h
      rw [ite_eq_left ⟨hp.1, Graph.mem_ofList.2 (List.contains_iff_mem.1 hp.2)⟩]
    · cases h
  rename_i hf
  rw [ite_eq_right hf]
  split at h
  · cases h
  rename_i r hr
  rw [hr]
  split at h
  · split at h
    · cases h
    rename_i ps hps
    simp only [premiseTriplesK_ok hps]
    split at h
    · cases h
    rename_i σ hσ
    simp only [hσ]
    split at h
    · rename_i hok; cases h; rw [ite_eq_left hok]
    · cases h
  · cases h

theorem checkNodesK_ok {rules : List Rule} {gl : List Triple} {ns : List Node} {done out : List Triple}
    (h : checkNodesK rules gl ns done = some out) :
    checkNodes rules (Graph.ofList gl) ns done.toArray = .ok out.toArray := by
  induction ns generalizing done with
  | nil => cases h; rfl
  | cons n ns ih =>
    simp only [checkNodesK] at h
    split at h
    · cases h
    rename_i t ht
    simp only [checkNodes, checkNodeK_ok ht]
    have := ih h
    simpa using this

theorem checkCertK_ok {rules : List Rule} {gl : List Triple} {c : Certificate} {ts : List Triple}
    (h : checkCertK rules gl c = some ts) : checkCert rules (Graph.ofList gl) c = .ok ts.toArray :=
  checkNodesK_ok h

-- @tg: implements:: [[openspec:kernel-check#Kernel checker refines the checker]]
/-- The kernel checker accepts a goal only when the compiled checker does. -/
theorem checkK_ok {rules : List Rule} {gl : List Triple} {c : Certificate} {t : Triple}
    (h : checkK rules gl c t = true) : check rules (Graph.ofList gl) c = .ok t := by
  unfold checkK at h
  split at h
  · cases h
  rename_i ts hts
  unfold check
  rw [checkCertK_ok hts]
  split at h
  · cases h
  rename_i i is hg
  simp only [hg]
  have hi : ts[i]? = some t := by simpa using h
  have : ts.toArray[i]? = some t := by simpa using hi
  rw [this]

-- @tg: implements:: [[openspec:kernel-check#Kernel checker refines the checker]]
/-- The kernel checker accepts a query certificate only when the compiled checker does. -/
theorem checkQueryK_ok {rules : List Rule} {gl ql : List Triple} {c : Certificate}
    (h : checkQueryK rules gl ql c = true) :
    checkQuery rules (Graph.ofList gl) (Graph.ofList ql) c = .ok () := by
  unfold checkQueryK at h
  split at h
  · cases h
  rename_i ts hts
  unfold checkQuery
  rw [checkCertK_ok hts]
  simp only
  rw [ite_eq_left]
  rw [List.all_eq_true]
  intro t ht
  have := List.all_eq_true.1 h t (Graph.mem_ofList.1 (Graph.mem_toList.1 ht))
  rw [Std.HashSet.contains_ofList, Certificate.muFast_eq, List.contains_iff_mem,
    Array.mem_toList_iff, List.mem_toArray]
  exact List.contains_iff_mem.1 this

/-- Check a clash certificate with the kernel checker: `checkClash` over a list of triples. -/
def checkClashK (rules : List Rule) (clashes : List ClashRule) (gl : List Triple) (c : Certificate) :
    Bool :=
  match checkCertK rules gl c with
  | none => false
  | some done =>
    match c.clash with
    | none => false
    | some k =>
      match clashes.find? (·.name == k.rule) with
      | none => false
      | some r =>
        if r.guards.all Guard.kernelSafe then
          match premiseTriplesK done k.premises with
          | none => false
          | some ps =>
            match matchBody [] r.body ps with
            | none => false
            | some σ => r.guards.all (·.check σ.toSubst)
        else false

-- @tg: implements:: [[openspec:kernel-check#Kernel checker refines the checker]]
/-- The kernel checker accepts a clash certificate only when the compiled clash checker does. -/
theorem checkClashK_ok {rules : List Rule} {clashes : List ClashRule} {gl : List Triple}
    {c : Certificate} (h : checkClashK rules clashes gl c = true) :
    checkClash rules clashes (Graph.ofList gl) c = .ok () := by
  unfold checkClashK at h
  split at h
  · cases h
  rename_i done hdone
  unfold checkClash
  rw [checkCertK_ok hdone]
  simp only
  split at h
  · cases h
  rename_i k hk
  simp only [hk]
  split at h
  · cases h
  rename_i r hr
  simp only [hr]
  split at h
  · split at h
    · cases h
    rename_i ps hps
    simp only [premiseTriplesK_ok hps]
    split at h
    · cases h
    rename_i σ hσ
    simp only [hσ, h, ite_true]
  · cases h

/-! ## Soundness, as corollaries -/

-- @tg: implements:: [[openspec:kernel-check#Kernel checker soundness]]
/-- An accepted kernel check gives a derivation of the goal. -/
theorem checkK_sound {rules : List Rule} {gl : List Triple} {c : Certificate} {t : Triple}
    (h : checkK rules gl c t = true) : Derives rules (Graph.ofList gl) t :=
  check_sound (checkK_ok h)

-- @tg: implements:: [[openspec:kernel-check#Kernel checker soundness]]
/-- An accepted kernel check under `rdfsRules` gives RDFS entailment. -/
theorem checkQueryK_sound {gl ql : List Triple} {c : Certificate}
    (h : checkQueryK RDFS.rdfsRules gl ql c = true) : (Graph.ofList gl).RDFSEntails (Graph.ofList ql) :=
  checkQuery_sound (checkQueryK_ok h)

-- @tg: implements:: [[openspec:kernel-check#Kernel checker soundness]]
/-- An accepted kernel check under `rdfRules` gives RDF entailment. -/
theorem checkQueryK_sound_rdf {gl ql : List Triple} {c : Certificate}
    (h : checkQueryK RDFS.rdfRules gl ql c = true) : (Graph.ofList gl).RDFEntails (Graph.ofList ql) :=
  checkQuery_sound_rdf (checkQueryK_ok h)

-- @tg: implements:: [[openspec:kernel-check#Kernel checker soundness]]
/-- An accepted kernel check under `simpleRules` for a well-formed query gives simple
entailment. -/
theorem checkQueryK_sound_simple {gl ql : List Triple} {c : Certificate} (hq : ∀ t ∈ ql, t.WellFormed)
    (h : checkQueryK RDFS.simpleRules gl ql c = true) :
    (Graph.ofList gl).SimpleEntails (Graph.ofList ql) :=
  checkQuery_sound_simple (fun t ht => hq t (Graph.mem_ofList.1 ht)) (checkQueryK_ok h)

end LeanRDF.Cert
