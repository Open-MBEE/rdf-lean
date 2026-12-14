import LeanRDFDecide.Instance
import LeanRDFDecide.Clash

/-!
# Certificates from the closure

The saturation trace is a certificate: every node is one the checker accepts (`Inv.accepted`).
A query certificate is the trace with the instance mapping found by `findInstance`; a clash
certificate is the trace with a `d-clash-string` clash on a closure triple whose object is an
ill-typed `xsd:string`. `certifyQuery_accepted` and `certifyClash_accepted` prove that the
existing checkers accept them, so the decision procedure never returns evidence they reject.
-/

namespace LeanRDF.Decide

open Cert Vocab

/-- The instance mapping of a substitution: each blank node of the query to its value. -/
def instMapping (q : Graph) (σ : PSubst) : List (BlankNode × Term) :=
  (queryBnodes q).map fun b => (b, σ.toSubst b.label)

theorem find?_mapping {L : List BlankNode} {f : BlankNode → Term} {b : BlankNode} (h : b ∈ L) :
    ((L.map fun b => (b, f b)).find? (·.1 == b)).map (·.2) = some (f b) := by
  induction L with
  | nil => exact absurd h List.not_mem_nil
  | cons a L ih =>
    by_cases hab : a = b
    · subst hab; simp
    · have hb : (a == b) = false := by simpa using hab
      simp only [List.map_cons, List.find?_cons, hb]
      exact ih ((List.mem_cons.1 h).resolve_left (Ne.symm hab))

/-- The certificate of an instance of `q` over the whole trace: the trace, the goals of the
instantiated query triples, and the instance mapping. -/
def certifyQuery (T : Trace) (q : Graph) (σ : PSubst) : Certificate :=
  { nodes := T.nodes.toList
    goals := q.toList.filterMap fun t => T.concl.findIdx? (· == (queryTPat t).apply σ.toSubst)
    mapping := instMapping q σ }

theorem certifyQuery_mu {T : Trace} {q : Graph} {σ : PSubst} {b : BlankNode} (hb : b ∈ queryBnodes q) :
    (certifyQuery T q σ).mu b = σ.toSubst b.label := by
  simp only [Certificate.mu, certifyQuery, instMapping, find?_mapping hb, Option.getD_some]

/-- The checker accepts the certificate of a found instance. -/
theorem certifyQuery_accepted {rules : List Rule} {g : Graph} {U : List Term} {T : Trace}
    (hT : Inv rules g U T) {q : Graph} {σ : PSubst} (h : findInstance T.concl q = some σ) :
    checkQuery rules g q (certifyQuery T q σ) = .ok () := by
  have hc : checkCert rules g (certifyQuery T q σ) = .ok T.concl := hT.accepted
  unfold checkQuery
  rw [hc]
  simp only
  rw [ite_eq_left]
  refine List.all_eq_true.2 fun t ht => ?_
  rw [Std.HashSet.contains_ofList, List.contains_iff_mem, Array.mem_toList_iff,
    Certificate.muFast_eq, triple_instantiate_eq t fun b hb => certifyQuery_mu
      (List.mem_flatMap.2 ⟨t, ht, hb⟩)]
  exact findInstance_some h t (Graph.mem_toList.1 ht)

/-! ## Clashes -/

/-- The object of a triple is an ill-typed `xsd:string` literal. -/
def illTypedObj (t : Triple) : Bool :=
  match t.o with
  | .lit (.typed s dt) => dt == xsd.string && !Xsd.isStringLexical s
  | _ => false

/-- The id of a closure triple with an ill-typed `xsd:string` object, if any. -/
def findClash (C : Array Triple) : Option Nat :=
  (List.range C.size).find? fun i => (C[i]?.map illTypedObj).getD false

theorem findClash_some {C : Array Triple} {i : Nat} (h : findClash C = some i) :
    ∃ t, C[i]? = some t ∧ illTypedObj t = true := by
  have := List.find?_some h
  cases hi : C[i]? with
  | none => rw [hi] at this; cases this
  | some t => rw [hi] at this; exact ⟨t, rfl, this⟩

theorem findClash_none {C : Array Triple} (h : findClash C = none) : ∀ t ∈ C, illTypedObj t = false := by
  intro t ht
  obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.1 ht
  have hlt : i < C.size := (Array.getElem?_eq_some_iff.1 hi).1
  have := List.find?_eq_none.1 h i (List.mem_range.2 hlt)
  rw [hi] at this
  simpa using this

/-- The clash certificate on the closure triple with id `i`, over the whole trace. -/
def certifyClash (T : Trace) (i : Nat) : Certificate :=
  { version := 2, nodes := T.nodes.toList, goals := [], clash := some ⟨dClashString.name, [i]⟩ }

/-- The checker accepts the clash certificate of a found clash, under any rule list. -/
theorem certifyClash_accepted {rules : List Rule} {g : Graph} {U : List Term} {T : Trace}
    (hT : Inv rules g U T) {i : Nat} (h : findClash T.concl = some i) :
    checkClash rules rdfsClashRules g (certifyClash T i) = .ok () := by
  obtain ⟨t, hti, hill⟩ := findClash_some h
  have hc : checkCert rules g (certifyClash T i) = .ok T.concl := hT.accepted
  obtain ⟨s, p, o⟩ := t
  unfold illTypedObj at hill
  unfold checkClash
  rw [hc]
  simp only [certifyClash, rdfsClashRules, dClashString, List.find?_cons, beq_self_eq_true,
    premiseTriples, hti, matchBody, matchTPat, matchPat, PSubst.find?]
  split at hill
  · rename_i s' dt ho
    subst ho
    simp [List.all_cons, Guard.check, PSubst.toSubst, PSubst.find?, hill]
  · cases hill

/-! ## Pruning

The certificates above carry the whole trace. The certificates the procedure returns keep only
the nodes their goals or clash depend on, renumbered. Pruning is untrusted: the pruned
certificate is returned only when its checker accepts it, and the whole-trace certificate
otherwise, so the acceptance theorems do not depend on it. -/

/-- The nodes that the roots depend on. -/
def neededMask (nodes : Array Node) (roots : List Nat) : Array Bool := Id.run do
  let mut need := Array.replicate nodes.size false
  for r in roots do
    if r < nodes.size then need := need.set! r true
  for k in [0:nodes.size] do
    let i := nodes.size - 1 - k
    if need[i]! then
      for p in nodes[i]!.premises do
        if p < nodes.size then need := need.set! p true
  return need

/-- Keep the nodes the roots depend on, renumbered in order; with the new id of every old id. -/
def pruneNodes (nodes : Array Node) (roots : List Nat) : Array Node × Array (Option Nat) := Id.run do
  let need := neededMask nodes roots
  let mut newId : Array (Option Nat) := Array.replicate nodes.size none
  let mut out : Array Node := #[]
  for i in [0:nodes.size] do
    if need[i]! then
      newId := newId.set! i (some out.size)
      let n := nodes[i]!
      out := out.push { n with id := out.size, premises := n.premises.map fun p => (newId[p]!).getD p }
  return (out, newId)

/-- A certificate pruned to what its goals and clash depend on. -/
def _root_.LeanRDF.Cert.Certificate.prune (c : Certificate) : Certificate :=
  let nodes := c.nodes.toArray
  let roots := c.goals ++ (c.clash.map (·.premises)).getD []
  let (out, newId) := pruneNodes nodes roots
  let re := fun (i : Nat) => (newId[i]?.bind id).getD i
  { c with nodes := out.toList, goals := c.goals.map re,
           clash := c.clash.map fun k => { k with premises := k.premises.map re } }

-- @tg: implements:: [[openspec:entailment-decision#Certificates from the closure]]
/-- The query certificate the procedure returns: pruned when the checker accepts the pruned
form. -/
def certifyQueryP (rules : List Rule) (g : Graph) (T : Trace) (q : Graph) (σ : PSubst) : Certificate :=
  let c := (certifyQuery T q σ).prune
  if (checkQuery rules g q c).toBool then c else certifyQuery T q σ

-- @tg: implements:: [[openspec:entailment-decision#Certificates from the closure]]
/-- The clash certificate the procedure returns: pruned when the checker accepts the pruned
form. -/
def certifyClashP (rules : List Rule) (g : Graph) (T : Trace) (i : Nat) : Certificate :=
  let c := (certifyClash T i).prune
  if (checkClash rules rdfsClashRules g c).toBool then c else certifyClash T i

private theorem ok_of_toBool {e : Except String Unit} (h : e.toBool = true) : e = .ok () := by
  cases e with
  | ok u => rfl
  | error _ => simp [Except.toBool] at h

theorem certifyQueryP_accepted {rules : List Rule} {g : Graph} {U : List Term} {T : Trace}
    (hT : Inv rules g U T) {q : Graph} {σ : PSubst} (h : findInstance T.concl q = some σ) :
    checkQuery rules g q (certifyQueryP rules g T q σ) = .ok () := by
  unfold certifyQueryP
  simp only
  split
  · rename_i hc; exact ok_of_toBool hc
  · exact certifyQuery_accepted hT h

theorem certifyClashP_accepted {rules : List Rule} {g : Graph} {U : List Term} {T : Trace}
    (hT : Inv rules g U T) {i : Nat} (h : findClash T.concl = some i) :
    checkClash rules rdfsClashRules g (certifyClashP rules g T i) = .ok () := by
  unfold certifyClashP
  simp only
  split
  · rename_i hc; exact ok_of_toBool hc
  · exact certifyClash_accepted hT h

end LeanRDF.Decide
