import LeanRDFShacl
import LeanRDFGate.Records

/-!
# Admission

`admit` decides whether a delta may enter memory. It computes the asserted post-state
`(pre ∪ asserted additions) \ removals`, where `pre` is the memory's triples live now, and
admits the delta exactly when:

1. the post-state with the derived triples conforms to the shapes schema, recursive or not,
   under the proven schema validator `validateSchema`, with no undetermined focus node;
2. every derived triple has a certificate that `checkRegime` accepts against the asserted
   post-state under its rule set, with an envelope whose graph digest is the post-state's;
3. no supplied clash certificate is accepted on the post-state with the derived triples;
4. under `require-model`, a supplied model is accepted for the post-state with the derived
   triples.

It runs only verified checkers and never searches. Validation and certificates run on the
post-state, not on the delta, because a removal can break a shape or a derivation.

The theorems: `admit_conforms` (with `admit_conforms_shapes` for a schema of tree shapes),
`admit_derived`, `admit_consistent` and `reject_sound`.
-/

namespace LeanRDF.Gate

open Check Statements Shacl

/-! ## Models: consistency of the post-state -/

section Models

open Model Model.Presentation

/-- Why a presentation is not a model of `g` under a regime, if it is not: the conditions of
the countermodel checker (`countermodelFailureSpec`) without the query. -/
def modelFailure (r : CRegime) (g : Graph) (P : Presentation) : Option String :=
  match failed? P.wfChecks with
  | some e => some s!"not well-formed: {e}"
  | none =>
    match (if r = .simple then none else failed? P.rdfChecks) with
    | some e => some s!"condition failed: {e}"
    | none =>
      match (if r = .rdfs then failed? P.rdfsChecks else none) with
      | some e => some s!"condition failed: {e}"
      | none =>
        match g.toList.find? (fun t => !P.sHolds P.assignSort t) with
        | some t => some s!"a data triple does not hold: {showTerm t.s} {showTerm t.p} {showTerm t.o}"
        | none => none

/-- Check a model of `g`: a presentation whose interpretation satisfies `g` in the regime. -/
def checkModel (r : CRegime) (g : Graph) (P : Presentation) : Except String Unit :=
  match modelFailure r g P with
  | some e => .error e
  | none => .ok ()

/-- `g` has a model in the regime. -/
def Consistent : CRegime → Graph → Prop
  | .simple, g => ∃ I : SimpleInterp, I.Satisfies g
  | .rdf, g => ∃ I : DInterp, I.IsRDF ∧ I.Satisfies g
  | .rdfs, g => ∃ I : DInterp, I.IsRDFS ∧ I.Satisfies g

/-- The theorem an accepted model stands for. -/
def modelTheoremName : String := "checkModel_sound"

/-- An accepted model proves that `g` has a model in the regime. -/
theorem checkModel_sound {r : CRegime} {g : Graph} {P : Presentation}
    (h : checkModel r g P = .ok ()) : Consistent r g := by
  have hf : modelFailure r g P = none := by
    unfold checkModel at h
    split at h
    · cases h
    · assumption
  unfold modelFailure at hf
  split at hf
  · cases hf
  rename_i hwf
  have wf := wellFormed_of hwf
  split at hf
  · cases hf
  rename_i hrdf
  split at hf
  · cases hf
  rename_i hrdfs
  split at hf
  · cases hf
  rename_i hdata
  have data : P.DataHolds g := by
    intro t ht
    rw [List.find?_eq_none] at hdata
    simpa using hdata t ht
  cases r with
  | simple => exact ⟨P.interp wf, satisfies_g wf data⟩
  | rdf =>
    simp only [reduceCtorEq, ite_false] at hrdf
    exact ⟨P.dinterp wf, isRDF_of wf (rdfSorts_of hrdf), satisfies_g wf data⟩
  | rdfs =>
    simp only [reduceCtorEq, ite_false] at hrdf
    simp only [ite_true] at hrdfs
    exact ⟨P.dinterp wf, isRDFS_of wf (rdfSorts_of hrdf) (rdfsSorts_of hrdfs), satisfies_g wf data⟩

end Models

/-! ## The decision -/

-- @tg: implements:: [[openspec:write-gate#Consistency policy]]
/-- The consistency policy. `default` rejects a write that a supplied clash certificate shows
inconsistent, and otherwise leaves consistency unknown; `requireModel` also requires a model. -/
inductive Policy where
  | default | requireModel
  deriving DecidableEq, Repr, Inhabited

def Policy.name : Policy → String
  | .default => "default" | .requireModel => "require-model"

def Policy.ofName? (s : String) : Option Policy :=
  [Policy.default, .requireModel].find? (·.name == s)

/-- What a gate decides over. -/
structure Input where
  store : List Record
  delta : Delta
  schema : Schema
  clashes : List (Regime × Cert.Certificate) := []
  model : Option Model.Countermodel := none
  policy : Policy := .default
  tx : Nat
  firstEid : Nat

namespace Input

variable (i : Input)

/-- The asserted post-state: the memory's live triples and the asserted additions, without the
removals. -/
def post : Graph :=
  Graph.ofList ((storeTriples i.store ++ i.delta.asserted).filter (!i.delta.remove.contains ·))

/-- The post-state with the derived triples. -/
def full : Graph := Graph.ofList (i.post.toList ++ i.delta.derivedTriples)

end Input

/-- The query of a derived triple. -/
def Derived.query (d : Derived) : Graph := Graph.ofList [d.triple]

/-- Check the certificate of a derived triple against the asserted post-state: the proof
first, so that a rejection names the failing node; then the envelope, which must be present
and bound to the post-state. -/
def checkDerived (post : Graph) (d : Derived) : Except String Unit := do
  checkRegime d.regime post d.query d.cert
  match d.cert.envelope with
  | none => throw "the certificate has no envelope; a version-2 certificate is required"
  | some e => e.verifyDigest post d.query d.regime.digest d.regime.name

/-- Why the model requirement is not met. -/
inductive ModelReason where
  | missing
  | rejected (why : String)
  deriving DecidableEq, Repr, Inhabited

def ModelReason.text : ModelReason → String
  | .missing => "no model"
  | .rejected e => s!"model rejected: {e}"

-- @tg: implements:: [[openspec:write-gate#Rejection reports]]
/-- Every reason a delta is rejected. -/
structure Rejection where
  /-- SHACL validation results of the post-state with the derived triples. -/
  shacl : List Result := []
  /-- Focus nodes, with their shape, whose typing is undetermined. -/
  undetermined : List (Term × Term) := []
  /-- Derived triples whose certificate is not accepted, with the checker's error. -/
  certificates : List (Triple × String) := []
  /-- Accepted clash certificates: the regime and the clash rule. -/
  clashes : List (Regime × String) := []
  /-- Under `require-model`, the model that is missing or rejected. -/
  model : Option ModelReason := none
  /-- Why the records cannot be written. -/
  records : List String := []
  deriving Inhabited

/-- The exit code of a rejection: 4 inconsistent, 2 a certificate or model rejected, 1 rejected
by shapes (a violation or an undetermined focus node) or a missing model, 3 records that
cannot be written. -/
def Rejection.exitCode (r : Rejection) : UInt32 :=
  if !r.clashes.isEmpty then 4
  else if !r.certificates.isEmpty || r.model.any (· != .missing) then 2
  else if !r.shacl.isEmpty || !r.undetermined.isEmpty || r.model.isSome then 1
  else 3

/-- The checks of a delta, before records are built. -/
structure Checks where
  report : Shacl.SchemaReport
  certificates : List (Triple × String)
  clashes : List (Regime × String)
  model : Option ModelReason

/-- The name of the clash rule of a clash certificate. -/
def clashName (c : Cert.Certificate) : String := (c.clash.map (·.rule)).getD "clash"

/-- Run every check of a delta. -/
def checks (i : Input) : Checks :=
  let post := i.post
  let full := i.full
  { report := validateSchema full i.schema
    certificates := i.delta.derived.filterMap fun d =>
      match checkDerived post d with
      | .ok () => none
      | .error e => some (d.triple, e)
    clashes := i.clashes.filterMap fun (r, c) =>
      match checkRegimeClash r full c with
      | .ok () => some (r, clashName c)
      | .error _ => none
    model := match i.policy with
      | .default => none
      | .requireModel =>
        match i.model with
        | none => some .missing
        | some m =>
          match checkModel m.regime full m.model with
          | .ok () => none
          | .error e => some (.rejected e) }

/-- The checks pass. -/
def Checks.pass (c : Checks) : Bool :=
  c.report.conforms && c.certificates.isEmpty && c.clashes.isEmpty && c.model.isNone

-- @tg: implements:: [[openspec:write-gate#Admission decision]]
/-- Admit a delta: the records to write, or every reason it is rejected. -/
def admit (i : Input) : Except Rejection (List Record) :=
  let c := checks i
  if c.pass then
    match emitRecords i.store i.delta i.tx i.firstEid with
    | .ok rs => .ok rs
    | .error es => .error { records := es }
  else
    .error { shacl := c.report.results,
             undetermined := c.report.undetermined.map fun (x, k) => (x, (i.schema.get k).id),
             certificates := c.certificates, clashes := c.clashes, model := c.model }

/-! ## Soundness -/

theorem pass_of_admit {i : Input} {rs : List Record} (h : admit i = .ok rs) :
    (checks i).pass = true := by
  by_cases hp : (checks i).pass = true
  · exact hp
  · simp only [admit, hp] at h; cases h

theorem pass_parts {c : Checks} (h : c.pass = true) :
    c.report.conforms = true ∧ c.certificates = [] ∧ c.clashes = [] ∧ c.model = none := by
  simp only [Checks.pass, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

-- @tg: implements:: [[openspec:write-gate#Admission soundness]]
/-- An admitted post-state with its derived triples conforms to the shapes schema. -/
theorem admit_conforms {i : Input} {rs : List Record} (h : admit i = .ok rs) :
    SchemaConforms i.full i.schema :=
  (validateSchema_conforms i.full i.schema).1 (pass_parts (pass_of_admit h)).1

-- @tg: implements:: [[openspec:write-gate#Admission soundness]]
/-- For a schema of tree shapes, an admitted post-state with its derived triples conforms to
the shapes in the sense of `Conforms`. -/
theorem admit_conforms_shapes {i : Input} {rs : List Record} {S : List Shape}
    (h : admit i = .ok rs) (hs : i.schema = Schema.ofShapes S) : DataConforms i.full S :=
  (schemaConforms_ofShapes (G := i.full) S).1 (hs ▸ admit_conforms h)

/-- A violation under a schema of tree shapes is a violation of the tree semantics
(`Shacl.violationR_ofShapes`). -/
theorem violationR_ofShapes {G : Graph} {S : List Shape} {r : Result}
    (h : ViolationR G (Schema.ofShapes S) r) : Violation G r :=
  Shacl.violationR_ofShapes h

theorem checkDerived_sound {post : Graph} {d : Derived} (h : checkDerived post d = .ok ()) :
    d.regime.Entails post d.query := by
  unfold checkDerived at h
  cases hc : checkRegime d.regime post d.query d.cert with
  | error e => rw [hc] at h; cases h
  | ok u => exact checkRegime_sound hc

/-- Every admitted derived triple is entailed by the asserted post-state in the regime of its
rule set. -/
theorem admit_derived {i : Input} {rs : List Record} (h : admit i = .ok rs) :
    ∀ d ∈ i.delta.derived, d.regime.Entails i.post d.query := by
  intro d hd
  have hc := (pass_parts (pass_of_admit h)).2.1
  simp only [checks, List.filterMap_eq_nil_iff] at hc
  have := hc d hd
  split at this
  · rename_i e; exact checkDerived_sound e
  · simp at this

/-- Under `require-model`, the admitted post-state with its derived triples has a model in the
regime of the supplied model. -/
theorem admit_consistent {i : Input} {rs : List Record} (h : admit i = .ok rs)
    (hp : i.policy = .requireModel) :
    ∃ m, i.model = some m ∧ Consistent m.regime i.full := by
  have hm := (pass_parts (pass_of_admit h)).2.2.2
  simp only [checks, hp] at hm
  split at hm
  · cases hm
  · rename_i m e
    refine ⟨m, e, ?_⟩
    split at hm
    · rename_i ok; exact checkModel_sound ok
    · cases hm

-- @tg: implements:: [[openspec:write-gate#Rejection reports]]
/-- Every SHACL result in a rejection is a real violation of the post-state with the derived
triples under the schema. -/
theorem reject_sound {i : Input} {rej : Rejection} (h : admit i = .error rej) :
    ∀ r ∈ rej.shacl, ViolationR i.full i.schema r := by
  intro r hr
  by_cases hp : (checks i).pass = true
  · simp only [admit, hp, ite_true] at h
    split at h
    · cases h
    · cases h; simp at hr
  · simp only [admit, hp] at h
    cases h
    exact validateSchema_sound i.full i.schema hr

end LeanRDF.Gate
