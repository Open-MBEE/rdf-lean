module
public import LeanRDF.Core.Triple
public import LeanRDF.Core.Vocab
public import LeanRDF.Core.Literal
import Std.Data.String.ToNat

@[expose] public section

/-!
# Rules

Horn rules over triple patterns, the data form of the entailment patterns of RDF 1.2 Semantics
§8.1.1 and §9.2.1. A rule has a name, body patterns, a head pattern and decidable guards;
variables may stand in any position, inside triple-term patterns too, because the patterns are
stated over generalized RDF.
-/

namespace LeanRDF

/-- A position of a triple pattern: a named variable, a fixed term, or a triple-term pattern
whose three positions are patterns again. -/
inductive Pat where
  | var (n : String)
  | const (t : Term)
  | triple (s p o : Pat)
  deriving DecidableEq, Repr

/-- A triple pattern. -/
structure TPat where
  s : Pat
  p : Pat
  o : Pat
  deriving DecidableEq, Repr

/-- A substitution: a term for every variable name. -/
abbrev Subst := String → Term

-- @tg: implements:: [[openspec:rdfs-entailment#Guards]]
/-- A side condition on a rule instance: a decidable test of one variable's value, with a
semantic meaning (`Guard.Holds`) and a checker (`Guard.check`) proven to agree. -/
inductive Guard where
  /-- The variable is a container membership property `rdf:_n`, `n ≥ 1` (RDF 1.1 Semantics §8). -/
  | containerMembership (v : String)
  /-- The variable is a literal with datatype `xsd:string`. -/
  | stringLiteral (v : String)
  /-- The variable is a language-tagged literal without a base direction. -/
  | langLiteral (v : String)
  /-- The variable is a directional language-tagged literal (RDF 1.2 Concepts §3.4). -/
  | dirLangLiteral (v : String)
  /-- The variable is an `xsd:string` literal whose lexical form is not in the lexical space
  (an ill-typed literal, RDF 1.2 Semantics §7.1). Used by clash rules. -/
  | illTypedString (v : String)
  deriving DecidableEq, Repr

open Vocab in
/-- When a guard holds for a substitution. -/
def Guard.Holds : Guard → Subst → Prop
  | .containerMembership v, σ => ∃ n, σ v = .iri (rdf.member (n + 1))
  | .stringLiteral v, σ => ∃ s, σ v = .lit (.typed s xsd.string)
  | .langLiteral v, σ => ∃ s t, σ v = .lit (.lang s t)
  | .dirLangLiteral v, σ => ∃ s t d, σ v = .lit (.dirLang s t d)
  | .illTypedString v, σ => ∃ s, σ v = .lit (.typed s xsd.string) ∧ Xsd.isStringLexical s = false

open Vocab in
/-- The number of a container membership IRI `rdf:_n`, `n ≥ 1`, found by reading the digits and
recomputing the IRI. -/
def containerIndex? (i : IRI) : Option Nat :=
  match (i.val.drop (rdfNS.length + 1)).toString.toNat? with
  | some n => if n ≥ 1 ∧ rdf.member n = i then some n else none
  | none => none

open Vocab in
theorem containerIndex?_spec {i : IRI} {n : Nat} (h : containerIndex? i = some n) :
    ∃ m, i = rdf.member (m + 1) := by
  unfold containerIndex? at h
  cases hp : (i.val.drop (rdfNS.length + 1)).toString.toNat? with
  | none => rw [hp] at h; cases h
  | some k =>
    rw [hp] at h
    simp only at h
    by_cases hk : k ≥ 1 ∧ rdf.member k = i
    · exact ⟨k - 1, by rw [Nat.sub_add_cancel hk.1]; exact hk.2.symm⟩
    · rw [ite_eq_right hk] at h; cases h

open Vocab in
/-- `containerIndex?` recognizes every `rdf:_n`, `n ≥ 1`. -/
theorem containerIndex?_member (n : Nat) : containerIndex? (rdf.member (n + 1)) = some (n + 1) := by
  have hs : ((rdf.member (n + 1)).val.drop (rdfNS.length + 1)).toString = toString (n + 1) := by
    apply String.toList_inj.1
    rw [String.Slice.toString_eq, String.toList_copy_drop]
    simp only [rdf.member, rdf.mk, String.toList_append, ← String.length_toList]
    rw [List.drop_append]; rfl
  unfold containerIndex?
  rw [hs]
  show (match (Nat.repr (n + 1)).toNat? with | some m => _ | none => _) = _
  rw [Nat.toNat?_repr]
  simp

open Vocab in
/-- Decide a guard. -/
def Guard.check : Guard → Subst → Bool
  | .containerMembership v, σ =>
    match σ v with
    | .iri i => (containerIndex? i).isSome
    | _ => false
  | .stringLiteral v, σ =>
    match σ v with
    | .lit (.typed _ dt) => dt == xsd.string
    | _ => false
  | .langLiteral v, σ =>
    match σ v with
    | .lit (.lang _ _) => true
    | _ => false
  | .dirLangLiteral v, σ =>
    match σ v with
    | .lit (.dirLang _ _ _) => true
    | _ => false
  | .illTypedString v, σ =>
    match σ v with
    | .lit (.typed s dt) => dt == xsd.string && !Xsd.isStringLexical s
    | _ => false

/-- The checker of a guard is sound for its meaning. -/
theorem Guard.check_sound {g : Guard} {σ : Subst} (h : g.check σ = true) : g.Holds σ := by
  cases g with
  | containerMembership v =>
    simp only [Guard.check] at h
    split at h
    · rename_i i hi
      obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 h
      obtain ⟨m, rfl⟩ := containerIndex?_spec hn
      exact ⟨m, hi⟩
    · cases h
  | stringLiteral v =>
    simp only [Guard.check] at h
    split at h
    · rename_i s dt hv
      have : dt = Vocab.xsd.string := by simpa using h
      subst this; exact ⟨s, hv⟩
    · cases h
  | langLiteral v =>
    simp only [Guard.check] at h
    split at h
    · rename_i s t hv; exact ⟨s, t, hv⟩
    · cases h
  | dirLangLiteral v =>
    simp only [Guard.check] at h
    split at h
    · rename_i s t d hv; exact ⟨s, t, d, hv⟩
    · cases h
  | illTypedString v =>
    simp only [Guard.check] at h
    split at h
    · rename_i s dt hv
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
      obtain ⟨rfl, hs⟩ := h
      exact ⟨s, hv, hs⟩
    · cases h

/-- The checker of a guard is complete for its meaning. -/
theorem Guard.check_complete {g : Guard} {σ : Subst} (h : g.Holds σ) : g.check σ = true := by
  cases g with
  | containerMembership v =>
    obtain ⟨n, hn⟩ := h
    simp [Guard.check, hn, containerIndex?_member]
  | stringLiteral v => obtain ⟨s, hs⟩ := h; simp [Guard.check, hs]
  | langLiteral v => obtain ⟨s, t, hs⟩ := h; simp [Guard.check, hs]
  | dirLangLiteral v => obtain ⟨s, t, d, hs⟩ := h; simp [Guard.check, hs]
  | illTypedString v => obtain ⟨s, hs, hl⟩ := h; simp [Guard.check, hs, hl]

theorem Guard.check_iff {g : Guard} {σ : Subst} : g.check σ = true ↔ g.Holds σ :=
  ⟨Guard.check_sound, Guard.check_complete⟩

/-- The variable a guard tests. -/
def Guard.var : Guard → String
  | .containerMembership v | .stringLiteral v | .langLiteral v | .dirLangLiteral v
  | .illTypedString v => v

/-- A guard depends only on the value of its variable. -/
theorem Guard.check_congr {g : Guard} {σ τ : Subst} (h : σ g.var = τ g.var) :
    g.check σ = g.check τ := by
  cases g <;> simp only [Guard.var] at h <;> simp only [Guard.check, h]

-- @tg: implements:: [[openspec:rdfs-entailment#Rule format]]
/-- A Horn rule: if every body pattern holds under σ and every guard holds, the head holds. -/
structure Rule where
  name : String
  body : List TPat
  head : TPat
  guards : List Guard := []
  deriving Repr

namespace Pat

/-- Instantiate a pattern; a triple-term pattern gives the triple term of its instances. -/
def apply (σ : Subst) : Pat → Term
  | .var n => σ n
  | .const t => t
  | .triple s p o => .triple (s.apply σ) (p.apply σ) (o.apply σ)

/-- The variables of a pattern, inside triple-term patterns too. -/
def vars : Pat → List String
  | .var n => [n]
  | .const _ => []
  | .triple s p o => s.vars ++ p.vars ++ o.vars

end Pat

namespace TPat

/-- Instantiate a triple pattern. -/
def apply (σ : Subst) (b : TPat) : Triple := ⟨b.s.apply σ, b.p.apply σ, b.o.apply σ⟩

/-- The variables of a triple pattern. -/
def vars (b : TPat) : List String := b.s.vars ++ b.p.vars ++ b.o.vars

end TPat

namespace Rule

/-- Every head variable occurs in the body, so the premises determine the instance. -/
def RangeRestricted (r : Rule) : Prop := ∀ v ∈ r.head.vars, v ∈ r.body.flatMap TPat.vars

instance (r : Rule) : Decidable r.RangeRestricted := by
  unfold RangeRestricted; infer_instance

end Rule

/-- Rule names are unique, so a certificate can name the rule it applies. -/
def Rule.UniqueNames (rules : List Rule) : Prop := (rules.map Rule.name).Nodup

instance (rules : List Rule) : Decidable (Rule.UniqueNames rules) := by
  unfold Rule.UniqueNames; infer_instance

end LeanRDF
