module
public import LeanRDFOwl.EL
public import LeanRDFOwl.Clash
public import Std.Data.HashMap

@[expose] public section

/-!
# The OWL 2 RL list rules as templates

The OWL 2 RL/RDF rules of OWL 2 Profiles §4.3 whose premise is an `rdf:List` (`prp-spo2`,
`prp-key`, `cls-int1`, `cls-int2`, `cls-uni`, `cls-oo`, `scm-int`, `scm-uni`, and the clash rules
`prp-adp`, `cax-adc`, `eq-diff2`, `eq-diff3`), and the EL intersection rules for any length
(`el-int-e`, `el-int-i`), as `ListTemplate` and `ListClashTemplate` values, each in the
specification's premise order. `listRules g`, `elListRules g` and `listClashRules g` expand them
for the lengths of the lists that occur in `g` (`listLengths`), up to `maxListLength` and, for
`pair` templates, `maxPairListLength`, without the lengths a static rule covers (`prp-spo2` at 2
and 3, `el-int-e` and `el-int-i` at 2 and 3).

Every instance of every length is proven sound (`TemplateSoundness`), so `listLengths` is not
trusted: a wrong length gives a rule that never fires.
-- SIMPLIFICATION: [[simplifications#OWL 2 RL list rules up to a length cap]]
-/

namespace LeanRDF.Owl

open Vocab

/-! The pattern helpers the templates are written with. -/
namespace TBuild

/-- The plain variable `n`. -/
def v (n : String) : LPos := .var n
/-- The constant IRI `i`. -/
def c (i : IRI) : LPos := .const (.iri i)
/-- `rdf:type`. -/
def ty : LPos := c rdf.type
/-- The member `e` at index `ix`. -/
def e (ix : Ix) : LPos := .idx "e" ix
/-- The first list node `l#1`. -/
def l1 : LPos := .idx "l" (.num 1)
/-- A template pattern. -/
def P (s p o : LPos) : LPat := ⟨s, p, o⟩

end TBuild

open TBuild

/-! ## Derivation templates (Tables 5, 6 and 9) -/


-- @tg: implements:: [[openspec:owl-rl#Property chains]]
/-- `prp-spo2`: `?p owl:propertyChainAxiom ?l1`, the list of `?p1 … ?pn`, and the chain
`?u0 ?p1 ?u1 … ?u(n-1) ?pn ?un` give `?u0 ?p ?un`. Its names are those of `prpSpo2Two` and
`prpSpo2Three` (separator `""`), so those static rules are its instances at 2 and 3. -/
def prpSpo2T : ListTemplate :=
  { name := "prp-spo2", node := "l", elem := "p", sep := "",
    fixed := [P (v "p") (c propertyChainAxiom) (.idx "l" (.num 1))],
    after := [.each [P (.idx "u" .prev) (.idx "p" .k) (.idx "u" .k)]],
    head := P (.idx "u" (.num 0)) (v "p") (.idx "u" .last), sel := .whole }

/-- Small numerals as strings, for the proofs that static rules are instances: in a `module`,
`Nat.repr` does not reduce, so each goes through `toList`. -/
private theorem repr_digit {k : Nat} {s : String} (hk : k < 10) (h : [Nat.digitChar k] = s.toList) :
    Nat.repr k = s := by
  apply String.toList_inj.1
  rw [Nat.toList_repr, Nat.toDigits_of_lt_base hk, h]

private theorem repr0 : Nat.repr 0 = "0" := repr_digit (by decide) (by simp)
private theorem repr1 : Nat.repr 1 = "1" := repr_digit (by decide) (by simp)
private theorem repr2 : Nat.repr 2 = "2" := repr_digit (by decide) (by simp)
private theorem repr3 : Nat.repr 3 = "3" := repr_digit (by decide) (by simp)

/-- The static chain rule of two properties is the instance of `prp-spo2` at 2. -/
theorem prpSpo2T_instance_two : prpSpo2T.instance 2 .whole = prpSpo2Two := by
  simp [ListTemplate.instance, ListBody.body, ListBody.listPats, ListBody.listFrom,
    ListBody.expand, ListBody.res, ListBody.resPos, ListBody.ivar, ListBody.env, ListBody.nodeP,
    ListBody.elemP, Ix.eval, Selection.suffix, prpSpo2T, prpSpo2Two, Build.R, Build.T, Build.v,
    Build.c, TBuild.P, TBuild.v, TBuild.c, List.range, List.range.loop, repr0, repr1, repr2]

/-- The static chain rule of three properties is the instance of `prp-spo2` at 3. -/
theorem prpSpo2T_instance_three : prpSpo2T.instance 3 .whole = prpSpo2Three := by
  simp [ListTemplate.instance, ListBody.body, ListBody.listPats, ListBody.listFrom,
    ListBody.expand, ListBody.res, ListBody.resPos, ListBody.ivar, ListBody.env, ListBody.nodeP,
    ListBody.elemP, Ix.eval, Selection.suffix, prpSpo2T, prpSpo2Three, Build.R, Build.T, Build.v,
    Build.c, TBuild.P, TBuild.v, TBuild.c, List.range, List.range.loop, repr0, repr1, repr2, repr3]

/-- `prp-key`: two instances of `?c` that share a value of every key property are the same. -/
def prpKeyT : ListTemplate :=
  { name := "prp-key", fixed := [P (v "c") (c hasKey) l1],
    after := [.one (P (v "x") ty (v "c")), .each [P (v "x") (e .k) (.idx "z" .k)],
              .one (P (v "y") ty (v "c")), .each [P (v "y") (e .k) (.idx "z" .k)]],
    head := P (v "x") (c sameAs) (v "y"), sel := .whole }

/-- `cls-int1`: an instance of every member of an intersection is an instance of it. -/
def clsInt1T : ListTemplate :=
  { name := "cls-int1", fixed := [P (v "c") (c intersectionOf) l1],
    after := [.each [P (v "y") ty (e .k)]], head := P (v "y") ty (v "c"), sel := .whole }

/-- `cls-int2`: an instance of an intersection is an instance of each member. -/
def clsInt2T : ListTemplate :=
  { name := "cls-int2", fixed := [P (v "c") (c intersectionOf) l1],
    after := [.one (P (v "y") ty (v "c"))], head := P (v "y") ty (e .i), sel := .each }

/-- `cls-uni`: an instance of a member of a union is an instance of it. -/
def clsUniT : ListTemplate :=
  { name := "cls-uni", fixed := [P (v "c") (c unionOf) l1],
    after := [.one (P (v "y") ty (e .i))], head := P (v "y") ty (v "c"), sel := .each }

/-- `cls-oo`: each member of an enumeration is an instance of it. -/
def clsOoT : ListTemplate :=
  { name := "cls-oo", fixed := [P (v "c") (c oneOf) l1], head := P (e .i) ty (v "c"), sel := .each }

/-- `scm-int`: an intersection is a subclass of each member. -/
def scmIntT : ListTemplate :=
  { name := "scm-int", fixed := [P (v "c") (c intersectionOf) l1],
    head := P (v "c") (c rdfs.subClassOf) (e .i), sel := .each }

/-- `scm-uni`: each member of a union is a subclass of it. -/
def scmUniT : ListTemplate :=
  { name := "scm-uni", fixed := [P (v "c") (c unionOf) l1],
    head := P (e .i) (c rdfs.subClassOf) (v "c"), sel := .each }

/-! ## EL templates -/

-- @tg: implements:: [[openspec:owl-el#Intersections of any length]]
/-- `el-int-e`: `C ⊑ A₁ ⊓ … ⊓ Aₙ` gives `C ⊑ Aᵢ`. -/
def elIntET : ListTemplate :=
  { name := "el-int-e",
    fixed := [P (v "c") (c rdfs.subClassOf) (v "x"), P (v "x") (c intersectionOf) l1],
    head := P (v "c") (c rdfs.subClassOf) (e .i), sel := .each }

-- @tg: implements:: [[openspec:owl-el#Intersections of any length]]
/-- `el-int-i`: `C ⊑ Aₖ` for every `k` gives `C ⊑ A₁ ⊓ … ⊓ Aₙ`. -/
def elIntIT : ListTemplate :=
  { name := "el-int-i", fixed := [P (v "x") (c intersectionOf) l1],
    after := [.each [P (v "c") (c rdfs.subClassOf) (e .k)]],
    head := P (v "c") (c rdfs.subClassOf) (v "x"), sel := .whole }

/-! ## Clash templates (Tables 4, 5 and 7) -/

/-- `prp-adp`: two members of an `owl:AllDisjointProperties` share a pair. -/
def prpAdpT : ListClashTemplate :=
  { name := "prp-adp",
    fixed := [P (v "x") ty (c AllDisjointProperties), P (v "x") (c members) l1],
    after := [.one (P (v "u") (e .i) (v "y")), .one (P (v "u") (e .j) (v "y"))], sel := .pair }

/-- `cax-adc`: two members of an `owl:AllDisjointClasses` share an instance. -/
def caxAdcT : ListClashTemplate :=
  { name := "cax-adc",
    fixed := [P (v "x") ty (c AllDisjointClasses), P (v "x") (c members) l1],
    after := [.one (P (v "z") ty (e .i)), .one (P (v "z") ty (e .j))], sel := .pair }

/-- `eq-diff2`: two members (`owl:members`) of an `owl:AllDifferent` are the same. -/
def eqDiff2T : ListClashTemplate :=
  { name := "eq-diff2", fixed := [P (v "x") ty (c AllDifferent), P (v "x") (c members) l1],
    after := [.one (P (e .i) (c sameAs) (e .j))], sel := .pair }

/-- `eq-diff3`: two members (`owl:distinctMembers`) of an `owl:AllDifferent` are the same. -/
def eqDiff3T : ListClashTemplate :=
  { name := "eq-diff3",
    fixed := [P (v "x") ty (c AllDifferent), P (v "x") (c distinctMembers) l1],
    after := [.one (P (e .i) (c sameAs) (e .j))], sel := .pair }

-- @tg: implements:: [[openspec:owl-rl#List rule templates]]
/-- The OWL 2 RL derivation templates. -/
def owlListTemplates : List ListTemplate :=
  [prpSpo2T, prpKeyT, clsInt1T, clsInt2T, clsUniT, clsOoT, scmIntT, scmUniT]

/-- The EL templates. -/
def elListTemplates : List ListTemplate := [elIntET, elIntIT]

/-- The OWL 2 RL clash templates. -/
def owlListClashTemplates : List ListClashTemplate := [prpAdpT, caxAdcT, eqDiff2T, eqDiff3T]

/-! ## Expansion -/

/-- The longest list a template is expanded for. -/
def maxListLength : Nat := 64

/-- The longest list a `pair` template is expanded for: it gives `n(n-1)/2` rules. -/
def maxPairListLength : Nat := 16

/-- The caps, as the rules digest names them. -/
def listCaps : ListCaps := { maxList := maxListLength, maxPair := maxPairListLength }

-- @tg: implements:: [[openspec:certificate-check#Rules digest of a rule system]]
/-- The digest of the OWL rule system: `owlRules`, the OWL list templates and the caps. Like
`rulesDigest` in 0.7.0, it covers the derivation rules, not the clash rules. -/
def owlRulesDigest : String := rulesDigestWith owlRules owlListTemplates listCaps

/-- The digest of the EL rule system: `owlELRules`, the OWL and EL list templates and the caps. -/
def owlELRulesDigest : String :=
  rulesDigestWith owlELRules (owlListTemplates ++ elListTemplates) listCaps

/-- The cap of a selection kind. -/
def _root_.LeanRDF.SelKind.cap : SelKind → Nat
  | .pair => maxPairListLength
  | _ => maxListLength

/-- The (template, length) pairs a static rule already covers: `prp-spo2` at 2 and 3
(`prpSpo2Two`, `prpSpo2Three`), `el-int-e` and `el-int-i` at 2 and 3 (the ten EL rules). -/
def staticCovered (name : String) (n : Nat) : Bool :=
  (name == "prp-spo2" || name == "el-int-e" || name == "el-int-i") && (n == 2 || n == 3)

/-- The properties whose object is a list a rule reads. -/
def listProps : List IRI :=
  [propertyChainAxiom, hasKey, intersectionOf, unionOf, oneOf, members, distinctMembers]

/-- The `rdf:first` and `rdf:rest` values of every node of `g`. -/
def listIndex (g : Graph) : Std.HashMap Term (List Term × List Term) :=
  g.toList.foldl (init := {}) fun m t =>
    if t.p == .iri rdf.first then m.alter t.s fun
      | some (fs, rs) => some (t.o :: fs, rs)
      | none => some ([t.o], [])
    else if t.p == .iri rdf.rest then m.alter t.s fun
      | some (fs, rs) => some (fs, t.o :: rs)
      | none => some ([], [t.o])
    else m

/-- The length of the well-formed list at `x`: one `rdf:first` and one `rdf:rest` per node, down
to `rdf:nil`, within `fuel` nodes (so a cycle has no length). -/
def walkList (idx : Std.HashMap Term (List Term × List Term)) : Nat → Term → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, x, acc =>
    if x == .iri rdf.nil then some acc
    else match idx[x]? with
      | some ([_], [r]) => walkList idx fuel r (acc + 1)
      | _ => none

-- @tg: implements:: [[openspec:owl-rl#List rule expansion]]
/-- The lengths `n ≥ 1` of the well-formed lists of `g` reached from the object of a list-taking
property, sorted and without repeats. A node with two `rdf:first` or two `rdf:rest` values, a
cycle, or a chain that does not end in `rdf:nil` gives no length. Not trusted: every instance of
every length is sound. -/
def listLengths (g : Graph) : List Nat :=
  let idx := listIndex g
  let heads := g.toList.filterMap fun t =>
    match t.p with
    | .iri p => if listProps.contains p then some t.o else none
    | _ => none
  let lens := heads.filterMap fun h => walkList idx (g.size + 1) h 0
  ((lens.filter (0 < ·)).mergeSort (· ≤ ·)).eraseDups

/-- The instances of templates at the given lengths, within each template's cap and without the
lengths a static rule covers. -/
def expandTemplates (ts : List ListTemplate) (lens : List Nat) : List Rule :=
  ts.flatMap fun t => (lens.filter fun n => n ≤ t.sel.cap && !staticCovered t.name n).flatMap
    fun n => (t.selections n).map (t.instance n)

/-- The instances of clash templates at the given lengths, within each template's cap. -/
def expandClashTemplates (ts : List ListClashTemplate) (lens : List Nat) : List ClashRule :=
  ts.flatMap fun t => (lens.filter fun n => n ≤ t.sel.cap).flatMap
    fun n => (t.selections n).map (t.instance n)

-- @tg: implements:: [[openspec:owl-rl#List rule expansion]]
/-- The OWL 2 RL list rules for the lists of `g`. -/
def listRules (g : Graph) : List Rule := expandTemplates owlListTemplates (listLengths g)

-- @tg: implements:: [[openspec:owl-el#Intersections of any length]]
/-- The EL intersection rules for the lists of `g`, lengths 2 and 3 excepted. -/
def elListRules (g : Graph) : List Rule := expandTemplates elListTemplates (listLengths g)

-- @tg: implements:: [[openspec:owl-rl#List rule expansion]]
/-- The OWL 2 RL list clash rules for the lists of `g`. -/
def listClashRules (g : Graph) : List ClashRule :=
  expandClashTemplates owlListClashTemplates (listLengths g)

/-- The OWL rule list for the data `g`: `owlRules` and the list rules of `g`. -/
def owlRulesFor (g : Graph) : List Rule := owlRules ++ listRules g

-- @tg: implements:: [[openspec:owl-el#Intersections of any length]]
/-- The EL rule list for the data `g`: `owlELRules`, the list rules and the EL list rules of
`g`. -/
def owlELRulesFor (g : Graph) : List Rule := owlELRules ++ listRules g ++ elListRules g

/-- The OWL clash rules for the data `g`: `owlClashRules` and the list clash rules of `g`. -/
def owlClashRulesFor (g : Graph) : List ClashRule := owlClashRules ++ listClashRules g

/-- The list lengths of `g` that some template is not expanded for, with the cap they exceed:
lengths over `maxListLength` (no template) and lengths over `maxPairListLength` (no `pair`
template). -/
def skippedListLengths (g : Graph) : List (Nat × Nat) :=
  (listLengths g).filterMap fun n =>
    if n > maxListLength then some (n, maxListLength)
    else if n > maxPairListLength then some (n, maxPairListLength)
    else none

/-- The skipped lengths as one line, or `""` when there are none. -/
def skippedListLengthsText (g : Graph) : String :=
  match skippedListLengths g with
  | [] => ""
  | ss => "skipped list lengths: " ++ ", ".intercalate (ss.map fun (n, cap) =>
      toString n ++ (if cap == maxListLength then " (over max-list-length " else
        " (over max-pair-list-length ") ++ toString cap ++ ")")

end LeanRDF.Owl
