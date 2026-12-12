import LeanRDFDecide.Saturate

/-!
# Rule instances in a closed set

`Closed rules C`: every instance of a rule whose guards check and whose body is in `C` has its
head in `C`. The saturation is closed (`saturate_closed`). One lemma per rule states the closure
property on terms, without substitutions.
-/

namespace LeanRDF.Decide

open Vocab RDFS

/-- A set of triples closed under every rule instance whose guards check. -/
def Closed (rules : List Rule) (C : List Triple) : Prop :=
  ∀ r ∈ rules, ∀ σ : Subst, (∀ gd ∈ r.guards, gd.check σ = true) →
    (∀ b ∈ r.body, b.apply σ ∈ C) → r.head.apply σ ∈ C

theorem saturate_closed' {rules : List Rule} (hok : RulesOK rules = true) (g : Graph) :
    Closed rules (saturate rules g).concl.toList := by
  intro r hr σ hg hb
  exact Array.mem_toList_iff.2 (saturate_closed hok hr hg fun b h => Array.mem_toList_iff.1 (hb b h))

/-- A substitution from a list of bindings. -/
def mkSubst (l : List (String × Term)) : Subst := fun n => (l.lookup n).getD (.iri ⟨""⟩)

@[simp] theorem str_beq (a b : String) : (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]

section
variable {rules : List Rule} {C : List Triple} (h : Closed rules C)
include h

theorem rdfs2_mem (hr : rdfs2 ∈ rules) {a x y z : Term} (h1 : ⟨a, .iri rdfs.domain, x⟩ ∈ C)
    (h2 : ⟨y, a, z⟩ ∈ C) : ⟨y, .iri rdf.type, x⟩ ∈ C := by
  have := h _ hr (mkSubst [("aaa", a), ("xxx", x), ("yyy", y), ("zzz", z)]) (by simp [rdfs2])
    (by simp [rdfs2, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons, h1, h2])
  simpa [rdfs2, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons] using this

theorem rdfs3_mem (hr : rdfs3 ∈ rules) {a x y z : Term} (h1 : ⟨a, .iri rdfs.range, x⟩ ∈ C)
    (h2 : ⟨y, a, z⟩ ∈ C) : ⟨z, .iri rdf.type, x⟩ ∈ C := by
  have := h _ hr (mkSubst [("aaa", a), ("xxx", x), ("yyy", y), ("zzz", z)]) (by simp [rdfs3])
    (by simp [rdfs3, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons, h1, h2])
  simpa [rdfs3, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons] using this

theorem rdfs5_mem (hr : rdfs5 ∈ rules) {x y z : Term}
    (h1 : ⟨x, .iri rdfs.subPropertyOf, y⟩ ∈ C) (h2 : ⟨y, .iri rdfs.subPropertyOf, z⟩ ∈ C) :
    ⟨x, .iri rdfs.subPropertyOf, z⟩ ∈ C := by
  have := h _ hr (mkSubst [("xxx", x), ("yyy", y), ("zzz", z)]) (by simp [rdfs5])
    (by simp [rdfs5, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons, h1, h2])
  simpa [rdfs5, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons] using this

theorem rdfs7_mem (hr : rdfs7 ∈ rules) {a b x y : Term}
    (h1 : ⟨a, .iri rdfs.subPropertyOf, b⟩ ∈ C) (h2 : ⟨x, a, y⟩ ∈ C) : ⟨x, b, y⟩ ∈ C := by
  have := h _ hr (mkSubst [("aaa", a), ("bbb", b), ("xxx", x), ("yyy", y)]) (by simp [rdfs7])
    (by simp [rdfs7, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons, h1, h2])
  simpa [rdfs7, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons] using this

theorem rdfs9_mem (hr : rdfs9 ∈ rules) {x y z : Term}
    (h1 : ⟨x, .iri rdfs.subClassOf, y⟩ ∈ C) (h2 : ⟨z, .iri rdf.type, x⟩ ∈ C) :
    ⟨z, .iri rdf.type, y⟩ ∈ C := by
  have := h _ hr (mkSubst [("xxx", x), ("yyy", y), ("zzz", z)]) (by simp [rdfs9])
    (by simp [rdfs9, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons, h1, h2])
  simpa [rdfs9, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons] using this

theorem rdfs11_mem (hr : rdfs11 ∈ rules) {x y z : Term}
    (h1 : ⟨x, .iri rdfs.subClassOf, y⟩ ∈ C) (h2 : ⟨y, .iri rdfs.subClassOf, z⟩ ∈ C) :
    ⟨x, .iri rdfs.subClassOf, z⟩ ∈ C := by
  have := h _ hr (mkSubst [("xxx", x), ("yyy", y), ("zzz", z)]) (by simp [rdfs11])
    (by simp [rdfs11, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons, h1, h2])
  simpa [rdfs11, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons] using this

theorem rdfD2_mem (hr : rdfD2 ∈ rules) {t : Triple} (ht : t ∈ C) :
    ⟨t.p, .iri rdf.type, .iri rdf.Property⟩ ∈ C := by
  have := h _ hr (mkSubst [("xxx", t.s), ("aaa", t.p), ("yyy", t.o)]) (by simp [rdfD2])
    (by simp [rdfD2, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons, ht])
  simpa [rdfD2, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons] using this

theorem rdfs4a_mem (hr : rdfs4a ∈ rules) {t : Triple} (ht : t ∈ C) :
    ⟨t.s, .iri rdf.type, .iri rdfs.Resource⟩ ∈ C := by
  have := h _ hr (mkSubst [("xxx", t.s), ("aaa", t.p), ("yyy", t.o)]) (by simp [rdfs4a])
    (by simp [rdfs4a, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons, ht])
  simpa [rdfs4a, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons] using this

theorem rdfs4b_mem (hr : rdfs4b ∈ rules) {t : Triple} (ht : t ∈ C) :
    ⟨t.o, .iri rdf.type, .iri rdfs.Resource⟩ ∈ C := by
  have := h _ hr (mkSubst [("xxx", t.s), ("aaa", t.p), ("yyy", t.o)]) (by simp [rdfs4b])
    (by simp [rdfs4b, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons, ht])
  simpa [rdfs4b, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons] using this

/-- A rule with one body pattern `⟨x, rdf:type, K⟩` and a head over `x`. -/
private theorem typeRule_mem {r : Rule} (hr : r ∈ rules) {K : IRI} {hd : TPat}
    (hb : r.body = [⟨v "xxx", c rdf.type, c K⟩]) (hh : r.head = hd) (hg : r.guards = [])
    {x : Term} (h1 : ⟨x, .iri rdf.type, .iri K⟩ ∈ C) : hd.apply (mkSubst [("xxx", x)]) ∈ C := by
  have := h _ hr (mkSubst [("xxx", x)]) (by simp [hg])
    (by simp [hb, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons, h1])
  rwa [hh] at this

theorem rdfs6_mem (hr : rdfs6 ∈ rules) {x : Term} (h1 : ⟨x, .iri rdf.type, .iri rdf.Property⟩ ∈ C) :
    ⟨x, .iri rdfs.subPropertyOf, x⟩ ∈ C := by
  simpa [rdfs6, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons] using typeRule_mem h hr rfl rfl rfl h1

theorem rdfs8_mem (hr : rdfs8 ∈ rules) {x : Term} (h1 : ⟨x, .iri rdf.type, .iri rdfs.Class⟩ ∈ C) :
    ⟨x, .iri rdfs.subClassOf, .iri rdfs.Resource⟩ ∈ C := by
  simpa [rdfs8, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons] using typeRule_mem h hr rfl rfl rfl h1

theorem rdfs10_mem (hr : rdfs10 ∈ rules) {x : Term} (h1 : ⟨x, .iri rdf.type, .iri rdfs.Class⟩ ∈ C) :
    ⟨x, .iri rdfs.subClassOf, x⟩ ∈ C := by
  simpa [rdfs10, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons] using typeRule_mem h hr rfl rfl rfl h1

theorem rdfs12_mem (hr : rdfs12 ∈ rules) {x : Term}
    (h1 : ⟨x, .iri rdf.type, .iri rdfs.ContainerMembershipProperty⟩ ∈ C) :
    ⟨x, .iri rdfs.subPropertyOf, .iri rdfs.member⟩ ∈ C := by
  simpa [rdfs12, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons] using typeRule_mem h hr rfl rfl rfl h1

theorem rdfs13_mem (hr : rdfs13 ∈ rules) {x : Term} (h1 : ⟨x, .iri rdf.type, .iri rdfs.Datatype⟩ ∈ C) :
    ⟨x, .iri rdfs.subClassOf, .iri rdfs.Literal⟩ ∈ C := by
  simpa [rdfs13, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons] using typeRule_mem h hr rfl rfl rfl h1

theorem grdfD1String_mem (hr : grdfD1String ∈ rules) {x a : Term} {s : String}
    (h1 : ⟨x, a, .lit (.typed s xsd.string)⟩ ∈ C) :
    ⟨.lit (.typed s xsd.string), .iri rdf.type, .iri xsd.string⟩ ∈ C := by
  have := h _ hr (mkSubst [("xxx", x), ("aaa", a), ("lll", .lit (.typed s xsd.string))])
    (by simp [grdfD1String, Guard.check, mkSubst, List.lookup_cons])
    (by simp [grdfD1String, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons, h1])
  simpa [grdfD1String, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons] using this

theorem grdfD1Lang_mem (hr : grdfD1Lang ∈ rules) {x a : Term} {s t : String}
    (h1 : ⟨x, a, .lit (.lang s t)⟩ ∈ C) :
    ⟨.lit (.lang s t), .iri rdf.type, .iri rdf.langString⟩ ∈ C := by
  have := h _ hr (mkSubst [("xxx", x), ("aaa", a), ("lll", .lit (.lang s t))])
    (by simp [grdfD1Lang, Guard.check, mkSubst, List.lookup_cons])
    (by simp [grdfD1Lang, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons, h1])
  simpa [grdfD1Lang, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons] using this

theorem grdfD1DirLang_mem (hr : grdfD1DirLang ∈ rules) {x a : Term} {s t : String} {d : Direction}
    (h1 : ⟨x, a, .lit (.dirLang s t d)⟩ ∈ C) :
    ⟨.lit (.dirLang s t d), .iri rdf.type, .iri rdf.dirLangString⟩ ∈ C := by
  have := h _ hr (mkSubst [("xxx", x), ("aaa", a), ("lll", .lit (.dirLang s t d))])
    (by simp [grdfD1DirLang, Guard.check, mkSubst, List.lookup_cons])
    (by simp [grdfD1DirLang, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons, h1])
  simpa [grdfD1DirLang, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons] using this

/-- A container-membership rule: body `⟨x, p, y⟩`, guard `p` is some `rdf:_n`. -/
private theorem cmpRule_mem {r : Rule} (hr : r ∈ rules) {hd : TPat}
    (hb : r.body = [⟨v "xxx", v "ppp", v "yyy"⟩]) (hh : r.head = hd)
    (hg : r.guards = [.containerMembership "ppp"]) {x y : Term} {n : Nat}
    (h1 : ⟨x, .iri (rdf.member (n + 1)), y⟩ ∈ C) :
    hd.apply (mkSubst [("xxx", x), ("ppp", .iri (rdf.member (n + 1))), ("yyy", y)]) ∈ C := by
  have := h _ hr (mkSubst [("xxx", x), ("ppp", .iri (rdf.member (n + 1))), ("yyy", y)])
    (by simp [hg, Guard.check, mkSubst, List.lookup_cons, containerIndex?_member])
    (by simp [hb, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons, h1])
  rwa [hh] at this

theorem cmpType_mem (hr : cmpType ∈ rules) {x y : Term} {n : Nat}
    (h1 : ⟨x, .iri (rdf.member (n + 1)), y⟩ ∈ C) :
    ⟨.iri (rdf.member (n + 1)), .iri rdf.type, .iri rdfs.ContainerMembershipProperty⟩ ∈ C := by
  simpa [cmpType, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons] using cmpRule_mem h hr rfl rfl rfl h1

theorem cmpDomain_mem (hr : cmpDomain ∈ rules) {x y : Term} {n : Nat}
    (h1 : ⟨x, .iri (rdf.member (n + 1)), y⟩ ∈ C) :
    ⟨.iri (rdf.member (n + 1)), .iri rdfs.domain, .iri rdfs.Resource⟩ ∈ C := by
  simpa [cmpDomain, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons] using cmpRule_mem h hr rfl rfl rfl h1

theorem cmpRange_mem (hr : cmpRange ∈ rules) {x y : Term} {n : Nat}
    (h1 : ⟨x, .iri (rdf.member (n + 1)), y⟩ ∈ C) :
    ⟨.iri (rdf.member (n + 1)), .iri rdfs.range, .iri rdfs.Resource⟩ ∈ C := by
  simpa [cmpRange, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons] using cmpRule_mem h hr rfl rfl rfl h1

theorem cmpProperty_mem (hr : cmpProperty ∈ rules) {x y : Term} {n : Nat}
    (h1 : ⟨x, .iri (rdf.member (n + 1)), y⟩ ∈ C) :
    ⟨.iri (rdf.member (n + 1)), .iri rdf.type, .iri rdf.Property⟩ ∈ C := by
  simpa [cmpProperty, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons] using cmpRule_mem h hr rfl rfl rfl h1

theorem axiom_mem {a : IRI × IRI × IRI} (hr : axiomRule a ∈ rules) :
    ⟨.iri a.1, .iri a.2.1, .iri a.2.2⟩ ∈ C := by
  have := h _ hr (mkSubst []) (by simp [axiomRule]) (by simp [axiomRule])
  simpa [axiomRule, TPat.apply, Pat.apply, c] using this

theorem rdfs14a_mem (hr : rdfs14a ∈ rules) :
    ⟨.triple (.iri rdf.type) (.iri rdf.type) (.iri rdf.Property), .iri rdf.type,
      .iri rdfs.Proposition⟩ ∈ C := by
  have := h _ hr (mkSubst []) (by simp [rdfs14a]) (by simp [rdfs14a])
  simpa [rdfs14a, TPat.apply, Pat.apply, c] using this

theorem grdfs14O_mem (hr : grdfs14O ∈ rules) {x y a b d : Term}
    (h1 : ⟨x, y, .triple a b d⟩ ∈ C) : ⟨.triple a b d, .iri rdf.type, .iri rdfs.Proposition⟩ ∈ C := by
  have := h _ hr (mkSubst [("xxx", x), ("yyy", y), ("aaa", a), ("bbb", b), ("ccc", d)])
    (by simp [grdfs14O]) (by simp [grdfs14O, abc, tt, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons, h1])
  simpa [grdfs14O, abcProposition, abc, tt, TPat.apply, Pat.apply, mkSubst, c, v, List.lookup_cons] using this

end

end LeanRDF.Decide
