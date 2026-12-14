import LeanRDFOwl

/-! Scenarios of `owl-rl#List rule templates`, `#List rule expansion`, `#List rule soundness`, and
the list scenarios of `#OWL conditions`, `#Property chains` and `#OWL 2 RL clash rules`. Every
template is checked against a hand-written reference of its OWL 2 Profiles §4.3 rule for every
length up to 5 and every selection. -/

namespace LeanRDF.Owl.Tests.Templates

open Vocab LeanRDF.Cert

private def ex (n : String) : Term := .iri ⟨"http://example.org/" ++ n⟩
private def o (i : IRI) : Term := .iri i
private def T (s p o : Term) : Triple := ⟨s, p, o⟩
private def ty : Term := .iri rdf.type

/-- The facts `ts` as nodes `0 … m-1`, then `t` by `rule` from all of them, as the only goal. -/
private def ruleCert (ts : List Triple) (rule : String) (t : Triple) : Certificate :=
  { nodes := (ts.zip (List.range ts.length)).map (fun (u, i) => ⟨i, u, "fact", []⟩) ++
      [⟨ts.length, t, rule, List.range ts.length⟩], goals := [ts.length] }

/-- A clash certificate whose nodes are the facts `ts`, all of them premises of `rule`. -/
private def clashCert (rule : String) (ts : List Triple) : Certificate :=
  { nodes := (ts.zip (List.range ts.length)).map fun (t, i) => ⟨i, t, "fact", []⟩, goals := [],
    clash := some ⟨rule, List.range ts.length⟩ }

/-- The list `nodes`, each node's `rdf:first` then its `rdf:rest`, down to `rdf:nil`. -/
private def listTriples : List Term → List Term → List Triple
  | n :: ns, e :: es => T n (o rdf.first) e :: T n (o rdf.rest) (ns.head?.getD (o rdf.nil)) ::
      listTriples ns es
  | _, _ => []

private def accepts (rules : List Rule) (g : Graph) (c : Certificate) (t : Triple) : Bool :=
  (checkQuery rules g (Graph.ofList [t]) c).toBool

/-! ## Instances against hand-written references -/

namespace Ref

private def v (n : String) : Pat := .var n
private def k (i : IRI) : Pat := .const (.iri i)
private def P (s p o : Pat) : TPat := ⟨s, p, o⟩
private def l (i : Nat) : Pat := v ("l#" ++ toString i)
private def e (i : Nat) : Pat := v ("e#" ++ toString i)
private def z (i : Nat) : Pat := v ("z#" ++ toString i)
private def ks (n : Nat) : List Nat := (List.range n).map (· + 1)

/-- `LIST[?l#1, ?e#1, …, ?e#n]` (OWL 2 Profiles §4.3), node by node. -/
def lst (n : Nat) : List TPat :=
  (ks n).flatMap fun i => [P (l i) (k rdf.first) (e i),
    P (l i) (k rdf.rest) (if i = n then k rdf.nil else l (i + 1))]

def R (name : String) (body : List TPat) (head : TPat) : Rule := { name, body, head }
def nm (t : String) (n : Nat) : String := t ++ "-" ++ toString n
def nmi (t : String) (n i : Nat) : String := nm t n ++ "-" ++ toString i
def nmij (t : String) (n i j : Nat) : String := nmi t n i ++ "-" ++ toString j

def prpSpo2 (n : Nat) : Rule :=
  let lp (i : Nat) := v ("l" ++ toString i)
  let pp (i : Nat) := v ("p" ++ toString i)
  let u (i : Nat) := v ("u" ++ toString i)
  R (nm "prp-spo2" n)
    ([P (v "p") (k propertyChainAxiom) (lp 1)] ++
      (ks n).flatMap (fun i => [P (lp i) (k rdf.first) (pp i),
        P (lp i) (k rdf.rest) (if i = n then k rdf.nil else lp (i + 1))]) ++
      (ks n).map fun i => P (u (i - 1)) (pp i) (u i))
    (P (u 0) (v "p") (u n))
def prpKey (n : Nat) : Rule :=
  R (nm "prp-key" n)
    ([P (v "c") (k hasKey) (l 1)] ++ lst n ++ [P (v "x") (k rdf.type) (v "c")] ++
      (ks n).map (fun i => P (v "x") (e i) (z i)) ++ [P (v "y") (k rdf.type) (v "c")] ++
      (ks n).map (fun i => P (v "y") (e i) (z i)))
    (P (v "x") (k sameAs) (v "y"))
def clsInt1 (n : Nat) : Rule :=
  R (nm "cls-int1" n) ([P (v "c") (k intersectionOf) (l 1)] ++ lst n ++
    (ks n).map fun i => P (v "y") (k rdf.type) (e i)) (P (v "y") (k rdf.type) (v "c"))
def clsInt2 (n i : Nat) : Rule :=
  R (nmi "cls-int2" n i) ([P (v "c") (k intersectionOf) (l 1)] ++ lst n ++
    [P (v "y") (k rdf.type) (v "c")]) (P (v "y") (k rdf.type) (e i))
def clsUni (n i : Nat) : Rule :=
  R (nmi "cls-uni" n i) ([P (v "c") (k unionOf) (l 1)] ++ lst n ++
    [P (v "y") (k rdf.type) (e i)]) (P (v "y") (k rdf.type) (v "c"))
def clsOo (n i : Nat) : Rule :=
  R (nmi "cls-oo" n i) ([P (v "c") (k oneOf) (l 1)] ++ lst n) (P (e i) (k rdf.type) (v "c"))
def scmInt (n i : Nat) : Rule :=
  R (nmi "scm-int" n i) ([P (v "c") (k intersectionOf) (l 1)] ++ lst n)
    (P (v "c") (k rdfs.subClassOf) (e i))
def scmUni (n i : Nat) : Rule :=
  R (nmi "scm-uni" n i) ([P (v "c") (k unionOf) (l 1)] ++ lst n)
    (P (e i) (k rdfs.subClassOf) (v "c"))
def elIntE (n i : Nat) : Rule :=
  R (nmi "el-int-e" n i) ([P (v "c") (k rdfs.subClassOf) (v "x"),
    P (v "x") (k intersectionOf) (l 1)] ++ lst n) (P (v "c") (k rdfs.subClassOf) (e i))
def elIntI (n : Nat) : Rule :=
  R (nm "el-int-i" n) ([P (v "x") (k intersectionOf) (l 1)] ++ lst n ++
    (ks n).map fun i => P (v "c") (k rdfs.subClassOf) (e i)) (P (v "c") (k rdfs.subClassOf) (v "x"))

def clash (name : String) (fixed : List TPat) (n i j : Nat) (after : List TPat) : ClashRule :=
  { name := nmij name n i j, body := fixed ++ lst n ++ after }
def prpAdp (n i j : Nat) : ClashRule :=
  clash "prp-adp" [P (v "x") (k rdf.type) (k AllDisjointProperties), P (v "x") (k members) (l 1)] n i j
    [P (v "u") (e i) (v "y"), P (v "u") (e j) (v "y")]
def caxAdc (n i j : Nat) : ClashRule :=
  clash "cax-adc" [P (v "x") (k rdf.type) (k AllDisjointClasses), P (v "x") (k members) (l 1)] n i j
    [P (v "z") (k rdf.type) (e i), P (v "z") (k rdf.type) (e j)]
def eqDiff2 (n i j : Nat) : ClashRule :=
  clash "eq-diff2" [P (v "x") (k rdf.type) (k AllDifferent), P (v "x") (k members) (l 1)] n i j
    [P (e i) (k sameAs) (e j)]
def eqDiff3 (n i j : Nat) : ClashRule :=
  clash "eq-diff3" [P (v "x") (k rdf.type) (k AllDifferent), P (v "x") (k distinctMembers) (l 1)]
    n i j [P (e i) (k sameAs) (e j)]

def sameRule (r r' : Rule) : Bool :=
  r.name == r'.name && r.body == r'.body && r.head == r'.head && r.guards == r'.guards
def sameClash (r r' : ClashRule) : Bool :=
  r.name == r'.name && r.body == r'.body && r.guards == r'.guards

def lens : List Nat := [1, 2, 3, 4, 5]
def eachSel (n : Nat) : List Nat := ks n
def pairSel (n : Nat) : List (Nat × Nat) :=
  (ks n).flatMap fun i => ((ks n).filter (i < ·)).map fun j => (i, j)

def wholeOk (t : ListTemplate) (ref : Nat → Rule) : Bool :=
  lens.all fun n => t.selections n == [.whole] && sameRule (t.instance n .whole) (ref n)
def eachOk (t : ListTemplate) (ref : Nat → Nat → Rule) : Bool :=
  lens.all fun n => t.selections n == (eachSel n).map .each &&
    (eachSel n).all fun i => sameRule (t.instance n (.each i)) (ref n i)
def pairOk (t : ListClashTemplate) (ref : Nat → Nat → Nat → ClashRule) : Bool :=
  lens.all fun n => t.selections n == (pairSel n).map (fun (i, j) => .pair i j) &&
    (pairSel n).all fun (i, j) => sameClash (t.instance n (.pair i j)) (ref n i j)

end Ref

-- @tg: verifies:: [[openspec:owl-rl#List rule templates#An instance is the specification's rule]] {level: unit}
#guard Ref.wholeOk prpSpo2T Ref.prpSpo2 && Ref.wholeOk prpKeyT Ref.prpKey &&
  Ref.wholeOk clsInt1T Ref.clsInt1 && Ref.eachOk clsInt2T Ref.clsInt2 &&
  Ref.eachOk clsUniT Ref.clsUni && Ref.eachOk clsOoT Ref.clsOo && Ref.eachOk scmIntT Ref.scmInt &&
  Ref.eachOk scmUniT Ref.scmUni && Ref.eachOk elIntET Ref.elIntE && Ref.wholeOk elIntIT Ref.elIntI &&
  Ref.pairOk prpAdpT Ref.prpAdp && Ref.pairOk caxAdcT Ref.caxAdc && Ref.pairOk eqDiff2T Ref.eqDiff2 &&
  Ref.pairOk eqDiff3T Ref.eqDiff3

-- @tg: verifies:: [[openspec:owl-rl#List rule templates#An instance is the specification's rule]] {level: unit}
/- `cls-int2` at length 4, member 3, written out. -/
#guard
  let r := clsInt2T.instance 4 (.each 3)
  let v (n : String) : Pat := .var n
  let c (i : IRI) : Pat := .const (.iri i)
  r.name == "cls-int2-4-3" && r.guards.isEmpty &&
  r.body == [⟨v "c", c intersectionOf, v "l#1"⟩,
    ⟨v "l#1", c rdf.first, v "e#1"⟩, ⟨v "l#1", c rdf.rest, v "l#2"⟩,
    ⟨v "l#2", c rdf.first, v "e#2"⟩, ⟨v "l#2", c rdf.rest, v "l#3"⟩,
    ⟨v "l#3", c rdf.first, v "e#3"⟩, ⟨v "l#3", c rdf.rest, v "l#4"⟩,
    ⟨v "l#4", c rdf.first, v "e#4"⟩, ⟨v "l#4", c rdf.rest, c rdf.nil⟩,
    ⟨v "y", c rdf.type, v "c"⟩] &&
  r.head == ⟨v "y", c rdf.type, v "e#3"⟩

-- @tg: verifies:: [[openspec:owl-rl#List rule templates#Pair templates select ordered pairs]] {level: unit}
#guard eqDiff2T.selections 4 ==
    [.pair 1 2, .pair 1 3, .pair 1 4, .pair 2 3, .pair 2 4, .pair 3 4] &&
  (eqDiff2T.instance 4 (.pair 1 3)).name == "eq-diff2-4-1-3"

-- @tg: verifies:: [[openspec:owl-rl#List rule templates#The static chain rules are instances]] {level: unit}
example : prpSpo2T.instance 2 .whole = prpSpo2Two ∧ prpSpo2T.instance 3 .whole = prpSpo2Three :=
  ⟨prpSpo2T_instance_two, prpSpo2T_instance_three⟩

/-! ## Expansion -/

/-- `ex:Person owl:hasKey (ex:name ex:born ex:place)`, and two persons that agree on the three. -/
private def keyFacts : List Triple :=
  [T (ex "Person") (o hasKey) (ex "k1")] ++
  listTriples [ex "k1", ex "k2", ex "k3"] [ex "name", ex "born", ex "place"] ++
  [T (ex "a") ty (ex "Person"), T (ex "a") (ex "name") (ex "Ada"), T (ex "a") (ex "born") (ex "y1815"),
   T (ex "a") (ex "place") (ex "London"),
   T (ex "b") ty (ex "Person"), T (ex "b") (ex "name") (ex "Ada"), T (ex "b") (ex "born") (ex "y1815"),
   T (ex "b") (ex "place") (ex "London")]
private def keyG : Graph := Graph.ofList keyFacts
private def keyCert : Certificate := ruleCert keyFacts "prp-key-3" (T (ex "a") (o sameAs) (ex "b"))

-- @tg: verifies:: [[openspec:owl-rl#List rule expansion#A key over three properties]] {level: unit}
#guard listLengths keyG == [3] && (listRules keyG).any (·.name == "prp-key-3") &&
  accepts (owlRulesFor keyG) keyG keyCert (T (ex "a") (o sameAs) (ex "b")) &&
  !accepts owlRules keyG keyCert (T (ex "a") (o sameAs) (ex "b"))

/-- The sameAs is OWL-entailed. -/
theorem key_entails : keyG.OWLEntails (Graph.ofList [T (ex "a") (o sameAs) (ex "b")]) :=
  -- native: hash-index
  Derives.owlFor_sound_graph keyCert.mu (checkQuery_derives (checkQueryB_ok (by native_decide)))

private def u (n : String) : Term := ex n
private def head (h : Term) : Triple := T (ex "C") (o unionOf) h

-- @tg: verifies:: [[openspec:owl-rl#List rule expansion#Malformed lists give no length]] {level: unit}
/- Two `rdf:first` values on a node, a cycle, a chain without `rdf:nil`: no length, no rule. -/
#guard
  let twoFirsts := Graph.ofList ([head (u "m1")] ++ listTriples [u "m1", u "m2"] [u "A", u "B"] ++
    [T (u "m1") (o rdf.first) (u "Z")])
  let cycle := Graph.ofList [head (u "c1"), T (u "c1") (o rdf.first) (u "A"),
    T (u "c1") (o rdf.rest) (u "c2"), T (u "c2") (o rdf.first) (u "B"), T (u "c2") (o rdf.rest) (u "c1")]
  let open_ := Graph.ofList [head (u "n1"), T (u "n1") (o rdf.first) (u "A"),
    T (u "n1") (o rdf.rest) (u "n2"), T (u "n2") (o rdf.first) (u "B")]
  [twoFirsts, cycle, open_].all fun g => (listLengths g).isEmpty && (listRules g).isEmpty &&
    (listClashRules g).isEmpty

/-- A chain of two properties. -/
private def chain2 : Graph := Graph.ofList
  ([T (ex "p") (o propertyChainAxiom) (ex "q1")] ++ listTriples [ex "q1", ex "q2"] [ex "r", ex "s"])

-- @tg: verifies:: [[openspec:owl-rl#List rule expansion#Static lengths are not duplicated]] {level: unit}
#guard listLengths chain2 == [2] && !(listRules chain2).any (·.name == "prp-spo2-2") &&
  ((owlRulesFor chain2).filter (·.name == "prp-spo2-2")).length == 1

/-- An `owl:AllDifferent` with 20 members. -/
private def diff20 : Graph :=
  let ns := (List.range 20).map fun i => ex ("d" ++ toString i)
  let ms := (List.range 20).map fun i => ex ("m" ++ toString i)
  Graph.ofList ([T (ex "x") ty (o AllDifferent), T (ex "x") (o members) (ex "d0")] ++ listTriples ns ms)

-- @tg: verifies:: [[openspec:owl-rl#List rule expansion#Over the cap]] {level: unit}
#guard listLengths diff20 == [20] &&
  !(listClashRules diff20).any (fun r => r.name.startsWith "eq-diff2-20-") &&
  skippedListLengths diff20 == [(20, maxPairListLength)] &&
  skippedListLengthsText diff20 == "skipped list lengths: 20 (over max-pair-list-length 16)"

/-- The template test graph: lists of lengths 1 to 6 under every list-taking property. -/
def templateGraph : Graph :=
  let mk (p : IRI) (tag : String) (n : Nat) : List Triple :=
    let ns := (List.range n).map fun i => ex (tag ++ toString n ++ "n" ++ toString i)
    let ms := (List.range n).map fun i => ex (tag ++ toString n ++ "m" ++ toString i)
    T (ex (tag ++ toString n)) (o p) (ns.head?.getD (o rdf.nil)) :: listTriples ns ms
  Graph.ofList (([1, 2, 3, 4, 5, 6].zip [propertyChainAxiom, hasKey, intersectionOf, unionOf, oneOf,
    members]).flatMap fun (n, p) => mk p "t" n ++ mk distinctMembers "d" n)

-- @tg: verifies:: [[openspec:owl-rl#List rule expansion#Generated names are unique]] {level: unit}
#guard listLengths templateGraph == [1, 2, 3, 4, 5, 6] &&
  ((owlRulesFor templateGraph).map (·.name)).eraseDups.length == (owlRulesFor templateGraph).length &&
  ((owlELRulesFor templateGraph).map (·.name)).eraseDups.length ==
    (owlELRulesFor templateGraph).length &&
  ((owlClashRulesFor templateGraph).map (·.name)).eraseDups.length ==
    (owlClashRulesFor templateGraph).length

/-! ## Soundness -/

-- @tg: verifies:: [[openspec:owl-rl#List rule soundness#Soundness for every length]] {level: unit}
example : ∀ t ∈ owlListTemplates ++ elListTemplates, ∀ n s, s ∈ t.selections n →
    (t.instance n s).SoundIn OWLCore := ListTemplate.instance_sound

-- @tg: verifies:: [[openspec:owl-rl#List rule soundness#The generator is not trusted]] {level: unit}
example : ∀ g, ∀ r ∈ listRules g, r.SoundIn OWLCore := listRules_sound

/-- `_:x a owl:AllDisjointClasses ; owl:members (ex:Cat ex:Dog ex:Fish)`, `ex:tom a ex:Cat, ex:Fish`. -/
private def adcFacts : List Triple :=
  let x : Term := .bnode ⟨"x"⟩
  let ns : List Term := [.bnode ⟨"c1"⟩, .bnode ⟨"c2"⟩, .bnode ⟨"c3"⟩]
  [T x ty (o AllDisjointClasses), T x (o members) (.bnode ⟨"c1"⟩)] ++
    listTriples ns [ex "Cat", ex "Dog", ex "Fish"] ++
    [T (ex "tom") ty (ex "Cat"), T (ex "tom") ty (ex "Fish")]
private def adcG : Graph := Graph.ofList adcFacts

-- @tg: verifies:: [[openspec:owl-rl#List rule soundness#A list clash is an inconsistency]] {level: unit}
#guard checkClashB (owlRulesFor adcG) (owlClashRulesFor adcG) adcG (clashCert "cax-adc-3-1-3" adcFacts) &&
  !checkClashB owlRules owlClashRules adcG (clashCert "cax-adc-3-1-3" adcFacts)

/-- No OWL interpretation satisfies the graph. -/
theorem adc_inconsistent : ¬ ∃ I : DInterp, I.IsOWL ∧ I.Satisfies adcG :=
  -- native: hash-index
  checkClash_sound_owlFor (c := clashCert "cax-adc-3-1-3" adcFacts) (checkClashB_ok (by native_decide))

/-! ## Conditions, chains and clashes -/

-- @tg: verifies:: [[openspec:owl-rl#OWL conditions#A union contains its members]] {level: unit}
example {I : SimpleInterp} (h : OWLConds I) {c l : I.Dom} {ds : List I.Dom}
    (hu : I.IEXT (I.IS unionOf) c l) (hl : ListOf I l ds) :
    ∀ d ∈ ds, ∀ y, I.InClass y d → I.InClass y c :=
  unionOf_sub h hu hl

/-- `:p owl:propertyChainAxiom (:q1 :q2 :q3 :q4 :q5)` and a path along `:q1` to `:q5`. -/
private def chain5Facts : List Triple :=
  let qs := (List.range 5).map fun i => ex ("q" ++ toString (i + 1))
  let ns := (List.range 5).map fun i => ex ("k" ++ toString (i + 1))
  [T (ex "p") (o propertyChainAxiom) (ex "k1")] ++ listTriples ns qs ++
    (List.range 5).map fun i => T (ex ("a" ++ toString i)) (ex ("q" ++ toString (i + 1)))
      (ex ("a" ++ toString (i + 1)))
private def chain5G : Graph := Graph.ofList chain5Facts
private def chain5Cert : Certificate := ruleCert chain5Facts "prp-spo2-5" (T (ex "a0") (ex "p") (ex "a5"))

-- @tg: verifies:: [[openspec:owl-rl#Property chains#A chain of five properties derives]] {level: unit}
#guard accepts (owlRulesFor chain5G) chain5G chain5Cert (T (ex "a0") (ex "p") (ex "a5")) &&
  (match checkQuery owlRules chain5G (Graph.ofList [T (ex "a0") (ex "p") (ex "a5")]) chain5Cert with
    | .error e => e == "node 16: unknown rule prp-spo2-5"
    | .ok () => false)

/-- `_:d a owl:AllDifferent ; owl:members (ex:a ex:b ex:c)` and `ex:a owl:sameAs ex:b`. -/
private def diffFacts : List Triple :=
  let d : Term := .bnode ⟨"d"⟩
  [T d ty (o AllDifferent), T d (o members) (.bnode ⟨"n1"⟩)] ++
    listTriples [.bnode ⟨"n1"⟩, .bnode ⟨"n2"⟩, .bnode ⟨"n3"⟩] [ex "a", ex "b", ex "c"] ++
    [T (ex "a") (o sameAs) (ex "b")]
private def diffG : Graph := Graph.ofList diffFacts

-- @tg: verifies:: [[openspec:owl-rl#OWL 2 RL clash rules#All-different individuals clash with sameAs]] {level: unit}
#guard checkClashB (owlRulesFor diffG) (owlClashRulesFor diffG) diffG (clashCert "eq-diff2-3-1-2" diffFacts) &&
  !checkClashB owlRules owlClashRules diffG (clashCert "eq-diff2-3-1-2" diffFacts)

end LeanRDF.Owl.Tests.Templates
