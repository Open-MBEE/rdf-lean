module
public import Std.Data.HashMap
public import LeanRDF.Model.Check

@[expose] public section

/-!
# The canonical presentation of a closure

The untrusted half of countermodel finding, as a pure function. Given the closure of the data,
together with the representative triples of `repTriples`, under a regime's rules:
- every IRI, blank node and literal of the closure gets a sort of its own;
- every key of a closure triple term, the sorts of its three components, gets a triple sort of
  its own, so triple terms with different components are told apart;
- the representatives give the default sorts (unlisted IRIs, unlisted `rdf:_n`, the four literal
  kinds, triple terms) the facts their infinitely many elements need;
- the closure's triples are the `IEXT` table.

This is the Herbrand model of the closure. It satisfies the regime's conditions only where the
rules are complete for the data, and `checkCountermodel` decides that: a candidate it rejects is
never a REFUTED verdict.
-/

namespace LeanRDF.Model.Canonical

open Vocab

/-- The representative of unlisted IRIs (sort 0). -/
def repIri : IRI := ⟨"urn:leanrdf:model:iri"⟩
/-- The property that carries the representatives. -/
def repProp : IRI := ⟨"urn:leanrdf:model:rep"⟩
/-- The representative of unlisted `rdf:_n`, used as a predicate: the container axioms of the
rules fire for an `rdf:_n` in predicate position. -/
def repCmp : IRI := rdf.member 999999999
def repString : Literal := .typed "urn:leanrdf:model:string" xsd.string
def repLang : Literal := .lang "urn:leanrdf:model:lang" "x-leanrdf"
def repDir : Literal := .dirLang "urn:leanrdf:model:dirlang" "x-leanrdf" .ltr
def repOther : Literal := .typed "urn:leanrdf:model:other" ⟨"urn:leanrdf:model:datatype"⟩
def repTriple : Term := .triple (.iri repIri) (.iri repProp) (.iri repIri)

/-- The IRIs of a term, at any depth. -/
def termIris : Term → List IRI
  | .iri i => [i]
  | .triple s p o => termIris s ++ termIris p ++ termIris o
  | _ => []

/-- The IRIs of a graph, each once, in the order of `dedup` (`dedupX_eq`). -/
def graphIris (g : Graph) : List IRI :=
  dedupX (g.toList.flatMap fun t => termIris t.s ++ termIris t.p ++ termIris t.o)

-- @tg: implements:: [[openspec:countermodels#Countermodel finder]] {note: "the representatives"}
/-- The triples added to the data before saturation: one per default sort, and one per IRI of
the query, so that every query IRI has a sort of its own. -/
def repTriples (q : Graph) : List Triple :=
  let r := Term.iri repProp
  [⟨.iri repIri, r, .lit repString⟩, ⟨.iri repIri, .iri repCmp, .lit repLang⟩, ⟨.iri repIri, r, .lit repDir⟩,
   ⟨.iri repIri, r, .lit repOther⟩, ⟨.iri repIri, r, repTriple⟩] ++
  (graphIris q).map fun i => ⟨.iri i, r, .iri repIri⟩

/-- The atoms of a term: IRIs, blank nodes and literals, at any depth. -/
def atoms : Term → List Term
  | .triple s p o => atoms s ++ atoms p ++ atoms o
  | t => [t]

/-! ## Representatives over recognized datatypes -/

/-- The representative of the default sort of a kind of recognized XSD values, over `ds`: a
canonical literal of a value of that kind. -/
def repValue (ds : List Xsd.DType) : SortKind → Option Literal
  | .integer => some ((Xsd.DValue.num 987654321).canonLit ds)
  | .decimal => some ((Xsd.DValue.num ((123456789 : Rat) / 1000)).canonLit ds)
  | .boolean => some ((Xsd.DValue.bool true).canonLit ds)
  | .dateTime => some ((Literal.typed "2999-12-31T00:00:00Z" Xsd.DType.dateTime.iri).vcanon ds)
  | _ => none

/-- The kinds of recognized XSD values that `ds` uses, each once, in a fixed order. -/
def valueKinds (ds : List Xsd.DType) : List SortKind :=
  [SortKind.integer, .decimal, .boolean, .dateTime].filter (· ∈ kindsOver ds)

/-- The representatives of the value kinds of `ds`, with their kinds. -/
def repValues (ds : List Xsd.DType) : List (SortKind × Literal) :=
  (valueKinds ds).filterMap fun k => (repValue ds k).map (k, ·)

/-- The literals of a graph, at any depth, each once. -/
def graphLits (g : Graph) : List Literal :=
  dedupX (g.toList.flatMap fun t => (atoms t.s ++ atoms t.p ++ atoms t.o).filterMap fun
    | .lit l => some l
    | _ => none)

-- @tg: implements:: [[openspec:countermodels#Countermodels over recognized datatypes]] {note: "the representatives over ds"}
/-- The representatives over `ds`: those of `repTriples`, one literal per value kind of `ds`,
and, when `ds` is not empty, every denoting literal of the query (which the finder normalizes
first), so that each gets a sort of its own. For `ds = []` it is `repTriples`. -/
def repTriplesOver (ds : List Xsd.DType) (q : Graph) : List Triple :=
  if ds.isEmpty then repTriples q else
  let r := Term.iri repProp
  repTriples q ++ (repValues ds).map (fun (_, l) => ⟨.iri repIri, r, .lit l⟩) ++
    ((graphLits q).filter (litDenotesOver ds)).map fun l => ⟨.iri repIri, r, .lit l⟩

private structure St where
  kinds : Array SortKind := #[]
  iris : Std.HashMap IRI Nat := {}
  bnodes : Std.HashMap BlankNode Nat := {}
  lits : Std.HashMap Literal Nat := {}

private def St.fresh (s : St) (k : SortKind) : Nat × St := (s.kinds.size, { s with kinds := s.kinds.push k })

/-- The sort of a term: `atom` for IRIs, blank nodes and literals; for a triple term, the
table entry of its components' sorts, or the default triple sort. -/
private def termSort (atom : Term → Nat) (tts : Std.HashMap (Nat × Nat × Nat) Nat) (dflt : Nat) :
    Term → Nat
  | .triple s p o =>
    tts.getD (termSort atom tts dflt s, termSort atom tts dflt p, termSort atom tts dflt o) dflt
  | t => atom t

/-- Give every triple term inside `t` whose key is new, and is not `skip`, a fresh triple sort,
inner terms first, so an outer key uses the sorts of the inner terms. -/
private def addKeys (atom : Term → Nat) (dflt : Nat) (skip : Nat × Nat × Nat) :
    St × Std.HashMap (Nat × Nat × Nat) Nat → Term → St × Std.HashMap (Nat × Nat × Nat) Nat
  | acc, .triple s p o =>
    let acc := addKeys atom dflt skip (addKeys atom dflt skip (addKeys atom dflt skip acc s) p) o
    let (st, tts) := acc
    let key := (termSort atom tts dflt s, termSort atom tts dflt p, termSort atom tts dflt o)
    if key == skip || tts.contains key then acc
    else let (k, st') := st.fresh .triple; (st', tts.insert key k)
  | acc, _ => acc

-- @tg: implements:: [[openspec:countermodels#Countermodel finder]]
/-- The canonical presentation of a closure (which includes `repTriplesOver ds`), over the
recognized datatypes `ds`: literals get sorts of their kinds over `ds` (`kindOfLitOver`), and
the value kinds of `ds` default sorts of their own. -/
@[no_expose] def buildOver (ds : List Xsd.DType) (closure : List Triple) : Presentation := Id.run do
  let mut st : St := {}
  -- the default sorts, in a fixed order
  let (s0, st1) := st.fresh .base; st := st1          -- 0: unlisted IRIs
  let (sCmp, st2) := st.fresh .base; st := st2        -- unlisted rdf:_n
  let (sStr, st3) := st.fresh .string; st := st3
  let (sLang, st4) := st.fresh .lang; st := st4
  let (sDir, st5) := st.fresh .dirLang; st := st5
  let (sOther, st6) := st.fresh .other; st := st6
  let (sTriple, st7) := st.fresh .triple; st := st7
  st := { st with iris := (st.iris.insert repIri s0).insert repCmp sCmp }
  -- the default sorts of the value kinds of `ds`, none for `ds = []`
  let mut valueDefaults : List (SortKind × Literal × Nat) := []
  for (k, l) in repValues ds do
    let (sk, st') := st.fresh k; st := st'
    valueDefaults := valueDefaults ++ [(k, l, sk)]
  let defaults : List (Literal × Nat) :=
    [(repString, sStr), (repLang, sLang), (repDir, sDir), (repOther, sOther)] ++
      valueDefaults.map fun (_, l, k) => (l, k)
  let valueSort (k : SortKind) : Nat := ((valueDefaults.find? (·.1 == k)).map (·.2.2)).getD 0
  -- one sort per atom of the closure
  for t in closure do
    for a in atoms t.s ++ atoms t.p ++ atoms t.o do
      match a with
      | .iri i =>
        unless st.iris.contains i do
          let (k, st') := st.fresh .base
          st := { st' with iris := st'.iris.insert i k }
      | .bnode b =>
        unless st.bnodes.contains b do
          let (k, st') := st.fresh .base
          st := { st' with bnodes := st'.bnodes.insert b k }
      | .lit l =>
        let v := normLitOver ds l
        -- an ill-typed literal (of `xsd:string`, or of a datatype in `ds`) denotes nothing and
        -- gets no sort of its own
        unless !litDenotesOver ds l || st.lits.contains v || defaults.any (·.1 == v) do
          let (k, st') := st.fresh (kindOfLitOver ds v)
          st := { st' with lits := st'.lits.insert v k }
      | .triple _ _ _ => pure ()
  let atom (st : St) : Term → Nat := fun
    | .iri i => st.iris.getD i s0
    | .bnode b => st.bnodes.getD b s0
    | .lit l => let v := normLitOver ds l
      match defaults.find? (·.1 == v) with
      | some (_, k) => k
      | none => st.lits.getD v sOther
    | .triple _ _ _ => sTriple
  -- one triple sort per key of a closure triple term, at any depth; the representative triple
  -- term keeps the default sort, which stands for every unlisted key
  let atomSorts := atom st
  let repKey : Nat × Nat × Nat := match repTriple with
    | .triple s p o => (atomSorts s, atomSorts p, atomSorts o)
    | _ => (0, 0, 0)
  let mut tts : Std.HashMap (Nat × Nat × Nat) Nat := {}
  for t in closure do
    for term in [t.s, t.p, t.o] do
      let (st', tts') := addKeys atomSorts sTriple repKey (st, tts) term
      st := st'; tts := tts'
  let sortT : Term → Nat := termSort atomSorts tts sTriple
  -- the IEXT table, each entry once
  let mut seen : Std.HashSet (Nat × Nat × Nat) := {}
  let mut ext : Array (Nat × Nat × Nat) := #[]
  for t in closure do
    let e := (sortT t.p, sortT t.s, sortT t.o)
    unless seen.contains e do
      seen := seen.insert e
      ext := ext.push e
  -- the flags: resources are subjects and objects, properties are predicates or typed
  -- rdf:Property; literal and triple sorts are resources; a sort with neither flag is a resource
  let n := st.kinds.size
  let sType := st.iris.getD rdf.type n
  let sProp := st.iris.getD rdf.Property n
  let mut ir : Array Bool := Array.replicate n false
  let mut ip : Array Bool := Array.replicate n false
  for (p, s, o) in ext do
    ip := ip.set! p true; ir := (ir.set! s true).set! o true
    if p == sType && o == sProp then ip := ip.set! s true
  -- a triple term denotes only when its subject and object are resources and its predicate a
  -- property (RDF 1.2 Semantics §5), so the positions inside triple terms set the flags too
  let rec inner : Nat → Term → List (Nat × Bool)   -- (sort, true for a property position)
    | 0, _ => []
    | fuel + 1, .triple s' p' o' =>
      [(sortT s', false), (sortT p', true), (sortT o', false)] ++
        inner fuel s' ++ inner fuel p' ++ inner fuel o'
    | _, _ => []
  for t in closure do
    for term in [t.s, t.p, t.o] do
      for (k, isProp) in inner 64 term do
        if isProp then ip := ip.set! k true else ir := ir.set! k true
  for k in [0:n] do
    if st.kinds[k]! != .base || !(ir[k]! || ip[k]!) then ir := ir.set! k true
  return { kinds := st.kinds, ir, ip,
           iris := st.iris.toList, defaultIri := s0, defaultCmp := sCmp,
           strSort := sStr, langSort := sLang, dirSort := sDir, otherSort := sOther,
           overrides := st.lits.toList, tripleSort := sTriple, tripleSorts := tts.toList,
           ext := ext.toList,
           assign := st.bnodes.toList,
           intSort := valueSort .integer, decSort := valueSort .decimal,
           boolSort := valueSort .boolean, dtSort := valueSort .dateTime }

/-- The canonical presentation of a closure (which includes `repTriples`): `buildOver []`. -/
@[no_expose] def build (closure : List Triple) : Presentation := buildOver [] closure

end LeanRDF.Model.Canonical
