import LeanRDFDecide

/-! A generator of graphs and queries in the fragment, for the completeness run: IRIs from a
small vocabulary with RDFS terms, `rdf:_n` predicates, string and lowercase language literals as
objects, and query blank nodes anchored by a non-vocabulary property. Pairs that `fragment?`
rejects are drawn again. -/

namespace LeanRDF.Decide.Tests.Generate

open Vocab Model

/-- A linear congruential generator. -/
structure Gen where
  seed : UInt64

def Gen.next (g : Gen) : Nat × Gen :=
  let s := g.seed * 6364136223846793005 + 1442695040888963407
  ((s >>> 33).toNat, ⟨s⟩)

def pick {α : Type} [Inhabited α] (xs : List α) : StateM Gen α := do
  let (n, g) := (← get).next
  set g
  return xs[n % xs.length]!

def below (k : Nat) : StateM Gen Nat := do
  let (n, g) := (← get).next
  set g
  return n % k

def ex (s : String) : Term := .iri ⟨"http://example.org/" ++ s⟩

def classes : List Term := ["C0", "C1", "C2", "C3"].map ex
def props : List Term := ["p0", "p1", "p2"].map ex
def inds : List Term := ["a0", "a1", "a2", "a3"].map ex
def members : List IRI := [rdf.member 1, rdf.member 2]
def lits : List Term :=
  [.lit (.typed "s0" xsd.string), .lit (.typed "s1" xsd.string), .lit (.lang "x" "en")]

/-- A data triple: schema, instance, container or literal. -/
def dataTriple : StateM Gen Triple := do
  match ← below 9 with
  | 0 => return ⟨← pick classes, .iri rdfs.subClassOf, ← pick classes⟩
  | 1 => return ⟨← pick props, .iri rdfs.subPropertyOf, ← pick props⟩
  | 2 => return ⟨← pick props, .iri rdfs.domain, ← pick classes⟩
  | 3 => return ⟨← pick props, .iri rdfs.range, ← pick classes⟩
  | 4 => return ⟨← pick inds, .iri rdf.type, ← pick classes⟩
  | 5 => return ⟨← pick inds, .iri (← pick members), ← pick inds⟩
  | 6 => return ⟨← pick inds, ← pick props, ← pick lits⟩
  | 7 => return ⟨.bnode ⟨"d0"⟩, ← pick props, ← pick inds⟩
  | _ => return ⟨← pick inds, ← pick props, ← pick inds⟩

/-- A query triple, over the data's terms, with blank nodes `x` and `y`. -/
def queryTriple (lits' : List Term) : StateM Gen Triple := do
  let node : StateM Gen Term := do
    match ← below 3 with
    | 0 => return .bnode ⟨"x"⟩
    | 1 => return .bnode ⟨"y"⟩
    | _ => pick inds
  match ← below 7 with
  | 0 => return ⟨← node, .iri rdf.type, ← pick classes⟩
  | 1 => return ⟨← pick classes, .iri rdfs.subClassOf, ← pick classes⟩
  | 2 => return ⟨← pick props, .iri rdfs.subPropertyOf, ← pick props⟩
  | 3 => if lits'.isEmpty then return ⟨← node, ← pick props, ← node⟩
         else return ⟨← node, ← pick props, ← pick lits'⟩
  | 4 => return ⟨← pick props, .iri rdf.type, .iri rdf.Property⟩
  | _ => return ⟨← node, ← pick props, ← node⟩

/-- A pair of a graph and a query, not yet checked against the fragment. -/
def pair : StateM Gen (Graph × Graph) := do
  let n ← below 6
  let mut ts : List Triple := []
  for _ in [0:n+2] do ts := ts ++ [← dataTriple]
  let g := Graph.ofList ts
  let gl := ts.filterMap fun t => match t.o with | .lit l => some (Term.lit l) | _ => none
  let m ← below 3
  let mut qs : List Triple := []
  for _ in [0:m+1] do qs := qs ++ [← queryTriple gl]
  return (g, Graph.ofList qs)

/-- `k` pairs in the fragment of `r`, drawn from the seed; with the number of draws. -/
def pairs (r : CRegime) (k : Nat) (seed : UInt64) : List (Graph × Graph) × Nat := Id.run do
  let mut st : Gen := ⟨seed⟩
  let mut out : List (Graph × Graph) := []
  let mut draws := 0
  while out.length < k && draws < 100 * k do
    let (p, st') := pair.run st
    st := st'
    draws := draws + 1
    if fragment? r p.1 p.2 then out := out ++ [p]
  return (out, draws)

end LeanRDF.Decide.Tests.Generate
