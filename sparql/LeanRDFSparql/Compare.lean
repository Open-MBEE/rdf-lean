import LeanRDFSparql.Results

/-!
# Comparing answers

Two answers agree when they are equal up to a bijection of blank nodes: solution sequences as
multisets of rows (as sequences under ORDER BY), graphs as sets of triples, Booleans as values.
Typed literals of one datatype also agree when their values are equal. The W3C tests, the
differential run against oxilite (`scripts/SparqlDiff.lean`) and the fuzzer's SPARQL oracle
(`leanrdf-fuzz`) all compare with these functions. Test tooling: no theorem uses them.
-/

namespace LeanRDF.Sparql.Compare

open LeanRDF Sparql


abbrev BMap := List (String × String)

/-- Literal equality allowing equal numeric values of the same datatype. -/
def termMatch (μ : BMap) (a b : Term) : Option BMap :=
  match a, b with
  | .bnode x, .bnode y =>
    match μ.lookup x.label with
    | some y' => if y' == y.label then some μ else none
    | none => if μ.any (·.2 == y.label) then none else some ((x.label, y.label) :: μ)
  | .lit (.typed l₁ d₁), .lit (.typed l₂ d₂) =>
    if l₁ == l₂ && d₁ == d₂ then some μ
    else if d₁ == d₂ then
      match (Literal.typed l₁ d₁).value?, (Literal.typed l₂ d₂).value? with
      | some v₁, some v₂ => if v₁.compare? v₂ == some .eq then some μ else none
      | _, _ => none
    else none
  | _, _ => if a == b then some μ else none

def rowMatch (vars : List Var) (μ : BMap) (a b : Mapping) : Option BMap :=
  vars.foldlM (fun m v =>
    match a.find? v, b.find? v with
    | none, none => some m
    | some x, some y => termMatch m x y
    | _, _ => none) μ

/-- Multiset equality of solution lists up to a blank-node bijection, by backtracking. -/
partial def rowsMatch (vars : List Var) (μ : BMap) : List Mapping → List Mapping → Bool
  | [], [] => true
  | a :: as, bs =>
    let rec tryEach (before : List Mapping) : List Mapping → Bool
      | [] => false
      | b :: rest =>
        match rowMatch vars μ a b with
        | some μ' => rowsMatch vars μ' as (before ++ rest) || tryEach (before ++ [b]) rest
        | none => tryEach (before ++ [b]) rest
    tryEach [] bs
  | [], _ :: _ => false

def tripleMatch (μ : BMap) (a b : Triple) : Option BMap := do
  termMatch (← termMatch (← termMatch μ a.s b.s) a.p b.p) a.o b.o

partial def triplesMatch (μ : BMap) : List Triple → List Triple → Bool
  | [], [] => true
  | a :: as, bs =>
    let rec tryEach (before : List Triple) : List Triple → Bool
      | [] => false
      | b :: rest =>
        match tripleMatch μ a b with
        | some μ' => triplesMatch μ' as (before ++ rest) || tryEach (before ++ [b]) rest
        | none => tryEach (before ++ [b]) rest
    tryEach [] bs
  | [], _ :: _ => false

def answersMatch (actual expected : Answer) : Bool :=
  match actual, expected with
  | .solutions va ra, .solutions ve re =>
    ra.length == re.length && rowsMatch (dedup (va ++ ve)) [] ra re
  | .boolean a, .boolean b => a == b
  | .graph a, .graph b => a.size == b.size && triplesMatch [] a.toList b.toList
  | _, _ => false

/-- Sequence equality of solution lists up to a blank-node bijection: the `k`-th row against the
`k`-th row. -/
def rowsMatchSeq (vars : List Var) : BMap → List Mapping → List Mapping → Bool
  | _, [], [] => true
  | μ, a :: as, b :: bs =>
    match rowMatch vars μ a b with
    | some μ' => rowsMatchSeq vars μ' as bs
    | none => false
  | _, _, _ => false

/-- `answersMatch`, but solutions are compared as sequences when `ordered` (a query with
ORDER BY). -/
def answersMatchOrdered (ordered : Bool) (actual expected : Answer) : Bool :=
  match ordered, actual, expected with
  | true, .solutions va ra, .solutions ve re => rowsMatchSeq (dedup (va ++ ve)) [] ra re
  | _, _, _ => answersMatch actual expected

end LeanRDF.Sparql.Compare
