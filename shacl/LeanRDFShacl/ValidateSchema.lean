module
public import LeanRDFShacl.Agreement

@[expose] public section

/-!
# The schema validator

`validateSchema G σ` computes the typing of `Fixpoint.lean` on finitely many pairs: those the
focus pairs reach through the pairs a typing reads (`depsX`: each value node with each
referenced shape). They lie in the domain, the terms of the data graph and the `sh:targetNode`
terms crossed with the indices, which bounds the closure. The set is closed, so the operators
restricted to it are exact there (`CorrectSchema.lean`). Each least fixpoint is computed by
iterating from the empty assignment until the number of pairs stops growing; assignments are
materialized as hash sets of pairs.

The report lists, for every focus node that certainly violates its shape, a result per failing
component as `validate` does, with the results of a property shape's own validation for
`sh:property` (a value node and property shape already being reported on further up are not
reported on again), and the focus nodes whose typing is `undetermined`.
-/

namespace LeanRDF.Shacl

open Vocab

section

variable {G : Graph} (X : GIdx G)

/-- `sh:xone`, computed. -/
def oneB (pB nB : Term → Nat → Bool) : List Nat → Term → Bool
  | [], _ => false
  | j :: js, v => (pB v j && js.all (fun k => !nB v k)) || (!nB v j && oneB pB nB js v)

-- @tg: implements:: [[openspec:shacl-core#Proven schema validator]]
/-- The results of a component at a focus node, conformance to a referenced shape being read
from `pB` at positive occurrences and `nB` at negative ones. For `sh:property` it gives one
result per non-conforming value node; the report replaces them by the property shape's own
results. -/
def compResultsR (k : Ctx) (pB nB : Term → Nat → Bool) : RComponent → Term → List Result
  | .test t, x => ((vals X k.path x).filter fun v => !t.ok v).map fun v => k.mk' x (some v) t.iri
  | .class_ c, x =>
    ((vals X k.path x).filter fun v => !instB X v c).map fun v =>
      k.mk' x (some v) (.class_ c : RComponent).iri
  | .minCount n, x =>
    if (vals X k.path x).length < n then [k.mk' x none (.minCount n : RComponent).iri] else []
  | .maxCount n, x =>
    if n < (vals X k.path x).length then [k.mk' x none (.maxCount n : RComponent).iri] else []
  | .uniqueLang, x =>
    (dupLangs (vals X k.path x)).map fun _ => k.mk' x none (RComp.uniqueLang : RComponent).iri
  | .equals p, x =>
    let vs := vals X k.path x
    let os := valueNodesX X (.pred p) x
    ((vs.filter fun v => !os.contains v) ++ (os.filter fun o => !vs.contains o)).map fun v =>
      k.mk' x (some v) (.equals p : RComponent).iri
  | .disjoint p, x =>
    ((vals X k.path x).filter fun v => decide (⟨x, .iri p, v⟩ ∈ G)).map fun v =>
      k.mk' x (some v) (.disjoint p : RComponent).iri
  | .lessThan p, x =>
    ((vals X k.path x).flatMap fun v =>
      ((valueNodesX X (.pred p) x).filter fun w => !lessB false v w).map fun _ => v).map fun v =>
      k.mk' x (some v) (.lessThan p : RComponent).iri
  | .lessThanOrEquals p, x =>
    ((vals X k.path x).flatMap fun v =>
      ((valueNodesX X (.pred p) x).filter fun w => !lessB true v w).map fun _ => v).map fun v =>
      k.mk' x (some v) (.lessThanOrEquals p : RComponent).iri
  | .not j, x =>
    ((vals X k.path x).filter fun v => nB v j).map fun v => k.mk' x (some v) (.not j : RComponent).iri
  | .and js, x =>
    ((vals X k.path x).filter fun v => !js.all (pB v ·)).map fun v =>
      k.mk' x (some v) (.and js : RComponent).iri
  | .or js, x =>
    ((vals X k.path x).filter fun v => !js.any (pB v ·)).map fun v =>
      k.mk' x (some v) (.or js : RComponent).iri
  | .xone js, x =>
    ((vals X k.path x).filter fun v => !oneB pB nB js v).map fun v =>
      k.mk' x (some v) (.xone js : RComponent).iri
  | .node j, x =>
    ((vals X k.path x).filter fun v => !pB v j).map fun v => k.mk' x (some v) (.node j : RComponent).iri
  | .property j, x =>
    ((vals X k.path x).filter fun v => !pB v j).map fun v =>
      k.mk' x (some v) (.property j : RComponent).iri
  | .qualifiedMin j n sibs, x =>
    if ((vals X k.path x).filter fun v => pB v j && sibs.all (fun l => !nB v l)).length < n
    then [k.mk' x none (.qualifiedMin j n sibs : RComponent).iri] else []
  | .qualifiedMax j n sibs, x =>
    if n < ((vals X k.path x).filter fun v => nB v j && sibs.all (fun l => !pB v l)).length
    then [k.mk' x none (.qualifiedMax j n sibs : RComponent).iri] else []
  | .closed allowed, x =>
    (vals X k.path x).flatMap fun v =>
      ((X.bySubj.get.getD v []).filter fun t => !allowedB allowed t.p).map fun t =>
        { k.mk' x (some t.o) (.closed allowed : RComponent).iri with path := predPath t.p }
  | .hasValue t, x =>
    if (vals X k.path x).contains t then [] else [k.mk' x none (.hasValue t : RComponent).iri]

/-- What a schema shape contributes to its results. -/
def RShape.ctx (r : RShape) : Ctx := ⟨r.id, r.path, r.severity, r.messages⟩

/-- `x` violates shape `i`, conformance being read from `pB` and `nB`: the computed
`violOp`. -/
def violB (σ : Schema) (pB nB : Term → Nat → Bool) (x : Term) (i : Nat) : Bool :=
  let r := σ.get i
  !r.deactivated && r.comps.any fun c => !(compResultsR X r.ctx pB nB c x).isEmpty

end

/-! ## Finite assignments -/

/-- Add the elements of `l` that are not yet in `acc`, with a hash set (`addNew`). -/
def addNewF {α : Type} [BEq α] [Hashable α] (acc l : List α) : List α :=
  (addNewGo (Std.HashSet.ofList acc) acc.toArray l).toList

/-- Add the successors of every element until nothing changes, at most `n` times. -/
def closureL {α : Type} [BEq α] [Hashable α] (step : α → List α) : Nat → List α → List α
  | 0, S => S
  | n + 1, S =>
    let S' := addNewF S (S.flatMap step)
    if S'.length = S.length then S else closureL step n S'

/-- A finite assignment: a hash set of pairs and its size. -/
structure BSet where
  set : Std.HashSet (Term × Nat)
  count : Nat

/-- Whether a pair is in the assignment. -/
def BSet.mem (B : BSet) (x : Term) (i : Nat) : Bool := B.set.contains (x, i)

/-- The pairs of `U` that `f` holds of, materialized. -/
def matB (U : List (Term × Nat)) (f : Term → Nat → Bool) : BSet :=
  let l := U.filter fun p => f p.1 p.2
  ⟨Std.HashSet.ofList l, l.length⟩

/-- The empty assignment. -/
def BSet.empty : BSet := ⟨∅, 0⟩

/-- Iterate `next` from `B` until the number of pairs stops growing, at most `n` times. -/
def fixLoop (next : BSet → BSet) : Nat → BSet → BSet
  | 0, B => B
  | n + 1, B =>
    let B' := next B
    if B'.count = B.count then B else fixLoop next n B'

/-- The least fixpoint of `next` on `U`, from the empty assignment. -/
def lfpB (U : List (Term × Nat)) (next : BSet → BSet) : BSet :=
  fixLoop next (U.length + 1) .empty

/-! ## The domain -/

namespace Schema

variable (σ : Schema)

/-- The `sh:targetNode` terms of the schema. -/
def nodeTargets : List Term :=
  σ.shapes.toList.flatMap fun r => r.targets.filterMap fun
    | .node t => some t
    | _ => none

/-- A bound on the indices: past every shape and every reference. -/
def bound : Nat := σ.size + 1 + (σ.refs.map (·.2.1)).foldr max 0

end Schema

/-- The domain of the computation: the terms of the data graph and the target nodes. -/
def domain (G : Graph) (σ : Schema) : List Term := graphTerms G ++ σ.nodeTargets

section

variable {G : Graph} (X : GIdx G) (σ : Schema)

/-- The domain, from the indexes of the graph. -/
def domainX : List Term := X.terms.get ++ σ.nodeTargets

/-- The pairs the computation may cover: the domain crossed with the indices. -/
def pairsX : List (Term × Nat) := (domainX X σ).flatMap fun x => (List.range σ.bound).map (x, ·)

/-- The pairs the typing of `(x, i)` reads: each value node of `x` under shape `i` with each
shape a component of `i` refers to. -/
def depsX (p : Term × Nat) : List (Term × Nat) :=
  let r := σ.get p.2
  r.comps.flatMap fun c => (vals X r.path p.1).flatMap fun v => (c.refs.map (·.1)).map (v, ·)

/-- The pairs reached from `seeds` through `depsX`: the pairs the computation covers. -/
def universeX (seeds : List (Term × Nat)) : List (Term × Nat) :=
  closureL (depsX X σ) ((seeds.length + (domainX X σ).length) * σ.bound + 1) (addNewF [] seeds)

variable (U : List (Term × Nat))

/-- The least violations, given the negative reading `W`, computed on `U`. -/
def stableB (W : BSet) : BSet :=
  lfpB U fun B => matB U fun x i => violB X σ (fun v j => !B.mem v j) (fun v j => !W.mem v j) x i

/-- The certain violations, computed on `U`. -/
def certainB : BSet := lfpB U fun B => stableB X σ U (stableB X σ U B)

/-- The typing from the computed violations. -/
def typingOf (c p : BSet) (x : Term) (i : Nat) : Truth3 :=
  if c.mem x i then .violates else if p.mem x i then .undetermined else .conforms

/-- The focus nodes of a schema shape, each once. -/
def focusNodesR (r : RShape) : List Term := uniqF (r.targets.flatMap (targetNodes X))

/-- The focus pairs of the schema. -/
def fociX : List (Term × Nat) :=
  (List.range σ.size).flatMap fun i => (focusNodesR X (σ.get i)).map (·, i)

/-! ## Results -/

variable (cB pB : Term → Nat → Bool)

/-- The results of shape `j` at `v`, `cB` and `pB` being the certain and possible violations:
a result per failing component as `compResultsR` gives it, except that `sh:property` gives
the results of the property shape at each value node that certainly violates it. `anc` holds
the pairs being reported on, which are not reported on again inside themselves; `fuel`
bounds the depth. -/
def resultsR : Nat → List (Term × Nat) → Term → Nat → List Result
  | 0, _, _, _ => []
  | n + 1, anc, v, j =>
    let r := σ.get j
    if r.deactivated then []
    else r.comps.flatMap fun
      | .property l =>
        ((vals X r.path v).filter fun w => cB w l && !anc.contains (w, l)).flatMap fun w =>
          resultsR n ((w, l) :: anc) w l
      | c => compResultsR X r.ctx (fun w l => !cB w l) (fun w l => !pB w l) c v

end

/-- A validation report of a schema: the results, and the focus nodes (with their shape
index) whose typing is undetermined. -/
structure SchemaReport where
  conforms : Bool
  results : List Result
  undetermined : List (Term × Nat)
  deriving Inhabited

-- @tg: implements:: [[openspec:shacl-core#Proven schema validator]]
/-- Validate the data graph against a schema, with the indexes of the graph built once. -/
def validateSchema (G : Graph) (σ : Schema) : SchemaReport :=
  let X := GIdx.build G
  let foci := fociX X σ
  let U := universeX X σ foci
  let c := certainB X σ U
  let p := stableB X σ U c
  let fuel := U.length + 1
  { conforms := foci.all fun (x, i) => !c.mem x i && !p.mem x i
    results := foci.flatMap fun (x, i) =>
      if c.mem x i then resultsR X σ c.mem p.mem fuel [(x, i)] x i else []
    undetermined := foci.filter fun (x, i) => !c.mem x i && p.mem x i }

/-- The typing of a pair, computed (`typingB_eq`). -/
def typingB (G : Graph) (σ : Schema) (x : Term) (i : Nat) : Truth3 :=
  let X := GIdx.build G
  let U := universeX X σ (if i < σ.bound then [(x, i)] else [])
  let c := certainB X σ U
  typingOf c (stableB X σ U c) x i

end LeanRDF.Shacl
