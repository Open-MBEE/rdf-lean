import StatementsTests

/-! `lake test` in `statements/`: building this executable checks the scenario and golden tests
at build time; running it does the exhaustive check over small statement graphs, as compiled
code. -/

open LeanRDF LeanRDF.Statements

namespace LeanRDF.Statements.Exhaustive

private def ex (n : String) : Term := .iri ⟨"http://example.org/" ++ n⟩

/-- The subjects and objects a record may have: a term, or a reference to eids 1 to 4 (which may
dangle or point at the record itself). -/
private def subjects : List Node := .term (ex "a") :: (List.range 4).map fun i => .eid (i + 1)
private def objects : List Node := .term (.lit (Literal.str "1")) :: (List.range 4).map fun i => .eid (i + 1)

/-- The record with eid `e`, with clocks that vary with `e`: even eids are retracted, eid 3 has
a valid-time interval. -/
private def recordOf (e : Nat) (s o : Node) : Record :=
  { eid := e, s, p := ⟨"http://example.org/p"⟩, o, txAdded := e
    txRetracted := if e % 2 == 0 then some (e + 2) else none
    validFrom := if e == 3 then some 0 else none, validTo := if e == 3 then some 1000 else none }

/-- All statement graphs with eids `1..n` over the alphabet. -/
private def graphs : Nat → List (List Record)
  | 0 => [[]]
  | n + 1 => (graphs n).flatMap fun rs =>
    subjects.flatMap fun s => objects.map fun o => rs ++ [recordOf (n + 1) s o]

/-- Brute force: the largest set of eids that is closed and acyclic, by trying every subset. -/
private def bruteKernel (g : StatementGraph) : List Nat := Id.run do
  let es := g.eids
  let mut best : List Nat := []
  for mask in List.range (2 ^ es.length) do
    let U := es.zipIdx.filterMap fun (e, i) => if mask / 2 ^ i % 2 == 1 then some e else none
    let closed := U.all fun e => (g.refsOf e).all (· ∈ U)
    -- reachability inside U in at most |U| steps, starting from each member
    let reach (a : Nat) : List Nat := Id.run do
      let mut seen : List Nat := []
      let mut frontier := (g.refsOf a).filter (· ∈ U)
      for _ in [0:U.length] do
        seen := seen ++ frontier.filter (· ∉ seen)
        frontier := (frontier.flatMap fun x => (g.refsOf x).filter (· ∈ U)).filter (· ∉ seen)
      return seen
    let acyclic := U.all fun a => a ∉ reach a
    if closed && acyclic && U.length > best.length then best := U
  return best

/-- The four properties on one graph; an error message, or nothing. -/
private def checkOne (rs : List Record) : Option String := Id.run do
  let some g := (StatementGraph.ofList? rs).toOption | return some "construction failed"
  if g.kernel != bruteKernel g then return some s!"kernel {g.kernel} ≠ brute force {bruteKernel g}"
  for e in g.eids do
    match g.quote e with
    | .ok _ => if e ∉ g.kernel then return some s!"eid {e} quoted outside the kernel"
    | .error _ => if e ∈ g.kernel then return some s!"eid {e} of the kernel not quoted"
  if g.WellFormed then
    for v in [({} : View), { tx := .history }, { tx := .asOf 2, valid := .at 500 }] do
      let ex := g.toRDF v
      unless ex.toList.all (fun t => decide t.WellFormed) do return some "export not strict RDF 1.2"
      match decode v ex with
      | .ok g' => if g' != g then return some "decode ∘ export changed the graph"
      | .error e => return some s!"decode rejected an export: {e}"
  return none

-- @tg: implements:: [[openspec:statement-graphs#Statement graph test corpus]]
-- @tg: verifies:: [[openspec:statement-graphs#Statement graph test corpus#Exhaustive small graphs]] {level: integration}
-- @tg: verifies:: [[openspec:statement-graphs#Export kernel#Kernel agrees with brute force]] {level: integration}
def run : IO UInt32 := do
  let mut n := 0
  let mut wf := 0
  for size in [0:5] do
    for rs in graphs size do
      n := n + 1
      if let some msg := checkOne rs then
        IO.eprintln s!"FAIL on {repr rs}: {msg}"
        return 1
      if decide (∀ r ∈ rs, r.violations = []) then wf := wf + 1
  IO.println s!"exhaustive: {n} statement graphs of at most 4 records checked ({wf} well formed)"
  return 0

end LeanRDF.Statements.Exhaustive

namespace LeanRDF.Statements.MemoryExhaustive

open Cert

private def ex (n : String) : Term := .iri ⟨"http://example.org/" ++ n⟩
private def p : IRI := ⟨"http://example.org/p"⟩

/-- The two base triples of the alphabet, each the mirror of the other. -/
private def ab : Triple := ⟨ex "a", .iri p, ex "b"⟩
private def ba : Triple := ⟨ex "b", .iri p, ex "a"⟩

/-- The test rule set: `p` is symmetric. -/
private def sym : Rule :=
  { name := "sym", body := [⟨.var "x", .const (.iri p), .var "y"⟩]
    head := ⟨.var "y", .const (.iri p), .var "x"⟩ }
private def rules : List Rule := [sym]

/-- The record with eid `e` over a base triple and one of four lifecycles: added in 1; added in 1
and retracted in 2; added in 2; added in 1 with a valid interval ending at 5. -/
private def recordOf (e : Nat) (t : Triple) : Fin 4 → Record
  | 0 => { eid := e, s := .term t.s, p, o := .term t.o, txAdded := 1 }
  | 1 => { eid := e, s := .term t.s, p, o := .term t.o, txAdded := 1, txRetracted := some 2 }
  | 2 => { eid := e, s := .term t.s, p, o := .term t.o, txAdded := 2 }
  | 3 => { eid := e, s := .term t.s, p, o := .term t.o, txAdded := 1, validTo := some 5 }

/-- All stores of eids `1..n` over the alphabet: 8 records per eid. -/
private def stores : Nat → List (List Record)
  | 0 => [[]]
  | n + 1 => (stores n).flatMap fun rs =>
    [ab, ba].flatMap fun t => (List.finRange 4).map fun k => rs ++ [recordOf (n + 1) t k]

/-- The views: `now`, `asOf 1`, `history`, each unfiltered and at valid time 5. -/
private def views : List View :=
  [TxSel.now, .asOf 1, .history].flatMap fun tx => [{ tx }, { tx, valid := .at 5 }]

/-- One step of a certificate: a fact citing a record, the reifying triple of the first record,
the mirror of the previous node by `sym`, or a bogus `sym` node that repeats the previous
conclusion (accepted only for a triple that is its own mirror, which the alphabet has none of). -/
private inductive Step where
  | cite (k : Nat) | reify | mirror | bogus

/-- The certificate of a list of steps over the records `rs`, with the last node as its query. -/
private def build (rs : List Record) (steps : List Step) : Option (MemCert × Graph) := Id.run do
  let mut nodes : Array Cert.Node := #[]
  let mut cits : List Citation := []
  for s in steps do
    let i := nodes.size
    match s with
    | .cite k =>
      let some r := rs[k]? | return none
      nodes := nodes.push { id := i, conclusion := r.base, rule := "fact", premises := [] }
      cits := cits ++ [⟨i, r.eid⟩]
    | .reify =>
      let some r := rs[0]? | return none
      nodes := nodes.push { id := i, conclusion := r.reifying, rule := "fact", premises := [] }
    | .mirror | .bogus =>
      let some prev := nodes.back? | return none
      let t := prev.conclusion
      let c := match s with | .mirror => ⟨t.o, t.p, t.s⟩ | _ => t
      nodes := nodes.push { id := i, conclusion := c, rule := "sym", premises := [i - 1] }
  let some last := nodes.back? | return none
  return some ({ cert := { nodes := nodes.toList, goals := [nodes.size - 1] }, citations := cits },
    Graph.ofList [last.conclusion])

/-- Every step list of length `1..n` over a store of `m` records. -/
private def stepLists (m : Nat) : Nat → List (List Step)
  | 0 => []
  | n + 1 =>
    let one := (List.range m).map Step.cite ++ [.reify, .mirror, .bogus]
    one.map ([·]) ++ (stepLists m n).flatMap fun l => one.map (l ++ [·])

-- @tg: verifies:: [[openspec:certified-memory#Retraction impact#Impact agrees with re-checking on all small stores]] {level: integration}
/-- On every store of at most three records, every pair of views and every strict certificate of
at most four nodes: a certificate accepted in `v₁` is outside `impact v₁ v₂` exactly when it is
accepted in `v₂`. -/
def run : IO UInt32 := do
  let mut n := 0
  let mut accepted := 0
  for size in [0:4] do
    for rs in stores size do
      let some sg := (StatementGraph.ofList? rs).toOption | IO.eprintln "FAIL: store"; return 1
      for steps in stepLists rs.length 4 do
        let some (mc, q) := build sg.records steps | continue
        -- acceptance in each view, once
        let acc := views.map fun v => (v, checkMemB rules sg v q mc)
        for (v₁, ok₁) in acc do
          unless isStrict sg v₁ mc do continue
          for (v₂, ok₂) in acc do
            n := n + 1
            let out := (impact sg v₁ v₂ [mc]).isEmpty
            if ok₁ then
              accepted := accepted + 1
              if out != ok₂ then
                IO.eprintln s!"FAIL on {repr rs}, {repr v₁} → {repr v₂}: outside impact {out}, accepted {ok₂}"
                return 1
  IO.println s!"memory exhaustive: {n} (store, view pair, strict certificate) cases checked ({accepted} accepted in the first view)"
  return 0

end LeanRDF.Statements.MemoryExhaustive

def main : IO UInt32 := do
  let r ← LeanRDF.Statements.Exhaustive.run
  if r != 0 then return r
  LeanRDF.Statements.MemoryExhaustive.run
