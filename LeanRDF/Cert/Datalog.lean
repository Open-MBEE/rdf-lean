module
public import LeanRDF.Cert.Json
public import LeanRDF.Cert.Check

@[expose] public section

/-!
# CertifyingDatalog export

A certificate as a `GraphProblemInput` of knowsys/CertifyingDatalog: every triple becomes the
atom `triple(s, p, o)` over N-Triples constants, every rule a Datalog rule, and every node a
vertex with the atoms its rule instance needs as predecessors. Their verified checker can then
re-check our certificates independently; it is a cross-check, not part of LeanRDF's trusted
base.

Datalog has no function terms, and CertifyingDatalog has no guards, so both become facts:
- a guard is a body atom over one predicate per guard kind (`stringLiteral/1` and the others),
  with a fact for every term of the graph and of the certificate's conclusions that the guard's
  `check` accepts;
- a triple-term pattern over variables is a fresh variable `?_tN` with a body atom
  `tt(?_tN, s, p, o)`, with a fact `tt(c, s, p, o)` for every triple term `c = <<( s p o )>>` of
  the graph and of the conclusions. A head triple-term pattern reuses the variable of the
  identical body pattern; a rule whose head has a triple-term pattern found in no body pattern
  is left out, and no rule of the shipped lists is.

CertifyingDatalog's graph validation (`-g`) checks against the universal database: a vertex with
no predecessors is accepted whatever it is. So the export has one such vertex the checker may
take on trust besides the computed facts, the atom `graph()`: every graph triple is the rule
`triple(s, p, o) :- graph()`, every rule with an empty body gets the body `graph()`, and a node
for a fact or an axiom has `graph()` as its predecessor. A fake fact then matches no rule.
-/

namespace LeanRDF.Cert

open Lean (Json)

def constant (t : Term) : Json := Json.mkObj [("constant", Json.str t.toNTriples)]

def varTerm (n : String) : Json := Json.mkObj [("variable", Json.str ("?" ++ n))]

def atomOf (symbol : String) (terms : Array Json) : Json :=
  Json.mkObj [("symbol", Json.str symbol), ("terms", Json.arr terms)]

/-- The atom every leaf of the exported graph hangs from. -/
def datalogAnchor : Json := atomOf "graph" #[]

def tripleAtom (t : Triple) : Json := atomOf "triple" #[constant t.s, constant t.p, constant t.o]

/-- The name of a comparison operator in a predicate. -/
def _root_.LeanRDF.CmpOp.datalogName : CmpOp → String
  | .lt => "lt" | .le => "le" | .eq => "eq" | .ne => "ne" | .ge => "ge" | .gt => "gt"

/-- The predicate of a guard kind. A guard with parameters gets one predicate per parameter:
`valueIn_integer`, `containsIllTyped_integer_decimal`, `valueCompare_lt`. -/
def _root_.LeanRDF.Guard.datalogSymbol : Guard → String
  | .containerMembership _ => "containerMembership"
  | .stringLiteral _ => "stringLiteral"
  | .langLiteral _ => "langLiteral"
  | .dirLangLiteral _ => "dirLangLiteral"
  | .illTypedString _ => "illTypedString"
  | .valueIn _ d => "valueIn_" ++ d.name
  | .containsIllTyped ds _ => "containsIllTyped_" ++ "_".intercalate (ds.map (·.name))
  | .valueCompare op _ _ => "valueCompare_" ++ op.datalogName

/-- The arguments of a guard, under a substitution of its variables by Datalog terms. -/
def _root_.LeanRDF.Guard.datalogArgs (f : String → Json) : Guard → Array Json
  | .containerMembership v | .stringLiteral v | .langLiteral v | .dirLangLiteral v
  | .illTypedString v | .valueIn v _ | .containsIllTyped _ v => #[f v]
  | .valueCompare _ a b =>
    let arg : GArg → Json := fun | .var n => f n | .lit l => constant (.lit l)
    #[arg a, arg b]

/-- The guard kinds of the base rule lists, with a variable name. -/
def _root_.LeanRDF.Guard.kinds : List Guard :=
  [.containerMembership "x", .stringLiteral "x", .langLiteral "x", .dirLangLiteral "x",
   .illTypedString "x"]

/-- The ground term of a pattern without variables. -/
def groundPat? : Pat → Option Term
  | .var _ => none
  | .const t => some t
  | .triple s p o => return .triple (← groundPat? s) (← groundPat? p) (← groundPat? o)

/-- The state of translating one rule: the triple-term patterns met so far, each with its
variable, in order. -/
abbrev Tr := StateM (List (Pat × String))

/-- A pattern position as a Datalog term. A triple-term pattern with variables becomes a fresh
variable, recorded with its pattern; the same pattern gets the same variable. -/
def patTerm : Pat → Tr Json
  | .var n => pure (varTerm n)
  | .const t => pure (constant t)
  | p@(.triple s q o) =>
    match groundPat? p with
    | some t => pure (constant t)
    | none => do
      let _ ← patTerm s
      let _ ← patTerm q
      let _ ← patTerm o
      let seen ← get
      match seen.lookup p with
      | some v => pure (varTerm v)
      | none =>
        let v := s!"_t{seen.length}"
        set (seen ++ [(p, v)])
        pure (varTerm v)

/-- The `tt` atom of a recorded triple-term pattern, over the terms of its components. -/
def ttAtom (p : Pat) (v : String) : Tr Json := do
  match p with
  | .triple s q o =>
    let ts ← patTerm s
    let tq ← patTerm q
    let to ← patTerm o
    pure (atomOf "tt" #[varTerm v, ts, tq, to])
  | _ => pure (atomOf "tt" #[varTerm v])

def tpatAtom (b : TPat) : Tr Json := do
  return atomOf "triple" #[← patTerm b.s, ← patTerm b.p, ← patTerm b.o]

/-- The triple-term patterns of a pattern with variables, innermost first, as `patTerm`
records them. -/
def triplePats : Pat → List Pat
  | .var _ | .const _ => []
  | p@(.triple s q o) =>
    match groundPat? p with
    | some _ => []
    | none => triplePats s ++ triplePats q ++ triplePats o ++ [p]

/-- The triple-term patterns of a rule body, in the order of their `tt` atoms. -/
def _root_.LeanRDF.Rule.datalogTriplePats (r : Rule) : List Pat :=
  (r.body.flatMap fun b => triplePats b.s ++ triplePats b.p ++ triplePats b.o).eraseDups

/-- The head has no triple-term pattern that the body lacks, so the rule can be exported. -/
def _root_.LeanRDF.Rule.datalogExportable (r : Rule) : Bool :=
  (triplePats r.head.s ++ triplePats r.head.p ++ triplePats r.head.o).all
    (r.datalogTriplePats.contains ·)

/-- A rule as a Datalog `InputRule`: body patterns, then `tt` atoms, then guard atoms; the
head's triple-term patterns reuse the body's variables. `none` when the head has a triple-term
pattern the body lacks. -/
@[no_expose] def ruleDatalog? (r : Rule) : Option Json :=
  if !r.datalogExportable then none else
  let (atoms, seen) := (r.body.mapM tpatAtom).run []
  let tts := (seen.mapM fun (p, v) => ttAtom p v).run' seen
  let head := (tpatAtom r.head).run' seen
  let guards := r.guards.map fun g => atomOf g.datalogSymbol (g.datalogArgs varTerm)
  let body := atoms ++ tts ++ guards
  let body := if body.isEmpty then [datalogAnchor] else body
  some (Json.mkObj [("head", head), ("body", Json.arr body.toArray)])

/-- The term and every term inside it. -/
def _root_.LeanRDF.Term.subterms : Term → List Term
  | t@(.triple s p o) => t :: (s.subterms ++ p.subterms ++ o.subterms)
  | t => [t]

/-- The guard fact of a guard under a substitution, when the guard holds. -/
def guardFactUnder? (g : Guard) (σ : Subst) : Option Json :=
  if g.check σ then some (atomOf g.datalogSymbol (g.datalogArgs (fun v => constant (σ v)))) else none

/-- The guard fact of a term, when the guard kind accepts it. -/
def guardFact? (g : Guard) (t : Term) : Option Json := guardFactUnder? g (fun _ => t)

/-- The substitutions of the variables `vs` by terms of `ts`. -/
def assignments (ts : List Term) : List String → List Subst
  | [] => [fun _ => .lit (.typed "" ⟨""⟩)]
  | v :: vs => (assignments ts vs).flatMap fun σ => ts.map fun t w => if w = v then t else σ w

/-- The guard facts of a guard kind over the terms `ts`: one per assignment of its variables
to terms that makes it hold. -/
def guardFacts (ts : List Term) (g : Guard) : List Json :=
  (assignments ts g.vars.eraseDups).filterMap (guardFactUnder? g)

/-- The `tt` fact of a triple term. -/
def ttFact? : Term → Option Json
  | c@(.triple s p o) => some (atomOf "tt" #[constant c, constant s, constant p, constant o])
  | _ => none

/-- The predecessors of a node: the premises, then the `tt` facts and the guard facts of the
rule instance, in the order of the rule's body. A fact or a rule with an empty body hangs from
`graph()`. When the premises do not match the rule, only the premises. -/
def predecessors (rules : List Rule) (byId : List (Nat × Triple)) (n : Node) : List Json :=
  let prem := n.premises.filterMap fun i => List.lookup i byId
  if n.rule == "fact" then [datalogAnchor] else
  match rules.find? (·.name == n.rule) with
  | none => prem.map tripleAtom
  | some r =>
    match matchBody [] r.body prem with
    | none => prem.map tripleAtom
    | some σ =>
      let tts := r.datalogTriplePats.filterMap fun p => ttFact? (p.apply σ.toSubst)
      let guards := r.guards.filterMap fun g => guardFactUnder? g σ.toSubst
      let all := prem.map tripleAtom ++ tts ++ guards
      if all.isEmpty then [datalogAnchor] else all

-- @tg: implements:: [[openspec:certificates#CertifyingDatalog export]]
/-- A certificate, its rules and its graph as a CertifyingDatalog `GraphProblemInput`. -/
@[no_expose] def toDatalog (rules : List Rule) (g : Graph) (c : Certificate) : Json :=
  let graphFacts := g.toList.map fun t =>
    Json.mkObj [("head", tripleAtom t), ("body", Json.arr #[datalogAnchor])]
  let terms := ((g.toList ++ c.nodes.map (·.conclusion)).flatMap fun t =>
    t.s.subterms ++ t.p.subterms ++ t.o.subterms).eraseDups
  -- the base guard kinds, and every other guard of the rules (value guards), once per kind
  let kinds := (Guard.kinds ++ rules.flatMap (·.guards)).eraseDups
  let facts := (terms.filterMap ttFact? ++ kinds.flatMap (guardFacts terms)).eraseDups
  let factRules := facts.map fun a => Json.mkObj [("head", a), ("body", Json.arr #[])]
  let byId := c.nodes.map fun n => (n.id, n.conclusion)
  let edges := c.nodes.map fun n =>
    Json.mkObj [("vertex", tripleAtom n.conclusion),
      ("predecessors", Json.arr (predecessors rules byId n).toArray)]
  let factEdges := facts.map fun a => Json.mkObj [("vertex", a), ("predecessors", Json.arr #[])]
  Json.mkObj [("graph", Json.mkObj [("edges", Json.arr (edges ++ factEdges).toArray)]),
    ("program", Json.arr ((rules.filterMap ruleDatalog?) ++ graphFacts ++ factRules).toArray)]

end LeanRDF.Cert
