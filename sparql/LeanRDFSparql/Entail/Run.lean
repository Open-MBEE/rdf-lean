import LeanRDFSparql.Entail.Complete
import LeanRDFCheck.Cli

/-!
# Running a query under a regime

`leanrdf-sparql query --regime simple|rdf|rdfs [--axioms RULES.n3]` runs the proven evaluator
over the closure of the query's default graph (`executeRegimeRows`) and reports, with `--json`,
the regime, the size of the closure, the theorem the rows stand for (`regimeRows_answer`) and
whether the answer is complete for the regime (`complete`): true when `VocabComplete` holds
(`vocabComplete?`), there are no domain rules, and the query reads only basic graph patterns of
the default graph whose terms are in the closure's vocabulary (no property path, no `GRAPH`).
Then `bgp_complete` applies to every basic graph pattern of the query, so `MINUS`,
`NOT EXISTS`, `OPTIONAL` and aggregates are computed on the regime's solutions. Otherwise the
answer is sound (`bgp_entailed`) and relative to the closure: an absent row is not a proof of
non-entailment.

Without `--regime` and `--axioms` the command is `LeanRDF.Sparql.runCommand`, unchanged.
-/

namespace LeanRDF.SparqlEntail

open LeanRDF.Sparql LeanRDF.Decide Model
open Lean (Json)

/-- The regime of a `--regime` value. -/
def parseRegime : String → Option CRegime
  | "simple" => some .simple
  | "rdf" => some .rdf
  | "rdfs" => some .rdfs
  | _ => none

/-- The closure, the regime graph and the rows of a query under a regime: the rows are
`executeRegimeRows` (`regimeRun_rows`), the regime graph is `regimeGraph`, computed once. -/
def regimeRun (r : CRegime) (R : List Rule) (D : Dataset) (sq : SQuery) (gs : List (IRI × Graph))
    (q : Query) : Array Triple × Array Triple × List Mapping :=
  let Dq := queryDataset D sq.dataset gs
  let g := Dq.defaultGraph
  let C := closure r R g
  let G := if basicData g then C.filter (fun t => decide t.Basic) else C
  (C, G, Eval.runQuery (withDefault G Dq) q)

theorem regimeRun_rows {r : CRegime} {R : List Rule} {D : Dataset} {sq : SQuery}
    {gs : List (IRI × Graph)} {q : Query} :
    (regimeRun r R D sq gs q).2.2 = executeRegimeRows r R D sq gs q := rfl

theorem regimeRun_graph {r : CRegime} {R : List Rule} {D : Dataset} {sq : SQuery}
    {gs : List (IRI × Graph)} {q : Query} :
    (regimeRun r R D sq gs q).2.1 = regimeGraph r R (queryDataset D sq.dataset gs).defaultGraph := rfl

/-! ## What the query reads -/

mutual
/-- The first reason an expression's `EXISTS` patterns fall outside `bgp_complete`, if any. -/
partial def exprOutside (V : Term → Bool) : Expr → Option String
  | .exists _ p => patternOutside V p
  | .and a b | .or a b | .cmp _ a b | .arith _ a b => (exprOutside V a).orElse fun _ => exprOutside V b
  | .not a | .neg a => exprOutside V a
  | .ite c a b => ((exprOutside V c).orElse fun _ => exprOutside V a).orElse fun _ => exprOutside V b
  | .coalesce args | .call _ args => args.findSome? (exprOutside V)
  | .inList a l _ => (exprOutside V a).orElse fun _ => l.findSome? (exprOutside V)
  | .var _ | .term _ | .bound _ => none

/-- The first reason a pattern falls outside `bgp_complete`, if any: a property path, a `GRAPH`
pattern, or a term of a triple pattern outside the vocabulary `V`. -/
partial def patternOutside (V : Term → Bool) : Pattern → Option String
  | .bgp tps => tps.findSome? fun tp =>
    [tp.s, tp.p, tp.o].findSome? fun
      | .term t => if V t then none else some s!"the query term {t.toNTriples} is not in the vocabulary of the closure"
      | .var _ => none
  | .join a b | .union a b | .minus a b => (patternOutside V a).orElse fun _ => patternOutside V b
  | .leftJoin a b e =>
    ((patternOutside V a).orElse fun _ => patternOutside V b).orElse fun _ => exprOutside V e
  | .filter e a => (exprOutside V e).orElse fun _ => patternOutside V a
  | .extend a _ e => (patternOutside V a).orElse fun _ => exprOutside V e
  | .graph _ _ => some "a GRAPH pattern reads a named graph, which is not saturated"
  | .table _ => none
  | .path _ _ _ => some "a property path is outside the entailment regimes"
  | .group keys aggs a =>
    ((patternOutside V a).orElse fun _ => keys.findSome? (exprOutside V ·.1)).orElse fun _ =>
      aggs.findSome? fun
        | (_, .mk _ _ (some e) _) => exprOutside V e
        | _ => none
  | .subquery _ _ ob _ _ a => (patternOutside V a).orElse fun _ => ob.findSome? (exprOutside V ·.1)
end

-- @tg: implements:: [[openspec:sparql-entailment#Domain rules in a regime query]]
/-- Whether the answer is complete for the regime, and the reason when it is not. Under the
simple regime without domain rules the answer is plain matching, which is the simple regime. -/
def completeness (r : CRegime) (R : List Rule) (g : Graph) (C G : Array Triple) (q : Query) :
    Bool × Option String :=
  if r = .simple ∧ R.isEmpty then (true, none)
  else if !R.isEmpty then
    (false, some "there is no completeness theorem under domain rules; the answer is relative to the closure")
  else
    let V : Std.HashSet Term := Std.HashSet.ofList (G.toList.flatMap fun t => [t.s, t.p, t.o])
    match patternOutside V.contains q.pattern with
    | some e => (false, some e)
    | none =>
      match vocabFailure r g C with
      | some e => (false, some s!"outside the fragment: {e}")
      | none => (true, none)

/-! ## The command line -/

/-- The JSON verdict of an answer under a regime: `Answer.toVerdict` with the regime, the closure
size, the theorem its rows stand for, whether it is complete (and the completeness theorem, or
why not), and the domain rules. -/
def regimeVerdict (a : Answer) (r : CRegime) (R : List Rule) (axioms : Bool) (closureTriples : Nat)
    (complete : Bool × Option String) : Json :=
  let base := match a.toVerdict with
    | .obj kvs => kvs.toList.filter fun (kv : String × Json) => kv.1 != "theorem"
    | _ => []
  let thm := if r = .simple ∧ R.isEmpty then "executeRows_answer" else "regimeRows_answer"
  let compl : List (String × Json) :=
    [("complete", Json.bool complete.1)] ++
    (if complete.1 && r != .simple then [("completeness", Json.str "bgp_complete")] else []) ++
    (match complete.2 with | some e => [("incomplete", Json.str e)] | none => [])
  let ax : List (String × Json) :=
    if axioms then [("axioms", Json.mkObj [
      ("rules", Json.arr ((R.map (·.name)).toArray.map Json.str)),
      ("count", Lean.toJson R.length), ("digest", Json.str (LeanRDF.axiomsDigest R)),
      ("trust", Json.str Check.axiomsTrust)])] else []
  let front := base.filter fun kv => kv.1 == "verdict" || kv.1 == "exit"
  let rest := base.filter fun kv => kv.1 != "verdict" && kv.1 != "exit"
  Json.mkObj (front ++ [("theorem", Json.str thm), ("regime", Json.str r.name),
    ("closureTriples", Lean.toJson closureTriples)] ++ compl ++ ax ++ rest)

-- @tg: implements:: [[openspec:sparql-entailment#Regime command line]]
/-- `leanrdf-sparql query --location FILE --query Q [--results-format F] [--regime simple|rdf|rdfs]
[--axioms RULES.n3] [--json]`. Without `--regime` and `--axioms`, `LeanRDF.Sparql.runCommand`. -/
def runCommand (args : List String) : IO (UInt32 × String) := do
  if !(args.contains "--regime" || args.contains "--axioms") then
    return ← LeanRDF.Sparql.runCommand args
  let json := args.contains "--json"
  let args := args.filter (· != "--json")
  let usage := "usage: leanrdf-sparql query --location FILE --query Q [--results-format json|xml|csv|tsv|ntriples] [--regime simple|rdf|rdfs] [--axioms RULES.n3] [--json]"
  let fail (e : String) : UInt32 × String :=
    let reason := if e.startsWith "error: " then (e.drop 7).toString else e
    (3, if json then (Json.mkObj [("verdict", Json.str "input-error"),
          ("exit", Lean.toJson (3 : Nat)), ("reason", Json.str reason)]).compress
        else e)
  let rec opts (l : List String) (acc : List (String × String)) : Option (List (String × String)) :=
    match l with
    | [] => some acc
    | k :: v :: rest => if k.startsWith "--" then opts rest ((k.drop 2 |>.toString, v) :: acc) else none
    | _ => none
  match args with
  | "query" :: rest =>
    let some o := opts rest [] | return fail usage
    let some loc := o.lookup "location" | return fail "missing --location"
    let some qtext := o.lookup "query" | return fail "missing --query"
    let fmt := (o.lookup "results-format").getD "json"
    let some r := parseRegime ((o.lookup "regime").getD "simple")
      | return fail "--regime must be simple, rdf or rdfs"
    let axPath := o.lookup "axioms"
    let R ← match ← (Check.Cli.readAxiomsFor (rulesOf r) (axPath.map System.FilePath.mk)).run with
      | .ok R => pure R
      | .error e => return fail s!"error: {e}"
    if !RulesOK (rulesUnder r R) then
      return fail "error: the domain rules cannot be saturated: a head term is not bound by the body, or a name repeats"
    let D ← match ← loadDataset loc with
      | .ok d => pure d
      | .error e => return fail s!"error: {e}"
    let sq ← match parseQuery qtext ("file://" ++ loc) with
      | .ok q => pure q
      | .error e => return fail s!"error: query {e}"
    let q ← match sq.toAlgebra with
      | .ok q => pure q
      | .error e => return fail s!"error: {e}"
    let gs ← match ← loadGraphs (storeLoader D) sq.dataset with
      | .ok gs => pure gs
      | .error e => return fail s!"error: {e}"
    let Dq := queryDataset D sq.dataset gs
    let (C, G, rows) := regimeRun r R D sq gs q
    let ans := answerOf (withDefault G Dq) sq rows
    if json then
      let compl := completeness r R Dq.defaultGraph C G q
      return (0, (regimeVerdict ans r R axPath.isSome G.size compl).compress)
    let out := match ans, fmt with
      | .graph _, _ => ans.toNTriples
      | _, "xml" => ans.toXml
      | _, "csv" => ans.toCsv
      | _, "tsv" => ans.toTsv
      | _, _ => ans.toJson
    return (0, out)
  | _ => return fail usage

end LeanRDF.SparqlEntail
