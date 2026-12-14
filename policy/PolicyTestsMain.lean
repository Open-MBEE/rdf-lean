import LeanRDFPolicy
import PolicyTests
import Lean.Data.Json

/-! `lake test` for `leanrdf-policy`: the command-line scenarios, run on the example of
`examples/policy-guard/` and on variants written to `.lake/`. The build-time scenarios are in
`PolicyTests/`. -/

open LeanRDF Lean

def ex : System.FilePath := "../examples/policy-guard"

def p (name : String) : String := (ex / name).toString

def field (out : String) (k : String) : Option Json :=
  (Json.parse out).toOption.bind (·.getObjVal? k |>.toOption)

def has (s t : String) : Bool := (s.splitOn t).length > 1

def expect (name : String) (ok : Bool) (out : String) : List String :=
  if ok then [] else [s!"{name}:\n{out}"]

/-- Write a scratch file under `.lake/`. -/
def scratch (name : String) (text : String) : IO System.FilePath := do
  IO.FS.createDirAll ".lake/policy-tests"
  let f : System.FilePath := ".lake/policy-tests" / name
  IO.FS.writeFile f text
  return f

def request (agent action target purpose : String) : List String :=
  ["--agent", agent, "--action", action, "--target", target, "--purpose", purpose]

def adaSpec : List String := request "ex:ada" "ex:read" "ex:spec42" "ex:review"

def prefixes : String :=
  "@prefix pol: <https://volland.github.io/rdf-lean/ns/policy#> .\n@prefix ex: <http://example.org/> .\n"

-- @tg: verifies:: [[openspec:policy-decisions#Well-formed policies#A rule with two targets is rejected]] {level: e2e}
def twoTargets : IO (List String) := do
  let f ← scratch "two-targets.ttl" (prefixes ++
    "ex:p1 a pol:Permission ; pol:assignee ex:Staff ; pol:action ex:Read ;\n" ++
    "  pol:target ex:DesignDoc, ex:Payroll ; pol:purpose pol:AnyPurpose .\n")
  let (code, out) ← Policy.Cli.run (["decide", "--policies", f.toString, "--data", p "data.nt"] ++ adaSpec)
  return expect "a rule with two targets" (code == 3 && has out "MaxCountConstraintComponent" &&
    has out "<http://example.org/p1>") out

-- @tg: verifies:: [[openspec:policy-decisions#Well-formed value classes#An unknown operator is rejected]] {level: e2e}
def unknownOperator : IO (List String) := do
  let f ← scratch "unknown-operator.ttl" (prefixes ++
    "ex:Cleared pol:onProperty ex:clearance ; pol:operator ex:about ; pol:value 3 .\n")
  let (code, out) ← Policy.Cli.run (["decide", "--policies", f.toString, "--data", p "data.nt", "--json"] ++ adaSpec)
  return expect "an unknown operator" (code == 3 && has out "InConstraintComponent" &&
    has out "<http://example.org/Cleared>" && field out "verdict" == some (.str "input-error")) out

/-- A value class whose constant has no value is an input error. -/
def valuelessConstant : IO (List String) := do
  let f ← scratch "valueless.ttl" (prefixes ++
    "ex:Cleared pol:onProperty ex:clearance ; pol:operator pol:ge ; pol:value \"three\"^^<http://www.w3.org/2001/XMLSchema#integer> .\n")
  let (code, out) ← Policy.Cli.run (["decide", "--policies", f.toString, "--data", p "data.nt"] ++ adaSpec)
  return expect "a constant without a value" (code == 3 && has out "no value in a recognized datatype") out

-- @tg: verifies:: [[openspec:policy-decisions#Requests and decision graphs#Data cannot grant]] {level: e2e}
def dataCannotGrant : IO (List String) := do
  let f ← scratch "granting-data.nt" ((← IO.FS.readFile (ex / "data.nt")) ++
    "<http://example.org/mine> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <https://volland.github.io/rdf-lean/ns/policy#Permission> .\n")
  let (code, out) ← Policy.Cli.run (["decide", "--policies", p "policies.ttl", "--data", f.toString] ++ adaSpec)
  return expect "data that grants" (code == 3 && has out "<http://example.org/mine>" &&
    has out "policy vocabulary") out

-- @tg: verifies:: [[openspec:policy-decisions#Policy command line#JSON decision for a deny]] {level: e2e}
def denyJson : IO (List String) := do
  let (code, out) ← Policy.Cli.run (["decide", "--policies", p "policies.ttl", "--data", p "data.nt",
    "--deny", p "payroll-deny.json", "--json"] ++ request "ex:ada" "ex:read" "ex:payroll" "ex:review")
  return expect "JSON decision for a deny" (code == 5 && field out "decision" == some (.str "deny") &&
    field out "verdict" == some (.str "refuted") && field out "exit" == some (toJson 5) &&
    field out "theorem" == some (.str "decide_deny_sound")) out

/-- The recorded permit evidence gives PERMIT (exit 0); without the countermodel, NOT DECIDED
(exit 1); with data the envelope was not written for, the certificate is rejected (exit 2). -/
def permitAndEnvelope : IO (List String) := do
  let base := ["decide", "--policies", p "policies.ttl", "--permit", p "spec42-permit.json", "--json"] ++ adaSpec
  let (c1, o1) ← Policy.Cli.run (base ++ ["--data", p "data.nt", "--absence", p "spec42-absence.json"])
  let (c2, o2) ← Policy.Cli.run (base ++ ["--data", p "data.nt"])
  let other ← scratch "other-data.nt" ((← IO.FS.readFile (ex / "data.nt")) ++
    "<http://example.org/eve> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/Staff> .\n")
  let (c3, o3) ← Policy.Cli.run (base ++ ["--data", other.toString])
  let reasons := ((field o3 "reasons").bind (·.getArr? |>.toOption)).map (·.toList) |>.getD []
  return expect "permit" (c1 == 0 && field o1 "theorem" == some (.str "decide_permit_sound")) o1 ++
    expect "no countermodel" (c2 == 1 && field o2 "verdict" == some (.str "unknown")) o2 ++
    expect "an envelope for other data" (c3 == 2 && field o3 "verdict" == some (.str "rejected") &&
      reasons.any fun r => has (r.getStr?.toOption.getD "") "graph digest mismatch") o3

-- @tg: verifies:: [[openspec:policy-decisions#Finder commands#Patterns for finders]] {level: e2e}
def patternsForFinders : IO (List String) := do
  let (code, out) ← Policy.Cli.run (["patterns"] ++ adaSpec)
  match out.splitOn "# prohibition pattern\n" with
  | [perm, prohib] =>
    let lines (s : String) := (s.splitOn "\n").filter fun l => l.endsWith " ."
    return expect "patterns for finders" (code == 0 && (lines perm).length == 9 &&
      (lines prohib).length == 9 && has perm "policy#Permission" && has prohib "policy#Prohibition") out
  | _ => return [s!"patterns for finders: {out}"]

-- @tg: verifies:: [[openspec:policy-decisions#Finder commands#Decision graph for finders]] {level: e2e}
def graphForFinders : IO (List String) := do
  IO.FS.createDirAll ".lake/policy-tests"
  let req := request "ex:bob" "ex:read" "ex:q3" "<http://example.org/audit>"
  let g : System.FilePath := ".lake/policy-tests/graph.nt"
  let (c1, o1) ← Policy.Cli.run (["graph", "--policies", p "policies.ttl", "--data", p "data.nt",
    "--out", g.toString] ++ req)
  let (c2, o2) ← Policy.Cli.run (["patterns", "--out", ".lake/policy-tests"] ++ req)
  let text ← IO.FS.readFile g
  let cert : System.FilePath := ".lake/policy-tests/bob-permit.json"
  let (c3, o3) ← Decide.Cli.run ["--data", g.toString, "--query", ".lake/policy-tests/permission.nt",
    "--evidence", cert.toString]
  let (c4, o4) ← Policy.Cli.run (["decide", "--policies", p "policies.ttl", "--data", p "data.nt",
    "--permit", cert.toString, "--json"] ++ req)
  let ev := (field o4 "evidence").bind (·.getObjVal? "permit" |>.toOption)
  return expect "graph" (c1 == 0 && c2 == 0 &&
      has text "<http://example.org/audit> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <https://volland.github.io/rdf-lean/ns/policy#AnyPurpose> ." &&
      has text "<http://example.org/bob> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/Cleared> .")
      s!"{o1}\n{o2}\n{text}" ++
    expect "a certificate over the graph" (c3 == 0 && c4 == 1 &&
      (ev.bind (·.getStr? |>.toOption)).any (·.startsWith "accepted")) s!"{o3}\n{o4}"

-- @tg: verifies:: [[openspec:policy-decisions#ODRL mapping#The mapping table is published]] {level: integration}
def mappingTable : IO (List String) := do
  let doc ← IO.FS.readFile "../site/content/docs/policy.md"
  let rows := (doc.splitOn "\n").filter (·.startsWith "| `")
  let missing := Policy.odrlMapping.filter fun (pol, odrl) =>
    !rows.any fun r => has r s!"`{pol}`" && has r s!"`{odrl}"
  let notListed := Policy.odrlNotCovered.filter fun f => !has doc.toLower f
  return expect "the ODRL mapping table" (missing.isEmpty && notListed.isEmpty)
    s!"missing rows {missing}, features not listed {notListed}"

/-- Usage errors are input errors. -/
def usageErrors : IO (List String) := do
  let (c1, _) ← Policy.Cli.run ["frobnicate"]
  let (c2, o2) ← Policy.Cli.run (["patterns", "--json"] ++ request "zz:ada" "ex:read" "ex:spec42" "ex:review")
  return expect "usage errors" (c1 == 3 && c2 == 3 && has o2 "unknown prefix zz") o2

def nda (name : String) : String := ("../examples/domain-rules" / name : System.FilePath).toString

-- @tg: verifies:: [[openspec:domain-rules#Policy decisions under domain rules#A domain rule grants a permission]] {level: e2e}
-- @tg: verifies:: [[openspec:domain-rules#Policy decisions under domain rules#Evidence under domain rules needs them]] {level: e2e}
/-- Alice is an NDA holder by the domain rule `nda-holder`: under `--axioms` her read of
`ex:spec42` is PERMIT, by `decide_permit_sound_under`, and the decision lists the rules. Without
`--axioms` the same evidence is rejected. -/
def axiomsPermit : IO (List String) := do
  let base := ["decide", "--policies", nda "policies.ttl", "--data", nda "data.nt",
    "--permit", nda "alice-permit.json", "--absence", nda "alice-absence.json", "--json"] ++
    request "ex:alice" "ex:read" "ex:spec42" "ex:review"
  let (c1, o1) ← Policy.Cli.run (base ++ ["--axioms", nda "rules.n3"])
  let (c2, o2) ← Policy.Cli.run base
  let (c3, o3) ← Policy.Cli.run (base ++ ["--axioms", nda "rules-any-nda.n3"])
  let ok := c1 == 0 && field o1 "theorem" == some (.str "decide_permit_sound_under") &&
    ((field o1 "axioms").bind (·.getObjVal? "count" |>.toOption)) == some (toJson 2) &&
    c2 == 2 && field o2 "decision" == some (.str "notDecided") && c3 == 2
  return expect "permit under axioms" ok s!"{o1}\n{o2}\n{o3}"

def main : IO UInt32 := do
  let fails := (← twoTargets) ++ (← unknownOperator) ++ (← valuelessConstant) ++
    (← dataCannotGrant) ++ (← denyJson) ++ (← permitAndEnvelope) ++ (← patternsForFinders) ++
    (← graphForFinders) ++ (← mappingTable) ++ (← usageErrors) ++ (← axiomsPermit)
  for f in fails do IO.eprintln s!"FAIL {f}"
  IO.println (if fails.isEmpty then "leanrdf-policy tests: ok" else s!"leanrdf-policy tests: {fails.length} failure(s)")
  return if fails.isEmpty then 0 else 1
