import LeanRDFGate
import LeanRDFStatements.Cli
import GateTests
import Lean.Data.Json

/-! `lake test` for `leanrdf-gate`: the example of `examples/write-gate/` and the JSON verdicts,
run through the command line. The build-time scenarios are in `GateTests/`. -/

open LeanRDF Lean

def ex : System.FilePath := "../examples/write-gate"
def dataDir : System.FilePath := "GateTests/data"

def p (name : String) : String := (ex / name).toString

/-- The arguments of the admitted write, before any extra flag. -/
def adaArgs : List String :=
  ["admit", "--store", p "memory.jsonl", "--add", p "ada-add.nt", "--shapes", p "shapes.ttl",
   "--manifest", p "ada-manifest.json", "--tx", "9", "--first-eid", "40"]

def field (out : String) (k : String) : Option Json :=
  (Json.parse out).toOption.bind (·.getObjVal? k |>.toOption)

def expect (name : String) (ok : Bool) (out : String) : List String :=
  if ok then [] else [s!"{name}:\n{out}"]

-- @tg: verifies:: [[openspec:write-gate#Gate command line#JSON verdict for an admitted write]] {level: e2e}
def admittedJson : IO (List String) := do
  let (code, out) ← Gate.Cli.run (adaArgs ++ ["--json"])
  let theorems := ((field out "theorems").bind (·.getArr? |>.toOption)).map (·.toList) |>.getD []
  let records := ((field out "records").bind (·.getArr? |>.toOption)).map (·.size) |>.getD 0
  return expect "admitted JSON verdict" (code == 0 && field out "verdict" == some (.str "proven") &&
    field out "exit" == some (toJson 0) && field out "consistency" == some (.str "unknown") &&
    theorems.contains (.str "admit_conforms") && theorems.contains (.str "admit_derived") &&
    records == 4) out

-- @tg: verifies:: [[openspec:write-gate#Record emission#Emitted records are well-formed]] {level: e2e}
def emittedWellFormed : IO (List String) := do
  let tmp : System.FilePath := ".lake/gate-test-records.jsonl"
  let (code, out) ← Gate.Cli.run (adaArgs ++ ["--out", tmp.toString])
  if code != 0 then return [s!"emit records: exit {code}\n{out}"]
  let merged : System.FilePath := ".lake/gate-test-merged.jsonl"
  IO.FS.writeFile merged ((← IO.FS.readFile (ex / "memory.jsonl")) ++ (← IO.FS.readFile tmp))
  let (code, out) ← Statements.Cli.run ["check", merged.toString]
  return expect "emitted records pass leanrdf-sg check" (code == 0) out

-- @tg: verifies:: [[openspec:write-gate#Delta format#A derived triple that is not added is an input error]] {level: integration}
def derivedNotAdded : IO (List String) := do
  let (code, out) ← Gate.Cli.run ["admit", "--store", p "memory.jsonl", "--add", p "kid-add.nt",
    "--shapes", p "shapes.ttl", "--manifest", p "ada-manifest.json", "--tx", "9", "--first-eid", "40", "--json"]
  let reason := ((field out "reason").bind (·.getStr? |>.toOption)).getD ""
  return expect "a derived triple that is not added" (code == 3 &&
    field out "verdict" == some (.str "input-error") &&
    (reason.splitOn "<http://example.org/ada>").length > 1) out

-- @tg: verifies:: [[openspec:write-gate#Consistency policy#Require-model without a model]] {level: e2e}
def requireModel : IO (List String) := do
  let (code, out) ← Gate.Cli.run (adaArgs ++ ["--policy", "require-model", "--json"])
  let model := (field out "reasons").bind (·.getObjVal? "model" |>.toOption)
  let missing := expect "require-model without a model" (code == 1 && model == some (.str "no model")) out
  let (code, out) ← Gate.Cli.run (adaArgs ++ ["--policy", "require-model", "--model", p "ada-model.json", "--json"])
  let theorems := ((field out "theorems").bind (·.getArr? |>.toOption)).map (·.toList) |>.getD []
  return missing ++ expect "require-model with a model" (code == 0 &&
    field out "consistency" == some (.str "proven") && theorems.contains (.str "admit_consistent")) out

/-- The example's rejected writes and their exit codes. -/
def rejected : IO (List String) := do
  let base := ["admit", "--store", p "memory.jsonl", "--shapes", p "shapes.ttl", "--tx", "9",
    "--first-eid", "40"]
  let (k, kout) ← Gate.Cli.run (base ++ ["--add", p "kid-add.nt"])
  let (f, fout) ← Gate.Cli.run (base ++ ["--add", p "ada-add.nt", "--manifest", p "ada-manifest.json",
    "--remove", p "forged-remove.nt"])
  let (t, tout) ← Gate.Cli.run (base ++ ["--add", p "tom-add.nt", "--clash", p "tom-clash.json"])
  let (u, uout) ← Gate.Cli.run (base ++ ["--add", p "tom-add.nt", "--remove", p "tom-add.nt"])
  return expect "shape violation exits 1" (k == 1) kout ++
    expect "forged derivation exits 2" (f == 2) fout ++
    expect "inconsistent write exits 4" (t == 4) tout ++
    expect "a removal no record holds exits 3" (u == 3) uout

def main : IO UInt32 := do
  let fails := (← admittedJson) ++ (← emittedWellFormed) ++ (← derivedNotAdded) ++
    (← requireModel) ++ (← rejected)
  if fails.isEmpty then
    IO.println "leanrdf-gate tests: ok"
    return 0
  for f in fails do IO.eprintln f
  return 1
