import LeanRDFCheck.Cli

/-! `lake exe leanrdf-datalog --rules REGIME --data DATA --cert CERT [--axioms RULES.n3] [--out OUT.json]`:
export a query certificate, its regime's rules (followed by the domain rules of `--axioms`) and its data as a CertifyingDatalog `GraphProblemInput`
(`LeanRDF.Cert.toDatalog`), for the `datalog` CI job. A cross-check helper, not part of the
trusted tool: it checks nothing itself. Exit 0 when the export is written, 3 on an input error or
a certificate that cannot be exported (a clash certificate). -/

open LeanRDF LeanRDF.Check LeanRDF.Cert

def usage : String :=
  "usage: leanrdf-datalog --rules simple|rdf|rdfs|owl|el --data DATA --cert CERT.json [--axioms RULES.n3] [--out OUT.json]"

structure DArgs where
  regime : Regime := .rdfs
  data : Option System.FilePath := none
  cert : Option System.FilePath := none
  out : Option System.FilePath := none
  axioms : Option System.FilePath := none

def parse : DArgs → List String → Except String DArgs
  | a, [] => .ok a
  | a, "--rules" :: r :: rest =>
    match Regime.ofName? r with
    | some rg => parse { a with regime := rg } rest
    | none => .error s!"unknown regime {r}"
  | a, "--data" :: p :: rest => parse { a with data := some p } rest
  | a, "--cert" :: p :: rest => parse { a with cert := some p } rest
  | a, "--out" :: p :: rest => parse { a with out := some p } rest
  | a, "--axioms" :: p :: rest => parse { a with axioms := some p } rest
  | _, arg :: _ => .error s!"unexpected argument {arg}"

def run (args : List String) : ExceptT String IO Unit := do
  let a ← match parse {} args with
    | .ok a => pure a
    | .error e => throw s!"{e}\n{usage}"
  let some data := a.data | throw s!"missing --data\n{usage}"
  let some certPath := a.cert | throw s!"missing --cert\n{usage}"
  let g ← Cli.readGraph "data" data
  let src ← match ← (IO.FS.readFile certPath).toBaseIO with
    | .ok s => pure s
    | .error e => throw s!"cannot read certificate {certPath}: {e}"
  let c ← match Certificate.parse src with
    | .ok c => pure c
    | .error e => throw s!"certificate {certPath}: {e}"
  if c.clash.isSome then throw "not exportable: a clash certificate has no Datalog form"
  -- the rules the checker uses: under owl and el, with the list rules of the data, then the
  -- domain rules
  let R ← Cli.readAxiomsFor (a.regime.rulesFor g) a.axioms
  -- @tg: implements:: [[openspec:domain-rules#Datalog export of domain rules]]
  let j := (toDatalog (a.regime.rulesFor g ++ R) g c).pretty
  match a.out with
  | some out => IO.FS.writeFile out (j ++ "\n")
  | none => IO.println j

def main (args : List String) : IO UInt32 := do
  match ← (run args).run with
  | .ok () => return 0
  | .error e => IO.eprintln e; return 3
