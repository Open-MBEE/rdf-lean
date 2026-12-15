import LeanRDFCheck
import CheckTests
import Lean.Data.Json

/-! `lake test` for `leanrdf-check`: the recorded certificate corpus and the JSON verdicts, run
through the command line. The build-time scenarios are in `CheckTests/`. -/

open LeanRDF LeanRDF.Check Lean

def dataDir : System.FilePath := "CheckTests/data"

-- @tg: implements:: [[openspec:certificate-check#Certificate corpus]]
-- @tg: verifies:: [[openspec:certificate-check#Certificate corpus#The corpus passes]] {level: integration}
-- @tg: verifies:: [[openspec:certificate-check#Recognized datatypes option#Without the option nothing changes]] {level: integration}
/-- Run every corpus line; return the failures and the count per regime. The lines recorded
before `--datatypes` have five columns and run without it, so their verdicts and exit codes are
those of the checker before the option; a sixth column gives `--datatypes`. -/
def runCorpus : IO (List String × List (String × Nat)) := do
  let lines := (← IO.FS.readFile (dataDir / "corpus.tsv")).splitOn "\n"
    |>.filter (fun l => !l.isEmpty && !l.startsWith "#")
  let mut fails := []
  let mut counts : List (String × Nat) := []
  for l in lines do
    let cols := l.splitOn "\t"
    match cols.take 5, cols.drop 5 with
    | [r, d, q, c, e], extra =>
      -- `-` as the query: a clash certificate, checked without --query
      let query := if q == "-" then [] else ["--query", (dataDir / q).toString]
      let dts := match extra with
        | [ds] => ["--datatypes", ds]
        | _ => []
      let (code, out) ← Cli.run (["--rules", r, "--data", (dataDir / d).toString] ++ query ++
        ["--cert", (dataDir / c).toString] ++ dts)
      if code.toNat.repr != e then fails := fails ++ [s!"{l}: exit {code}\n{out}"]
      counts := match counts.find? (·.1 == r) with
        | some _ => counts.map fun (k, n) => if k == r then (k, n + 1) else (k, n)
        | none => counts ++ [(r, 1)]
    | _, _ => fails := fails ++ [s!"bad corpus line: {l}"]
  return (fails, counts)

def jsonField (out : String) (k : String) : Option Json :=
  (Json.parse out).toOption.bind (·.getObjVal? k |>.toOption)

-- @tg: verifies:: [[openspec:certificate-check#Certificate check command#A demo certificate is accepted]] {level: e2e}
-- @tg: verifies:: [[openspec:certificate-check#JSON verdict#A proven verdict as JSON]] {level: integration}
def provenJson : IO (List String) := do
  let (code, out) ← Cli.run ["--data", (dataDir / "pets.nt").toString, "--query",
    (dataDir / "query-mammal-owner.nt").toString, "--cert", (dataDir / "pets-mammal-owner.json").toString, "--json"]
  let ok := code == 0 && jsonField out "verdict" == some (.str "proven") &&
    jsonField out "theorem" == some (.str "checkQuery_sound") && jsonField out "regime" == some (.str "rdfs") &&
    (jsonField out "mapping").bind (·.getObjVal? "_:pet" |>.toOption) == some (.str "<http://example.org/tom>") &&
    (jsonField out "mapping").bind (·.getObjVal? "_:owner" |>.toOption) == some (.str "<http://example.org/bob>")
  return if ok then [] else [s!"proven JSON verdict: {out}"]

-- @tg: verifies:: [[openspec:certificate-check#Certificate check command#A tampered certificate is rejected]] {level: e2e}
-- @tg: verifies:: [[openspec:certificate-check#JSON verdict#A rejected verdict as JSON]] {level: integration}
def rejectedJson : IO (List String) := do
  let (code, out) ← Cli.run ["--data", (dataDir / "pets.nt").toString, "--query",
    (dataDir / "query-mammal-owner.nt").toString, "--cert",
    (dataDir / "pets-mammal-owner-swapped.json").toString, "--json"]
  let reason := (jsonField out "reason").bind (·.getStr? |>.toOption)
  let ok := code == 2 && jsonField out "verdict" == some (.str "rejected") &&
    jsonField out "exit" == some (toJson 2) && reason.any (!·.isEmpty)
  return if ok then [] else [s!"rejected JSON verdict: {out}"]

-- @tg: verifies:: [[openspec:certificate-check#Certificate check command#Bad input exits 3]] {level: integration}
def badInput : IO (List String) := do
  let mut fails := []
  for args in [["--rules", "owl2", "--data", "x", "--query", "y", "--cert", "z"],
               ["--data", (dataDir / "simple.nt").toString, "--query", (dataDir / "simple-query.nt").toString],
               ["--data", (dataDir / "simple.nt").toString, "--query", (dataDir / "simple-query.nt").toString,
                "--cert", (dataDir / "bad-version.json").toString, "--json"]] do
    let (code, out) ← Cli.run args
    if code != 3 then fails := fails ++ [s!"{args}: exit {code}\n{out}"]
  return fails

private def args (data cert : String) (extra : List String := []) : List String :=
  ["--data", (dataDir / data).toString, "--query", (dataDir / "query-mammal-owner.nt").toString,
   "--cert", (dataDir / cert).toString, "--json"] ++ extra

private def envelopeGraph (cert : String) : IO (Option Json) := do
  let j := (Json.parse (← IO.FS.readFile (dataDir / cert))).toOption
  return j.bind fun j => (j.getObjVal? "envelope" >>= (·.getObjVal? "graph")).toOption

-- @tg: verifies:: [[openspec:certificate-check#Envelope verification#A bound certificate is accepted]] {level: e2e}
def boundAccepted : IO (List String) := do
  let (code, out) ← Cli.run (args "pets-bnode-relabeled.nt" "pets-bnode-mammal-owner.json")
  let ok := code == 0 && jsonField out "bound" == some (.bool true) &&
    jsonField out "graph" == (← envelopeGraph "pets-bnode-mammal-owner.json") &&
    (jsonField out "graph").isSome
  return if ok then [] else [s!"bound certificate on relabeled data: {out}"]

-- @tg: verifies:: [[openspec:certificate-check#Envelope verification#A certificate checked against other data is rejected]] {level: e2e}
def otherDataRejected : IO (List String) := do
  let (code, out) ← Cli.run (args "pets-extended.nt" "pets-mammal-owner.json")
  let (code1, _) ← Cli.run (args "pets-extended.nt" "pets-mammal-owner-v1.json")
  let ok := code == 2 && code1 == 0 &&
    jsonField out "reason" == some (.str "envelope: graph digest mismatch")
  return if ok then [] else [s!"bound certificate on extended data: {out}"]

-- @tg: verifies:: [[openspec:certificate-check#Envelope verification#Version 1 is upgraded]] {level: e2e}
def upgraded : IO (List String) := do
  let out2 : System.FilePath := ".lake/upgraded.json"
  IO.FS.createDirAll ".lake"
  let (code, out) ← Cli.run (args "pets.nt" "pets-mammal-owner-v1.json" ["--emit-envelope", out2.toString])
  let (code2, again) ← Cli.run ["--data", (dataDir / "pets.nt").toString, "--query",
    (dataDir / "query-mammal-owner.nt").toString, "--cert", out2.toString, "--json"]
  let v2 := (Json.parse (← IO.FS.readFile out2)).toOption.bind (·.getObjVal? "version" |>.toOption)
  let ok := code == 0 && jsonField out "bound" == some (.bool false) && code2 == 0 &&
    jsonField again "bound" == some (.bool true) && v2 == some (toJson 2)
  return if ok then [] else [s!"version-1 upgrade: {out}\n{again}"]

private def clashArgs (data cert : String) (rules : String := "owl") : List String :=
  ["--rules", rules, "--data", (dataDir / data).toString, "--cert", (dataDir / cert).toString, "--json"]

-- @tg: verifies:: [[openspec:certificate-check#Clash certificate checking#A clash certificate is verified]] {level: e2e}
-- @tg: verifies:: [[openspec:certificate-check#Clash certificate checking#JSON verdict for a clash]] {level: e2e}
def clashVerified : IO (List String) := do
  let (code, out) ← Cli.run (clashArgs "cats.nt" "cats-clash.json")
  let ok := code == 4 && jsonField out "verdict" == some (.str "inconsistent") &&
    jsonField out "exit" == some (toJson 4) && jsonField out "theorem" == some (.str "checkClash_sound_owlFor") &&
    jsonField out "clash" == some (.str "cax-dw")
  let (code2, text) ← Cli.run ["--rules", "owl", "--data", (dataDir / "cats.nt").toString,
    "--cert", (dataDir / "cats-clash.json").toString]
  let ok := ok && code2 == 4 && (text.splitOn "INCONSISTENT").length > 1
  -- a clash certificate given with --query is an input error
  let (code3, _) ← Cli.run ["--rules", "owl", "--data", (dataDir / "cats.nt").toString, "--query",
    (dataDir / "query-mammal-owner.nt").toString, "--cert", (dataDir / "cats-clash.json").toString]
  return if ok && code3 == 3 then [] else [s!"clash certificate: {out}\n{text}\nwith --query: exit {code3}"]

-- @tg: verifies:: [[openspec:certificate-check#Clash certificate checking#A tampered clash certificate is rejected]] {level: e2e}
def clashTampered : IO (List String) := do
  let (code, out) ← Cli.run (clashArgs "cats.nt" "cats-clash-reordered.json")
  let ok := code == 2 && jsonField out "verdict" == some (.str "rejected")
  return if ok then [] else [s!"tampered clash certificate: {out}"]

-- @tg: verifies:: [[openspec:certificate-check#Clash certificate checking#A list clash is verified]] {level: e2e}
def listClashVerified : IO (List String) := do
  let (code, out) ← Cli.run (clashArgs "adp.nt" "adp-clash.json")
  let ok := code == 4 && jsonField out "theorem" == some (.str "checkClash_sound_owlFor") &&
    jsonField out "clash" == some (.str "prp-adp-2-1-2")
  return if ok then [] else [s!"list clash certificate: {out}"]

private def owlArgs (data query cert : String) (extra : List String := []) : List String :=
  ["--rules", "owl", "--data", (dataDir / data).toString, "--query", (dataDir / query).toString,
   "--cert", cert, "--json"] ++ extra

-- @tg: verifies:: [[openspec:certificate-check#Envelope verification#A 0.7.0 OWL certificate is re-bound]] {level: e2e}
/-- The 0.7.0 certificate is rejected on its rules digest; without its envelope (version 1) its
nodes are accepted, and `--emit-envelope` writes a certificate that passes. -/
def rebound070 : IO (List String) := do
  let (code, out) ← Cli.run (owlArgs "owl.nt" "owl-query.nt" (dataDir / "owl-v070.json").toString)
  IO.FS.createDirAll ".lake"
  let v1 : System.FilePath := ".lake/owl-v070-nodes.json"
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile (dataDir / "owl-v070.json")))
  let nodes := match j with
    | .obj kvs => Json.obj ((kvs.erase "envelope").insert "version" (toJson 1))
    | other => other
  IO.FS.writeFile v1 nodes.compress
  let out2 : System.FilePath := ".lake/owl-rebound.json"
  let (code1, out1) ← Cli.run (owlArgs "owl.nt" "owl-query.nt" v1.toString ["--emit-envelope", out2.toString])
  let (code2, again) ← Cli.run (owlArgs "owl.nt" "owl-query.nt" out2.toString)
  let ok := code == 2 && jsonField out "reason" == some (.str "envelope: rules digest mismatch") &&
    code1 == 0 && code2 == 0 && jsonField again "bound" == some (.bool true)
  return if ok then [] else [s!"0.7.0 re-binding: {out}\n{out1}\n{again}"]

private def rulesDigestOf (path : System.FilePath) : IO (Option Json) := do
  let j := (Json.parse (← IO.FS.readFile path)).toOption
  return j.bind fun j => (j.getObjVal? "envelope" >>= (·.getObjVal? "rules") >>= (·.getObjVal? "digest")).toOption

-- @tg: verifies:: [[openspec:certificate-check#Rules digest of a rule system#The OWL digest is the same for every graph]] {level: e2e}
/-- Certificates under `owl` for a graph without lists and for a graph with a list of three get
the same `rules.digest`, `Regime.digest .owl`. -/
def sameOwlDigest : IO (List String) := do
  IO.FS.createDirAll ".lake"
  let a : System.FilePath := ".lake/owl-plain.json"
  let b : System.FilePath := ".lake/owl-union.json"
  let (c1, _) ← Cli.run (owlArgs "owl.nt" "owl-query.nt" (dataDir / "owl.json").toString ["--emit-envelope", a.toString])
  let (c2, _) ← Cli.run (owlArgs "union.nt" "union-query.nt" (dataDir / "union.json").toString ["--emit-envelope", b.toString])
  let da ← rulesDigestOf a
  let db ← rulesDigestOf b
  let ok := c1 == 0 && c2 == 0 && da.isSome && da == db && da == some (.str Regime.owl.digest)
  return if ok then [] else [s!"owl digests: {da.map (·.compress)} {db.map (·.compress)}"]

-- @tg: verifies:: [[openspec:owl-rl#List rule expansion#Over the cap]] {level: e2e}
/-- A list over the pair cap is reported in the text and the JSON verdicts. -/
def skippedReported : IO (List String) := do
  let ns := (List.range 20).map fun i => s!"<http://example.org/n{i}>"
  let first := "<http://www.w3.org/1999/02/22-rdf-syntax-ns#first>"
  let rest := "<http://www.w3.org/1999/02/22-rdf-syntax-ns#rest>"
  let nil := "<http://www.w3.org/1999/02/22-rdf-syntax-ns#nil>"
  let body := String.join <| (List.range 20).map fun i =>
    s!"{ns[i]!} {first} <http://example.org/m{i}> .\n{ns[i]!} {rest} {(ns[i+1]?).getD nil} .\n"
  let data ← (do
    IO.FS.createDirAll ".lake"
    let p : System.FilePath := ".lake/diff20.nt"
    IO.FS.writeFile p ("<http://example.org/x> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> " ++
      "<http://www.w3.org/2002/07/owl#AllDifferent> .\n<http://example.org/x> " ++
      "<http://www.w3.org/2002/07/owl#members> <http://example.org/n0> .\n" ++ body)
    pure p)
  let args := ["--rules", "owl", "--data", data.toString, "--query", (dataDir / "owl-query.nt").toString,
    "--cert", (dataDir / "owl.json").toString]
  let (_, text) ← Cli.run args
  let (_, out) ← Cli.run (args ++ ["--json"])
  let msg := "skipped list lengths: 20 (over max-pair-list-length 16)"
  let ok := (text.splitOn s!"List rules: {msg}").length > 1 && jsonField out "skipped" == some (.str msg)
  return if ok then [] else [s!"skipped lengths: {text}\n{out}"]

private def cmArgs (cm : String) (rules : String := "rdfs") : List String :=
  ["--rules", rules, "--data", (dataDir / "pets.nt").toString, "--query",
   (dataDir / "query-tom-dog.nt").toString, "--countermodel", (dataDir / cm).toString, "--json"]

-- @tg: verifies:: [[openspec:certificate-check#Countermodel input#An accepted countermodel exits 5]] {level: e2e}
def countermodelAccepted : IO (List String) := do
  let (code, out) ← Cli.run (cmArgs "pets-tom-dog-countermodel.json")
  let ok := code == 5 && jsonField out "verdict" == some (.str "refuted") &&
    jsonField out "theorem" == some (.str "checkCountermodel_sound_rdfs") &&
    jsonField out "datatypes" == some (.str "D = {xsd:string, rdf:langString, rdf:dirLangString}")
  let (code2, text) ← Cli.run ((cmArgs "pets-tom-dog-countermodel.json").filter (· != "--json"))
  let ok := ok && code2 == 5 && (text.splitOn "REFUTED").length > 1 && (text.splitOn "rdfs").length > 1
  return if ok then [] else [s!"countermodel: {out}\n{text}"]

-- @tg: verifies:: [[openspec:certificate-check#Countermodel input#A forged countermodel exits 2]] {level: e2e}
def countermodelForged : IO (List String) := do
  let (code, out) ← Cli.run (cmArgs "pets-tom-dog-countermodel-forged.json")
  let reason := ((jsonField out "reason").bind (·.getStr? |>.toOption)).getD ""
  let ok := code == 2 && (reason.splitOn "the query holds under the assignment").length > 1
  return if ok then [] else [s!"forged countermodel: {out}"]

-- @tg: verifies:: [[openspec:certificate-check#Countermodel input#OWL countermodels are an input error]] {level: e2e}
def countermodelOwl : IO (List String) := do
  let (code, out) ← Cli.run (cmArgs "pets-tom-dog-countermodel.json" "owl")
  return if code == 3 then [] else [s!"OWL countermodel: exit {code}\n{out}"]

/-- Write a scratch input under `.lake/robust/`. -/
private def scratch (name content : String) : IO System.FilePath := do
  let dir : System.FilePath := ".lake/robust"
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / name) content
  return dir / name

/-- Values a certificate makes the checker repeat are bounded, and so is the time to repeat them:
a 100,000-digit goal or node id is given by its size in the text and the JSON verdicts (exit 2),
and so is a 100,000-digit version (exit 3). -/
def echoBounded : IO (List String) := do
  let big := String.ofList (List.replicate 100000 '9')
  let goal ← scratch "huge-goal.json" s!"\{\"version\": 1, \"nodes\": [], \"goals\": [{big}]}"
  let version ← scratch "huge-version.json" s!"\{\"version\": {big}, \"nodes\": [], \"goals\": []}"
  let id ← scratch "huge-id.json" (s!"\{\"version\": 1, \"goals\": [0], \"nodes\": [\{\"id\": {big}, " ++
    "\"conclusion\": [\"<http://example.org/tom>\", \"<http://example.org/p>\", " ++
    "\"<http://example.org/x>\"], \"rule\": \"fact\", \"premises\": []}]}")
  let base := ["--data", (dataDir / "pets.nt").toString, "--query",
    (dataDir / "query-mammal-owner.nt").toString, "--cert"]
  let (c1, t1) ← Cli.run (base ++ [goal.toString])
  let (c2, j2) ← Cli.run (base ++ [goal.toString, "--json"])
  let (c3, t3) ← Cli.run (base ++ [version.toString])
  let (c4, t4) ← Cli.run (base ++ [id.toString])
  let has (s t : String) := (s.splitOn t).length > 1
  let size := "…(a 332193-bit number)"
  let ok := c1 == 2 && t1.length < 2000 && has t1 size && c2 == 2 && j2.length < 2000 &&
    has j2 size && (Json.parse j2).toOption.isSome && c3 == 3 && t3.length < 2000 &&
    has t3 "unsupported certificate version of 332193 bits" && c4 == 2 && t4.length < 2000 &&
    has t4 s!"node {size}: an id or a premise of 200 digits or more names no node"
  return if ok then [] else
    [s!"bounded echo: exit {c1} {c2} {c3} {c4}\n{t1.take 500}\n{j2.take 500}\n{t3.take 500}\n{t4.take 500}"]

/-- Malformed input exits 3 with a positioned message: JSON nested past 10,000 levels (a limit
of Lean 4.37's parser; an older Lean reads to the end of the input), a triple
term nested past the parser's limit, an unterminated Turtle collection, bytes that are not
UTF-8. -/
def malformedInput : IO (List String) := do
  let deep ← scratch "deep.json" (String.ofList (List.replicate 20000 '['))
  let tt := Id.run do
    let mut t := "<http://e/o>"
    for _ in [0:2000] do t := "<<( <http://e/s> <http://e/p> " ++ t ++ " )>>"
    return "<http://e/s> <http://e/p> " ++ t ++ " .\n"
  let deepTT ← scratch "deep-tt.nt" tt
  let coll ← scratch "coll.ttl" "@prefix : <http://ex.org/> .\n:x :p ( :a :b .\n"
  let utf8 : System.FilePath := ".lake/robust/bad-utf8.nt"
  IO.FS.writeBinFile utf8 ⟨#[0x3C, 0xFF]⟩
  let run (data cert : String) := Cli.run ["--data", data, "--query",
    (dataDir / "query-mammal-owner.nt").toString, "--cert", cert]
  let pets := (dataDir / "pets.nt").toString
  let certOk := (dataDir / "pets-mammal-owner.json").toString
  let has (s t : String) := (s.splitOn t).length > 1
  let (c1, o1) ← run pets deep.toString
  let (c2, o2) ← run deepTT.toString certOk
  let (c3, o3) ← run coll.toString certOk
  let (c4, o4) ← run utf8.toString certOk
  let deepMsg := if Lean.version.major == 4 && Lean.version.minor < 37
    then "unexpected end of input" else "nesting deeper than 10000 levels"
  let ok := c1 == 3 && has o1 deepMsg &&
    c2 == 3 && has o2 s!"{deepTT}:1:" && has o2 "triple term nested deeper than 1024" &&
    c3 == 3 && has o3 s!"{coll}:2:15: expected ')'" &&
    c4 == 3 && has o4 s!"{utf8}:1:2: not UTF-8: byte 0xff at byte offset 1"
  return if ok then [] else
    [s!"malformed input: {c1} {o1}\n{c2} {o2.take 300}\n{c3} {o3}\n{c4} {o4}"]

-- A query certificate whose goals name no node is rejected; found by `leanrdf-fuzz`
-- (add-differential-testing), whose structural mutant adds the goal `nodes.length`.
-- @tg: verifies:: [[openspec:certificate-check#Certificate check command]] {level: e2e}
def danglingGoal : IO (List String) := do
  let src ← IO.FS.readFile (dataDir / "pets-mammal-owner-v1.json")
  let cert ← scratch "dangling-goal.json" (src.replace "\"goals\": [1, 4, 5]" "\"goals\": [1, 4, 5, 6]")
  let (code, out) ← Cli.run ["--data", (dataDir / "pets.nt").toString, "--query",
    (dataDir / "query-mammal-owner.nt").toString, "--cert", cert.toString, "--json"]
  let ok := code == 2 && jsonField out "reason" == some (.str "goal 6 is not a node")
  return if ok then [] else [s!"dangling goal: exit {code}\n{out}"]

/-- The certificate, data and query of a corpus line, when they can be read. -/
private def readLine (d q c : String) : IO (Option (Graph × Graph × Cert.Certificate)) := do
  let r ← (do
    let g ← Cli.readGraph "data" (dataDir / d)
    let qg ← Cli.readGraph "query" (dataDir / q)
    let src ← match ← (IO.FS.readFile (dataDir / c)).toBaseIO with
      | .ok s => pure s
      | .error e => throw (toString e)
    match Cert.Certificate.parse src with
    | .ok cert => return (g, qg, cert)
    | .error e => throw e : ExceptT String IO _).run
  return r.toOption

-- @tg: verifies:: [[openspec:kernel-check#Kernel checker refines the checker#Kernel and compiled checkers agree on the corpus]] {level: integration}
/-- Every query certificate of the corpus whose rules are kernel-safe: the kernel checker and the
compiled checker both accept it or both reject it. Returns the failures and the number compared. -/
def kernelAgrees : IO (List String × Nat) := do
  let lines := (← IO.FS.readFile (dataDir / "corpus.tsv")).splitOn "\n"
    |>.filter (fun l => !l.isEmpty && !l.startsWith "#")
  let mut fails := []
  let mut n := 0
  for l in lines do
    match l.splitOn "\t" with
    | [r, d, q, c, _] =>
      if q == "-" then continue
      let some rg := Regime.ofName? r | continue
      let some (g, qg, cert) ← readLine d q c | continue
      let safe := cert.nodes.all fun nd => nd.rule == "fact" ||
        match rg.rules.find? (·.name == nd.rule) with
        | some rule => rule.guards.all Guard.kernelSafe
        -- a list rule of the data (`Regime.rulesFor`) is not in the kernel's fixed list
        | none => !(rg.rulesFor g).any (·.name == nd.rule)
      if !safe then continue
      n := n + 1
      let k := checkRegimeK rg g.toList qg.toList cert
      let compiled := (checkRegime rg g qg cert).toBool
      if k != compiled then fails := fails ++ [s!"{l}: kernel {k}, compiled {compiled}"]
    | _ => pure ()
  return (fails, n)

-- @tg: verifies:: [[openspec:kernel-check#Small certificates#A certificate over the bounds is not small]] {level: integration}
/-- An accepted certificate of 33 nodes (an `rdfs11` chain) is proven, but `--emit-lean` writes
no kernel replay for it. -/
def overBounds : IO (List String) := do
  let c (i : Nat) := s!"<http://example.org/C{i}>"
  let sc := "<http://www.w3.org/2000/01/rdf-schema#subClassOf>"
  let m := 17
  let data := String.join ((List.range m).map fun i => s!"{c i} {sc} {c (i + 1)} .\n")
  let triple (s o : Nat) := s!"[\"{c s}\", \"{sc}\", \"{c o}\"]"
  let facts := (List.range m).map fun i =>
    s!"\{\"id\": {i}, \"conclusion\": {triple i (i + 1)}, \"rule\": \"fact\", \"premises\": []}"
  let derived := (List.range (m - 1)).map fun j =>
    let prev := if j == 0 then 0 else m + j - 1
    s!"\{\"id\": {m + j}, \"conclusion\": {triple 0 (j + 2)}, \"rule\": \"rdfs11\", \"premises\": [{prev}, {j + 1}]}"
  let cert := s!"\{\"version\": 1, \"goals\": [{2 * m - 2}], \"nodes\": [{", ".intercalate (facts ++ derived)}]}"
  let dir : System.FilePath := ".lake/robust"
  IO.FS.createDirAll dir
  IO.FS.writeFile (dir / "chain33.nt") data
  IO.FS.writeFile (dir / "chain33-query.nt") s!"{c 0} {sc} {c m} .\n"
  IO.FS.writeFile (dir / "chain33.json") cert
  let out := dir / "Chain33.lean"
  if ← out.pathExists then IO.FS.removeFile out
  let (code, o) ← Cli.run ["--data", (dir / "chain33.nt").toString, "--query",
    (dir / "chain33-query.nt").toString, "--cert", (dir / "chain33.json").toString,
    "--emit-lean", out.toString, "--json"]
  let ok := code == 0 && jsonField o "nodes" == some (toJson 33) &&
    jsonField o "small" == some (.bool false) && !(← out.pathExists)
  return if ok then [] else [s!"33-node certificate: exit {code}\n{o}"]

/-! ## Recognized datatypes -/

private def has (s t : String) : Bool := (s.splitOn t).length > 1

-- @tg: verifies:: [[openspec:certificate-check#Recognized datatypes option#A value certificate is proven over its datatypes]] {level: e2e}
def valueCertificate : IO (List String) := do
  let base := ["--rules", "simple", "--datatypes", "xsd:integer", "--data",
    (dataDir / "opaque-literal.ttl").toString, "--query", (dataDir / "opaque-literal-query.ttl").toString,
    "--cert", (dataDir / "opaque-literal.json").toString]
  let (code, text) ← Cli.run base
  let (code2, out) ← Cli.run (base ++ ["--json"])
  let ok := code == 0 && has text "Verdict: PROVEN" && has text "checkQueryOver_sound_d" &&
    has text "xsd:integer" && code2 == 0 &&
    jsonField out "theorem" == some (.str "checkQueryOver_sound_d") &&
    ((jsonField out "datatypes").bind (·.getStr? |>.toOption)).any (has · "xsd:integer")
  -- the certificate is about the normalized graphs: without the option it is rejected
  let (code3, _) ← Cli.run (base.drop 4 ++ ["--rules", "simple"])
  return if ok && code3 == 2 then [] else [s!"value certificate: {text}\n{out}\nwithout --datatypes: exit {code3}"]

-- @tg: verifies:: [[openspec:certificate-check#Recognized datatypes option#A malformed literal is inconsistent over its datatypes]] {level: e2e}
def malformedInconsistent : IO (List String) := do
  let base := ["--rules", "rdf", "--datatypes", "xsd:integer", "--data",
    (dataDir / "malformed-literal.ttl").toString, "--cert", (dataDir / "malformed-literal-clash.json").toString]
  let (code, text) ← Cli.run base
  let (code2, out) ← Cli.run (base ++ ["--json"])
  let ok := code == 4 && has text "Verdict: INCONSISTENT" && has text "checkClash_sound_over_rdf" &&
    has text "xsd:integer" && code2 == 4 &&
    jsonField out "theorem" == some (.str "checkClash_sound_over_rdf") &&
    jsonField out "clash" == some (.str "d-clash-o") && jsonField out "bound" == some (.bool true)
  return if ok then [] else [s!"malformed literal: {text}\n{out}"]

-- @tg: verifies:: [[openspec:certificate-check#Recognized datatypes option#Base and Over envelopes are not interchangeable]] {level: e2e}
def envelopesApart : IO (List String) := do
  -- a recorded rdfs certificate checked over xsd:integer
  let (code1, out1) ← Cli.run (args "pets.nt" "pets-mammal-owner.json" ["--datatypes", "xsd:integer"])
  -- a certificate bound over xsd:integer, checked without the option
  let out2 : System.FilePath := ".lake/rdf-over-integer.json"
  IO.FS.createDirAll ".lake"
  let rdfArgs := ["--rules", "rdf", "--data", (dataDir / "simple.nt").toString, "--query",
    (dataDir / "rdf-query.nt").toString, "--json"]
  let (code2, out2a) ← Cli.run (rdfArgs ++ ["--cert", (dataDir / "rdf.json").toString,
    "--datatypes", "xsd:integer", "--emit-envelope", out2.toString])
  let (code3, out3) ← Cli.run (rdfArgs ++ ["--cert", out2.toString])
  let (code4, _) ← Cli.run (rdfArgs ++ ["--cert", out2.toString, "--datatypes", "xsd:integer"])
  let mismatch := some (Json.str "envelope: regime mismatch")
  let ok := code1 == 2 && jsonField out1 "reason" == mismatch && code2 == 0 && code3 == 2 &&
    jsonField out3 "reason" == mismatch && code4 == 0
  return if ok then [] else [s!"base and Over envelopes: {out1}\n{out2a}\n{out3}\nrechecked over xsd:integer: exit {code4}"]

-- @tg: verifies:: [[openspec:certificate-check#Recognized datatypes option#An unknown datatype or regime is an input error]] {level: e2e}
def datatypesInputError : IO (List String) := do
  let (code1, out1) ← Cli.run ["--datatypes", "xsd:double", "--data", (dataDir / "simple.nt").toString,
    "--query", (dataDir / "simple-query.nt").toString, "--cert", (dataDir / "simple.json").toString]
  let (code2, out2) ← Cli.run ["--rules", "owl", "--datatypes", "xsd:integer", "--data",
    (dataDir / "owl.nt").toString, "--query", (dataDir / "owl-query.nt").toString, "--cert",
    (dataDir / "owl.json").toString]
  let ok := code1 == 3 && has out1 "xsd:double" && code2 == 3 && has out2 "owl"
  return if ok then [] else [s!"datatypes input error: exit {code1}\n{out1}\nexit {code2}\n{out2}"]

-- @tg: verifies:: [[openspec:certificate-check#Recognized datatypes option#A countermodel is refuted over its datatypes]] {level: e2e}
def countermodelOver : IO (List String) := do
  let base := ["--rules", "rdf", "--datatypes", "xsd:integer", "--data",
    (dataDir / "integer-1.nt").toString, "--query", (dataDir / "integer-2.nt").toString,
    "--countermodel", (dataDir / "integer-different-values.json").toString]
  let (code, text) ← Cli.run base
  let (code2, out) ← Cli.run (base ++ ["--json"])
  let ok := code == 5 && has text "Verdict: REFUTED" && has text "checkCountermodelOver_sound_rdf" &&
    has text "relative to D₀" && has text "xsd:integer" && code2 == 5 &&
    jsonField out "theorem" == some (.str "checkCountermodelOver_sound_rdf") &&
    ((jsonField out "datatypes").bind (·.getStr? |>.toOption)).any (has · "xsd:integer")
  -- the countermodel names its datatypes: without the option it is an input error
  let (code3, out3) ← Cli.run (base.drop 4 ++ ["--rules", "rdf"])
  return if ok && code3 == 3 && has out3 "--datatypes" then []
    else [s!"countermodel over datatypes: {text}\n{out}\nwithout --datatypes: exit {code3} {out3}"]

/-! ## Memory certificates -/

private def mem (f : String) : String := (dataDir / s!"memory-{f}").toString

-- @tg: verifies:: [[openspec:certified-memory#Memory command line#Impact on the command line]] {level: e2e}
def memoryProvenAndImpact : IO (List String) := do
  let (code, out) ← Cli.run ["--statements", mem "store.jsonl", "--view", "asof:5", "--query",
    mem "query-ada-person.nt", "--cert", mem "ada-person.json", "--json"]
  let ok := code == 0 && jsonField out "verdict" == some (.str "proven") &&
    jsonField out "theorem" == some (.str "checkMem_sound") && jsonField out "view" == some (.str "asof:5") &&
    jsonField out "citations" == some (toJson 2) && jsonField out "strict" == some (.bool true) &&
    jsonField out "bound" == some (.bool true)
  let (code2, out2) ← Cli.run ["impact", "--statements", mem "store.jsonl", "--from", "asof:5",
    "--to", "now", mem "ada-person.json", mem "dist-665.json", mem "claim-665.json", "--json"]
  let statuses := ((jsonField out2 "certificates").bind (·.getArr? |>.toOption)).map
    (·.toList.map fun j => (j.getObjValAs? String "status").toOption.getD "")
  let ok2 := code2 == 0 && statuses == some ["holds", "impacted", "holds"]
  let (code3, text) ← Cli.run ["impact", "--statements", mem "store.jsonl", "--from", "asof:5",
    "--to", "now", mem "ada-person.json", mem "dist-665.json", mem "claim-665.json"]
  let count (t : String) := (text.splitOn t).length - 1
  let ok3 := code3 == 0 && count "\nimpacted " == 1 && count "\nholds " == 2
  return if ok && ok2 && ok3 then [] else [s!"memory check and impact: {out}\n{out2}\n{text}"]

-- @tg: verifies:: [[openspec:certified-memory#Memory envelope fields#A certificate for another view is rejected]] {level: e2e}
def memoryOtherView : IO (List String) := do
  let (code, out) ← Cli.run ["--statements", mem "store.jsonl", "--view", "now", "--query",
    mem "query-ada-person.nt", "--cert", mem "ada-person-asof4.json", "--json"]
  let (code4, _) ← Cli.run ["--statements", mem "store.jsonl", "--view", "asof:4", "--query",
    mem "query-ada-person.nt", "--cert", mem "ada-person-asof4.json"]
  let ok := code == 2 && jsonField out "reason" == some (.str "envelope: export digest mismatch") &&
    code4 == 0
  return if ok then [] else [s!"memory certificate for another view: {out}"]

-- @tg: verifies:: [[openspec:certified-memory#Strict citations#An uncited base triple is not strict]] {level: e2e}
def memoryUnknown : IO (List String) := do
  let (code, out) ← Cli.run ["impact", "--statements", mem "store.jsonl", "--from", "asof:5",
    "--to", "now", mem "dist-uncited.json"]
  let ok := code == 0 && (out.splitOn "\nunknown ").length == 2
  return if ok then [] else [s!"uncited base triple: {out}"]

/-- A `history` view warns; a certificate not accepted in the first view is `rejected` (exit 2);
`--view` without `--statements` is an input error. -/
def memoryEdges : IO (List String) := do
  let (code, out) ← Cli.run ["impact", "--statements", mem "store.jsonl", "--from", "history",
    "--to", "now", mem "bob-person.json", "--json"]
  let ok := code == 2 && (jsonField out "warning").isSome
  -- a version-1 certificate of the 665 km distance, before record 4 was added
  let v1 ← scratch "dist-665-v1.json" ("{\"version\": 1, \"goals\": [0], \"nodes\": [{\"id\": 0, " ++
    "\"conclusion\": [\"<http://example.org/dist>\", \"<http://example.org/km>\", " ++
    "\"\\\"665\\\"^^<http://www.w3.org/2001/XMLSchema#integer>\"], \"rule\": \"fact\", \"premises\": []}]}")
  let (code2, out2) ← Cli.run ["impact", "--statements", mem "store.jsonl", "--from", "asof:3",
    "--to", "now", v1.toString]
  let ok2 := code2 == 2 && (out2.splitOn "\nrejected ").length == 2 &&
    (out2.splitOn "not a fact of the graph").length == 2
  let (code3, _) ← Cli.run ["--data", (dataDir / "pets.nt").toString, "--view", "now", "--query",
    (dataDir / "query-mammal-owner.nt").toString, "--cert", (dataDir / "pets-mammal-owner.json").toString]
  let (code4, out4) ← Cli.run ["--statements", mem "store.jsonl", "--view", "now", "--query",
    mem "query-bob-person.nt", "--cert", mem "bob-person.json"]
  let ok4 := code4 == 0 && (out4.splitOn "PROVEN").length == 2
  return if ok && ok2 && code3 == 3 && ok4 then [] else
    [s!"memory edges: {out}\n{out2}\nexit {code3}\n{out4}"]

private def ax (name : String) : String := (dataDir / s!"axioms-{name}").toString

-- @tg: verifies:: [[openspec:domain-rules#Checking under domain rules#A certificate under domain rules is accepted]] {level: e2e}
-- @tg: verifies:: [[openspec:domain-rules#Axioms in the envelope#The verdict lists the axioms]] {level: e2e}
/-- A certificate that names a domain rule is PROVEN under `--axioms`, by
`checkQuery_sound_under`, and its JSON verdict lists the rules, their digest and their trust. -/
def axiomsProven : IO (List String) := do
  let (code, out) ← Cli.run ["--data", ax "data.nt", "--query", ax "query-alice.nt", "--cert",
    ax "alice.json", "--axioms", ax "rules.n3", "--json"]
  let axj := jsonField out "axioms"
  let ok := code == 0 && jsonField out "theorem" == some (.str "checkQuery_sound_under") &&
    jsonField out "bound" == some (.bool true) &&
    (axj.bind (·.getObjVal? "count" |>.toOption)) == some (toJson 2) &&
    (axj.bind (·.getObjVal? "trust" |>.toOption)).isSome &&
    (axj.bind (·.getObjVal? "rules" |>.toOption)) ==
      some (toJson ["nda-holder", "nda-holder-reads-design-docs"])
  return if ok then [] else [s!"proven under axioms: {out}"]

-- @tg: verifies:: [[openspec:domain-rules#Axioms in the envelope#A certificate under domain rules needs them]] {level: e2e}
-- @tg: verifies:: [[openspec:domain-rules#Axioms in the envelope#Other rules are rejected]] {level: e2e}
/-- The same certificate without `--axioms`, or under rules with another digest, is rejected. -/
def axiomsMismatch : IO (List String) := do
  let (c1, o1) ← Cli.run ["--data", ax "data.nt", "--query", ax "query-alice.nt", "--cert",
    ax "alice.json", "--json"]
  let (c2, o2) ← Cli.run ["--data", ax "data.nt", "--query", ax "query-alice.nt", "--cert",
    ax "alice.json", "--axioms", ax "rules-any-nda.n3", "--json"]
  -- a certificate with no axioms in its envelope, checked under axioms
  let (c3, o3) ← Cli.run ["--data", (dataDir / "pets.nt").toString, "--query",
    (dataDir / "query-mammal-owner.nt").toString, "--cert", (dataDir / "pets-mammal-owner.json").toString,
    "--axioms", ax "rules.n3", "--json"]
  let ok := c1 == 2 && c2 == 2 && c3 == 2 &&
    jsonField o2 "reason" == some (.str "envelope: axioms digest mismatch")
  return if ok then [] else [s!"axioms mismatch: {o1}\n{o2}\n{o3}"]

-- @tg: verifies:: [[openspec:domain-rules#Countermodels under domain rules#A countermodel that satisfies the rules is accepted]] {level: e2e}
-- @tg: verifies:: [[openspec:domain-rules#Countermodels under domain rules#A countermodel that violates a rule is rejected]] {level: e2e}
/-- A countermodel under domain rules is REFUTED when it satisfies every rule, and rejected when
it violates one. -/
def axiomsCountermodel : IO (List String) := do
  let (c1, o1) ← Cli.run ["--data", ax "data.nt", "--query", ax "query-dave.nt", "--countermodel",
    ax "dave-model.json", "--axioms", ax "rules.n3", "--json"]
  let (c2, o2) ← Cli.run ["--data", ax "data.nt", "--query", ax "query-alice.nt", "--countermodel",
    ax "alice-model-plain.json", "--axioms", ax "rules.n3", "--json"]
  let (c3, _) ← Cli.run ["--data", ax "data.nt", "--query", ax "query-alice.nt", "--countermodel",
    ax "alice-model-plain.json"]
  let ok := c1 == 5 && jsonField o1 "theorem" == some (.str "checkCountermodelUnder_sound_rdfs") &&
    c2 == 2 && c3 == 5
  return if ok then [] else [s!"countermodel under axioms: {o1}\n{o2}"]

-- @tg: verifies:: [[openspec:domain-rules#Rule syntax#Unsafe rules are rejected]] {level: integration}
-- @tg: verifies:: [[openspec:domain-rules#Domain rules option#Unsupported combinations are input errors]] {level: integration}
/-- Unsafe rules, a rule named like a regime rule, and `--axioms` with `--datatypes` are input
errors (exit 3). -/
def axiomsInputErrors : IO (List String) := do
  let unsafeF ← scratch "unsafe.n3" "@prefix ex: <http://example.org/> .\n# name: u\n{ ?x a ex:A . } => { ?x ex:p ?y . } .\n"
  let clash ← scratch "clash.n3" "@prefix ex: <http://example.org/> .\n# name: rdfs9\n{ ?x a ex:A . } => { ?x a ex:B . } .\n"
  let bnode ← scratch "bnode.n3" "@prefix ex: <http://example.org/> .\n# name: b\n{ ?x a ex:A . } => { ?x ex:p _:y . } .\n"
  let base := ["--data", ax "data.nt", "--query", ax "query-alice.nt", "--cert", ax "alice.json"]
  let mut fails := []
  for (extra, needle) in [(["--axioms", unsafeF.toString], "unsafe rule u"),
      (["--axioms", clash.toString], "rdfs9"), (["--axioms", bnode.toString], "blank node"),
      (["--axioms", ax "rules.n3", "--datatypes", "xsd:integer"], "datatypes")] do
    let (code, out) ← Cli.run (base ++ extra)
    if code != 3 || (out.splitOn needle).length < 2 then fails := fails ++ [s!"{extra}: exit {code}\n{out}"]
  return fails

private def xp (name : String) : String := s!"../examples/explanations/{name}"

private def objField (j : Option Json) (k : String) : Option Json :=
  j.bind (·.getObjVal? k |>.toOption)

-- @tg: verifies:: [[openspec:certificate-check#Minimize option#Padded nodes are removed]] {level: e2e}
-- @tg: verifies:: [[openspec:certificate-check#Minimize option#A clash certificate is minimized]] {level: e2e}
-- @tg: verifies:: [[openspec:certificate-check#Minimize option#A large certificate is cut to one answer]] {level: e2e}
/-- `--minimize` on a padded certificate (12 → 9), on a clash certificate, and on the 84-node
certificate for one of its answers, written with a fresh envelope and checked again. -/
def minimizeOption : IO (List String) := do
  let chain := ["--data", xp "chain.nt", "--query", xp "query-ada-agent.nt"]
  let (c1, o1) ← Cli.run (chain ++ ["--cert", xp "ada-agent-padded.json", "--minimize", "--json"])
  let m1 := jsonField o1 "minimized"
  let ok1 := c1 == 0 && objField m1 "before" == some (toJson 12) && objField m1 "after" == some (toJson 9)
  let (c2, o2) ← Cli.run (clashArgs "cats.nt" "cats-clash.json" ++ ["--minimize"])
  let m2 := jsonField o2 "minimized"
  let ok2 := c2 == 4 && match (objField m2 "before").bind (·.getNat? |>.toOption),
      (objField m2 "after").bind (·.getNat? |>.toOption) with
    | some b, some a => a ≤ b
    | _, _ => false
  IO.FS.createDirAll ".lake"
  let out : System.FilePath := ".lake/ada-agent-min.json"
  let staff := ["--data", xp "staff.nt", "--query", xp "query-ada-agent.nt"]
  let (c3, o3) ← Cli.run (staff ++ ["--cert", xp "everyone-agent-v1.json", "--minimize",
    "--emit-envelope", out.toString, "--json"])
  let m3 := jsonField o3 "minimized"
  let (c4, o4) ← Cli.run (staff ++ ["--cert", out.toString, "--json"])
  let ok3 := c3 == 0 && objField m3 "before" == some (toJson 84) && objField m3 "after" == some (toJson 9) &&
    c4 == 0 && jsonField o4 "bound" == some (.bool true) && jsonField o4 "nodes" == some (toJson 9)
  return if ok1 && ok2 && ok3 then [] else [s!"minimize: {o1}\n{o2}\n{o3}\n{o4}"]

-- @tg: verifies:: [[openspec:certificate-check#Minimize option#Out needs minimize]] {level: integration}
/-- `--out` without `--minimize`, and `--minimize` or `--explain` with memory certificates, are
input errors; without the new options the JSON has no `minimized` and no `explanation`. -/
def minimizeInputErrors : IO (List String) := do
  let chain := ["--data", xp "chain.nt", "--query", xp "query-ada-agent.nt", "--cert", xp "ada-agent.json"]
  let (c1, _) ← Cli.run (chain ++ ["--out", ".lake/x.json"])
  let (c2, _) ← Cli.run ["--statements", mem "store.jsonl", "--view", "now", "--query",
    mem "query-bob-person.nt", "--cert", mem "bob-person.json", "--minimize"]
  let (c3, _) ← Cli.run ["--statements", mem "store.jsonl", "--view", "now", "--query",
    mem "query-bob-person.nt", "--cert", mem "bob-person.json", "--explain"]
  let (c4, _) ← Cli.run ["--data", (dataDir / "pets.nt").toString, "--query", (dataDir / "query-tom-dog.nt").toString,
    "--countermodel", (dataDir / "pets-tom-dog-countermodel.json").toString, "--minimize"]
  let (c5, o5) ← Cli.run (chain ++ ["--json"])
  let ok := c1 == 3 && c2 == 3 && c3 == 3 && c4 == 3 && c5 == 0 &&
    (jsonField o5 "minimized").isNone && (jsonField o5 "explanation").isNone
  return if ok then [] else [s!"minimize input errors: {c1} {c2} {c3} {c4}\n{o5}"]

-- @tg: verifies:: [[openspec:certificate-check#Explain option#A subclass chain is explained]] {level: e2e}
-- @tg: verifies:: [[openspec:certificate-check#Explain option#Domain rules are named as assumptions]] {level: e2e}
-- @tg: verifies:: [[openspec:certificate-check#Explain option#A refutation is explained by its model]] {level: e2e}
-- @tg: verifies:: [[openspec:certificate-check#Explain option#A rejected certificate explains nothing]] {level: e2e}
/-- `--explain` on the chain (text and JSON), under domain rules, on a countermodel and on a
tampered certificate. -/
def explainOption : IO (List String) := do
  let chain := ["--data", xp "chain.nt", "--query", xp "query-ada-agent.nt"]
  let (c1, o1) ← Cli.run (chain ++ ["--cert", xp "ada-agent.json", "--explain", "--json"])
  let e1 := jsonField o1 "explanation"
  let steps := (objField e1 "steps").bind (·.getArr? |>.toOption)
  let ok1 := c1 == 0 && steps.map (·.size) == some 9 && ((objField e1 "faithful").bind (·.getStr? |>.toOption)).any (has · "explain_faithful")
  let (c2, t2) ← Cli.run (chain ++ ["--cert", xp "ada-agent.json", "--explain"])
  let ok2 := c2 == 0 && has t2 "Verdict: PROVEN" && has t2 "Explanation: 9 steps" && has t2 "rdfs9"
  let (c3, o3) ← Cli.run ["--data", ax "data.nt", "--query", ax "query-alice.nt", "--cert",
    ax "alice.json", "--axioms", ax "rules.n3", "--explain", "--json"]
  let ok3 := c3 == 0 && objField (jsonField o3 "explanation") "assumptions" ==
    some (toJson ["nda-holder", "nda-holder-reads-design-docs"])
  let (c4, o4) ← Cli.run ["--data", ax "data.nt", "--query", ax "query-dave.nt", "--countermodel",
    ax "dave-model.json", "--axioms", ax "rules.n3", "--explain", "--json"]
  let ok4 := c4 == 5 &&
    ((objField (jsonField o4 "explanation") "falseInModel").bind (·.getArr? |>.toOption)).map (·.size) == some 1
  let (c5, o5) ← Cli.run (chain ++ ["--cert", xp "ada-agent-tampered.json", "--explain", "--json"])
  let (c6, t6) ← Cli.run (chain ++ ["--cert", xp "ada-agent-tampered.json", "--explain"])
  let ok5 := c5 == 2 && jsonField o5 "explanation" == some .null && c6 == 2 && has t6 "Explanation: none"
  return if ok1 && ok2 && ok3 && ok4 && ok5 then [] else
    [s!"explain: {ok1} {ok2} {ok3} {ok4} {ok5}\n{o1}\n{t2}\n{o3}\n{o4}\n{o5}"]

def main : IO UInt32 := do
  let (fails, counts) ← runCorpus
  let fails := fails ++ (← provenJson) ++ (← rejectedJson) ++ (← badInput) ++
    (← boundAccepted) ++ (← otherDataRejected) ++ (← upgraded) ++ (← clashVerified) ++ (← clashTampered) ++
    (← listClashVerified) ++ (← rebound070) ++ (← sameOwlDigest) ++ (← skippedReported) ++
    (← countermodelAccepted) ++ (← countermodelForged) ++ (← countermodelOwl) ++
    (← echoBounded) ++ (← malformedInput) ++ (← danglingGoal) ++ (← overBounds) ++
    (← valueCertificate) ++ (← malformedInconsistent) ++ (← envelopesApart) ++ (← datatypesInputError) ++
    (← countermodelOver) ++ (← memoryProvenAndImpact) ++ (← memoryOtherView) ++
    (← memoryUnknown) ++ (← memoryEdges) ++ (← axiomsProven) ++ (← axiomsMismatch) ++
    (← axiomsCountermodel) ++ (← axiomsInputErrors) ++ (← minimizeOption) ++
    (← minimizeInputErrors) ++ (← explainOption)
  let (kfails, kn) ← kernelAgrees
  let fails := fails ++ kfails
  for f in fails do IO.eprintln s!"FAIL {f}"
  IO.println s!"certificate corpus: {", ".intercalate (counts.map fun (r, n) => s!"{r} {n}")}"
  IO.println s!"kernel and compiled checkers compared on {kn} query certificates"
  IO.println (if fails.isEmpty then "leanrdf-check tests: ok" else s!"leanrdf-check tests: {fails.length} failure(s)")
  return if fails.isEmpty then 0 else 1
