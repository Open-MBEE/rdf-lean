import LeanRDFMcp

/-! `lake test` for `leanrdf-mcp`: scripted JSON-RPC lines through `handleLine` and a whole
session through `serve`, on the files of `examples/`. For every tool, the result's
`structuredContent` is compared with the JSON that the command line's `run` returns for the
same arguments. -/

open LeanRDF Lean

def ex (dir name : String) : String := (("../examples" : System.FilePath) / dir / name).toString

def has (s t : String) : Bool := (s.splitOn t).length > 1

def expect (name : String) (ok : Bool) (out : String) : List String :=
  if ok then [] else [s!"{name}:\n{out}"]

/-- Send one line; the answer parsed (`null` when there is none). -/
def send (line : String) : IO Json := do
  match ← Mcp.handleLine line with
  | none => return .null
  | some out =>
    match Json.parse out with
    | .ok j => return j
    | .error e => throw (IO.userError s!"not JSON: {e}: {out}")

def request (id : Nat) (method : String) (params : Json) : String :=
  (Json.mkObj [("jsonrpc", "2.0"), ("id", id), ("method", Json.str method), ("params", params)]).compress

def call (id : Nat) (tool : String) (args : List (String × Json)) : String :=
  request id "tools/call" (Json.mkObj [("name", Json.str tool), ("arguments", Json.mkObj args)])

def get (j : Json) (path : List String) : Json :=
  path.foldl (fun j k => (j.getObjVal? k).toOption.getD .null) j

def errorCode (j : Json) : Option Int := (get j ["error", "code"]).getInt?.toOption

-- @tg: verifies:: [[openspec:mcp-server#Initialization#A supported version is echoed]] {level: integration}
def initializeEcho : IO (List String) := do
  let r ← send (request 1 "initialize" (Json.mkObj [("protocolVersion", "2025-03-26"),
    ("capabilities", Json.mkObj []), ("clientInfo", Json.mkObj [("name", "test"), ("version", "0")])]))
  let res := get r ["result"]
  return expect "initialize echoes 2025-03-26"
    (get r ["id"] == (1 : Nat) && get r ["jsonrpc"] == "2.0" &&
     get res ["protocolVersion"] == "2025-03-26" &&
     get res ["capabilities", "tools"] == Json.mkObj [] &&
     get res ["serverInfo", "name"] == "leanrdf-mcp" &&
     get res ["serverInfo", "version"] == Json.str LeanRDF.release) r.compress

-- @tg: verifies:: [[openspec:mcp-server#Initialization#An unknown version gets the server's]] {level: integration}
def initializeFallback : IO (List String) := do
  let r ← send (request 2 "initialize" (Json.mkObj [("protocolVersion", "1999-01-01")]))
  return expect "initialize falls back to 2025-06-18"
    (get r ["result", "protocolVersion"] == "2025-06-18") r.compress

-- @tg: verifies:: [[openspec:mcp-server#Initialization#Ping]] {level: integration}
def ping : IO (List String) := do
  let r ← send (request 3 "ping" (Json.mkObj []))
  return expect "ping" (get r ["result"] == Json.mkObj [] && get r ["id"] == (3 : Nat)) r.compress

-- @tg: verifies:: [[openspec:mcp-server#JSON-RPC over stdio#A notification gets no answer]] {level: integration}
def notification : IO (List String) := do
  let a ← Mcp.handleLine "{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\"}"
  let b ← Mcp.handleLine "{\"jsonrpc\":\"2.0\",\"method\":\"notifications/cancelled\",\"params\":{\"requestId\":7}}"
  let c ← Mcp.handleLine "   "
  return expect "notifications and blank lines get no answer" (a.isNone && b.isNone && c.isNone)
    s!"{a} {b} {c}"

-- @tg: verifies:: [[openspec:mcp-server#JSON-RPC over stdio#A malformed line is a parse error]] {level: integration}
def malformed : IO (List String) := do
  let r ← send "{\"jsonrpc\": \"2.0\", \"id\": 4, \"method\""
  let b ← send "[{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"ping\"}]"
  let v ← send "{\"jsonrpc\":\"1.0\",\"id\":6,\"method\":\"ping\"}"
  return expect "malformed line" (errorCode r == some (-32700) && get r ["id"] == .null) r.compress ++
    expect "batch" (errorCode b == some (-32600)) b.compress ++
    expect "wrong jsonrpc version" (errorCode v == some (-32600) && get v ["id"] == (6 : Nat)) v.compress

-- @tg: verifies:: [[openspec:mcp-server#JSON-RPC over stdio#An unknown method is not found]] {level: integration}
def unknownMethod : IO (List String) := do
  let r ← send (request 7 "resources/list" (Json.mkObj []))
  return expect "unknown method" (errorCode r == some (-32601) && get r ["id"] == (7 : Nat)) r.compress

-- @tg: verifies:: [[openspec:mcp-server#Tools#Nine tools with schemas]] {level: integration}
def toolsList : IO (List String) := do
  let r ← send (request 8 "tools/list" (Json.mkObj []))
  let ts := ((get r ["result", "tools"]).getArr?.toOption.getD #[]).toList
  let names := ts.filterMap fun t => (get t ["name"]).getStr?.toOption
  let wellFormed := ts.all fun t =>
    get t ["inputSchema", "type"] == "object" &&
    get t ["inputSchema", "additionalProperties"] == Json.bool false &&
    ((get t ["description"]).getStr?.toOption.getD "" |> (has · "`unknown` never means `refuted`"))
  return expect "tools/list"
    (names == ["check", "check_countermodel", "impact", "entail", "validate", "query", "gate",
               "policy_decide", "explain"] && wellFormed) r.compress

-- @tg: verifies:: [[openspec:mcp-server#Argument mapping#Arguments become flags]] {level: unit}
def argumentMapping : IO (List String) := do
  let gate := Mcp.gateTool.args (Json.mkObj [("store", "m.jsonl"), ("add", "a.nt"),
    ("shapes", "s.ttl"), ("tx", (9 : Nat)), ("first_eid", (40 : Nat)),
    ("clash", Json.arr #["a.json", "b.json"])])
  let check := Mcp.checkTool.args (Json.mkObj [("data", "d.nt"), ("cert", "c.json"),
    ("datatypes", Json.arr #["xsd:integer", "xsd:decimal"]), ("regime", "owl")])
  let impact := Mcp.impactTool.args (Json.mkObj [("statements", "s.jsonl"), ("from", "asof:5"),
    ("to", "now"), ("certificates", Json.arr #["x.json", "y.json"])])
  let policy := Mcp.policyTool.args (Json.mkObj [("policies", "p.ttl"), ("data", "d.nt"),
    ("agent", "ex:a"), ("action", "ex:x"), ("target", "ex:t"), ("purpose", "ex:u"),
    ("prefixes", Json.arr #["hr=http://example.org/hr#"])])
  return expect "gate arguments" (gate.toOption == some ["admit", "--store", "m.jsonl", "--add", "a.nt",
      "--shapes", "s.ttl", "--tx", "9", "--first-eid", "40", "--clash", "a.json", "--clash", "b.json",
      "--json"]) s!"{gate.toOption}" ++
    expect "check arguments" (check.toOption == some ["--data", "d.nt", "--cert", "c.json",
      "--rules", "owl", "--datatypes", "xsd:integer,xsd:decimal", "--json"]) s!"{check.toOption}" ++
    expect "impact arguments" (impact.toOption == some ["impact", "--statements", "s.jsonl",
      "--from", "asof:5", "--to", "now", "x.json", "y.json", "--json"]) s!"{impact.toOption}" ++
    expect "policy arguments" (policy.toOption == some ["decide", "--policies", "p.ttl", "--data",
      "d.nt", "--agent", "ex:a", "--action", "ex:x", "--target", "ex:t", "--purpose", "ex:u",
      "--prefix", "hr=http://example.org/hr#", "--json"]) s!"{policy.toOption}"

-- @tg: verifies:: [[openspec:mcp-server#Argument mapping#Bad arguments are invalid params]] {level: integration}
def badArguments : IO (List String) := do
  let unknownTool ← send (call 9 "classify" [("data", "x.nt")])
  let missing ← send (call 10 "check" [("data", ex "certificate-check" "university.nt")])
  let extra ← send (call 11 "validate" [("data", "a.ttl"), ("shapes", "b.ttl"), ("strict", Json.bool true)])
  let wrongType ← send (call 12 "gate" [("store", "m.jsonl"), ("add", "a.nt"), ("shapes", "s.ttl"),
    ("tx", "nine"), ("first_eid", (1 : Nat))])
  let badEnum ← send (call 13 "entail" [("data", "d.nt"), ("query", "q.nt"), ("regime", "owl")])
  let noName ← send (request 14 "tools/call" (Json.mkObj [("arguments", Json.mkObj [])]))
  return [unknownTool, missing, extra, wrongType, badEnum, noName].flatMap fun r =>
    expect "invalid params" (errorCode r == some (-32602)) r.compress

/-- Call a tool through the server and compare with the command line's `run` on `args`:
the structured content and the text content are its JSON, and `isError` is `code == 3`. -/
def sameAsCli (name : String) (tool : String) (targs : List (String × Json))
    (run : List String → IO (UInt32 × String)) (args : List String)
    (ok : UInt32 → Json → Bool) : IO (List String) := do
  let r ← send (call 20 tool targs)
  let (code, out) ← run (args ++ ["--json"])
  let some cli := (Json.parse out).toOption | return [s!"{name}: the command line printed no JSON:\n{out}"]
  let res := get r ["result"]
  let text := get res ["content"] |>.getArr?.toOption |>.bind (·[0]?) |>.map (get · ["text"])
  return expect name
    ((get res ["structuredContent"]).compress == cli.compress &&
     text == some (Json.str out) &&
     get res ["isError"] == Json.bool (code == 3) && ok code cli) r.compress

def verdictIs (v : String) (c : UInt32) : UInt32 → Json → Bool :=
  fun code j => code == c && get j ["verdict"] == Json.str v

-- @tg: verifies:: [[openspec:mcp-server#Tool results#The result is the command line's JSON]] {level: e2e}
-- @tg: verifies:: [[openspec:mcp-server#Tools#Each tool calls one command line]] {level: e2e}
def everyTool : IO (List String) := do
  let cc := "certificate-check"
  let cm := "countermodels"
  let mem := "certified-memory"
  let wg := "write-gate"
  let pg := "policy-guard"
  let checkProven ← sameAsCli "check: proven" "check"
    [("data", ex cc "university.nt"), ("query", ex cc "query-kurt-person.nt"), ("cert", ex cc "kurt-person.json")]
    Check.Cli.run ["--data", ex cc "university.nt", "--query", ex cc "query-kurt-person.nt", "--cert", ex cc "kurt-person.json"]
    (verdictIs "proven" 0)
  let checkTampered ← sameAsCli "check: rejected" "check"
    [("data", ex cc "university.nt"), ("query", ex cc "query-kurt-person.nt"), ("cert", ex cc "kurt-person-tampered.json")]
    Check.Cli.run ["--data", ex cc "university.nt", "--query", ex cc "query-kurt-person.nt", "--cert", ex cc "kurt-person-tampered.json"]
    (verdictIs "rejected" 2)
  let checkClash ← sameAsCli "check: inconsistent" "check"
    [("data", ex "inconsistency" "cats.nt"), ("cert", ex "inconsistency" "cats-clash.json"), ("regime", "owl")]
    Check.Cli.run ["--data", ex "inconsistency" "cats.nt", "--cert", ex "inconsistency" "cats-clash.json", "--rules", "owl"]
    (verdictIs "inconsistent" 4)
  let checkMemory ← sameAsCli "check: memory" "check"
    [("statements", ex mem "store.jsonl"), ("view", "asof:5"), ("query", ex mem "query-ada-person.nt"),
     ("cert", ex mem "ada-person.json")]
    Check.Cli.run ["--statements", ex mem "store.jsonl", "--view", "asof:5", "--query", ex mem "query-ada-person.nt",
      "--cert", ex mem "ada-person.json"]
    (verdictIs "proven" 0)
  let countermodel ← sameAsCli "check_countermodel: refuted" "check_countermodel"
    [("data", ex cm "pets.nt"), ("query", ex cm "query-tom-dog.nt"), ("countermodel", ex cm "tom-dog.json")]
    Check.Cli.run ["--data", ex cm "pets.nt", "--query", ex cm "query-tom-dog.nt", "--countermodel", ex cm "tom-dog.json"]
    (verdictIs "refuted" 5)
  let forged ← sameAsCli "check_countermodel: rejected" "check_countermodel"
    [("data", ex cm "pets.nt"), ("query", ex cm "query-tom-dog.nt"), ("countermodel", ex cm "tom-dog-forged.json")]
    Check.Cli.run ["--data", ex cm "pets.nt", "--query", ex cm "query-tom-dog.nt", "--countermodel", ex cm "tom-dog-forged.json"]
    (verdictIs "rejected" 2)
  let impact ← sameAsCli "impact" "impact"
    [("statements", ex mem "store.jsonl"), ("from", "asof:5"), ("to", "now"),
     ("certificates", Json.arr #[Json.str (ex mem "ada-person.json"), Json.str (ex mem "dist-665.json"),
       Json.str (ex mem "claim-665.json")])]
    Check.Cli.run ["impact", "--statements", ex mem "store.jsonl", "--from", "asof:5", "--to", "now",
      ex mem "ada-person.json", ex mem "dist-665.json", ex mem "claim-665.json"]
    (fun code j => code == 0 && (get j ["certificates"]).getArr?.toOption.map (·.size) == some 3)
  let entailProven ← sameAsCli "entail: proven" "entail"
    [("data", ex cc "university.nt"), ("query", ex cc "query-kurt-person.nt")]
    Decide.Cli.run ["--data", ex cc "university.nt", "--query", ex cc "query-kurt-person.nt"]
    (verdictIs "proven" 0)
  let entailRefuted ← sameAsCli "entail: refuted" "entail"
    [("data", ex cm "pets.nt"), ("query", ex cm "query-tom-dog.nt"), ("regime", "rdfs")]
    Decide.Cli.run ["--data", ex cm "pets.nt", "--query", ex cm "query-tom-dog.nt", "--rules", "rdfs"]
    (verdictIs "refuted" 5)
  let entailUnknown ← sameAsCli "entail: unknown" "entail"
    [("data", ex cc "university.nt"), ("query", ex cc "query-kurt-person.nt"), ("max_triples", (1 : Nat))]
    Decide.Cli.run ["--data", ex cc "university.nt", "--query", ex cc "query-kurt-person.nt", "--max-triples", "1"]
    (verdictIs "unknown" 1)
  let validate ← sameAsCli "validate: rejected" "validate"
    [("data", ex "shacl-employees" "invalid.ttl"), ("shapes", ex "shacl-employees" "shapes.ttl")]
    Shacl.runCommand ["validate", "--data", ex "shacl-employees" "invalid.ttl", "--shapes", ex "shacl-employees" "shapes.ttl"]
    (verdictIs "rejected" 1)
  let validateOk ← sameAsCli "validate: proven" "validate"
    [("data", ex "shacl-employees" "valid.ttl"), ("shapes", ex "shacl-employees" "shapes.ttl")]
    Shacl.runCommand ["validate", "--data", ex "shacl-employees" "valid.ttl", "--shapes", ex "shacl-employees" "shapes.ttl"]
    (verdictIs "proven" 0)
  let q := "PREFIX lib: <http://example.org/library#> SELECT ?n WHERE { ?m a lib:Member ; lib:name ?n } ORDER BY ?n"
  let query ← sameAsCli "query: select" "query"
    [("location", ex "sparql-library" "library.ttl"), ("query", Json.str q)]
    SparqlEntail.runCommand ["query", "--location", ex "sparql-library" "library.ttl", "--query", q]
    (verdictIs "proven" 0)
  let cq := "CONSTRUCT { ?s a <http://example.org/Thing> } WHERE { ?s ?p ?o } LIMIT 1"
  let construct ← sameAsCli "query: construct" "query"
    [("location", ex "sparql-library" "library.ttl"), ("query", Json.str cq)]
    SparqlEntail.runCommand ["query", "--location", ex "sparql-library" "library.ttl", "--query", cq]
    (fun code j => code == 0 && get j ["form"] == "graph")
  let gate ← sameAsCli "gate: admitted" "gate"
    [("store", ex wg "memory.jsonl"), ("shapes", ex wg "shapes.ttl"), ("tx", (9 : Nat)), ("first_eid", (40 : Nat)),
     ("add", ex wg "ada-add.nt"), ("manifest", ex wg "ada-manifest.json")]
    Gate.Cli.run ["admit", "--store", ex wg "memory.jsonl", "--add", ex wg "ada-add.nt", "--shapes", ex wg "shapes.ttl",
      "--manifest", ex wg "ada-manifest.json", "--tx", "9", "--first-eid", "40"]
    (verdictIs "proven" 0)
  let gateInconsistent ← sameAsCli "gate: inconsistent" "gate"
    [("store", ex wg "memory.jsonl"), ("shapes", ex wg "shapes.ttl"), ("tx", (9 : Nat)), ("first_eid", (40 : Nat)),
     ("add", ex wg "tom-add.nt"), ("clash", Json.arr #[Json.str (ex wg "tom-clash.json")])]
    Gate.Cli.run ["admit", "--store", ex wg "memory.jsonl", "--add", ex wg "tom-add.nt", "--shapes", ex wg "shapes.ttl",
      "--tx", "9", "--first-eid", "40", "--clash", ex wg "tom-clash.json"]
    (verdictIs "inconsistent" 4)
  let request : List (String × Json) :=
    [("agent", "ex:ada"), ("action", "ex:read"), ("target", "ex:payroll"), ("purpose", "ex:review")]
  let deny ← sameAsCli "policy_decide: deny" "policy_decide"
    ([("policies", Json.str (ex pg "policies.ttl")), ("data", Json.str (ex pg "data.nt")),
      ("deny", Json.str (ex pg "payroll-deny.json"))] ++ request)
    Policy.Cli.run ["decide", "--policies", ex pg "policies.ttl", "--data", ex pg "data.nt",
      "--agent", "ex:ada", "--action", "ex:read", "--target", "ex:payroll", "--purpose", "ex:review",
      "--deny", ex pg "payroll-deny.json"]
    (fun code j => code == 5 && get j ["decision"] == "deny" && get j ["verdict"] == "refuted")
  let notDecided ← sameAsCli "policy_decide: not decided" "policy_decide"
    ([("policies", Json.str (ex pg "policies.ttl")), ("data", Json.str (ex pg "data.nt"))] ++ request)
    Policy.Cli.run ["decide", "--policies", ex pg "policies.ttl", "--data", ex pg "data.nt",
      "--agent", "ex:ada", "--action", "ex:read", "--target", "ex:payroll", "--purpose", "ex:review"]
    (fun code j => code == 1 && get j ["verdict"] == "unknown")
  return checkProven ++ checkTampered ++ checkClash ++ checkMemory ++ countermodel ++ forged ++
    impact ++ entailProven ++ entailRefuted ++ entailUnknown ++ validate ++ validateOk ++ query ++
    construct ++ gate ++ gateInconsistent ++ deny ++ notDecided

-- @tg: verifies:: [[openspec:mcp-server#Tool results#Refuted and rejected are not tool errors]] {level: integration}
def notErrors : IO (List String) := do
  let r ← send (call 30 "check_countermodel" [("data", ex "countermodels" "pets.nt"),
    ("query", ex "countermodels" "query-tom-dog.nt"), ("countermodel", ex "countermodels" "tom-dog.json")])
  let v ← send (call 31 "validate" [("data", ex "shacl-employees" "invalid.ttl"),
    ("shapes", ex "shacl-employees" "shapes.ttl")])
  return expect "refuted is a result" (get r ["result", "isError"] == Json.bool false &&
      get r ["result", "structuredContent", "verdict"] == "refuted") r.compress ++
    expect "rejected is a result" (get v ["result", "isError"] == Json.bool false &&
      get v ["result", "structuredContent", "verdict"] == "rejected") v.compress

-- @tg: verifies:: [[openspec:mcp-server#Tool results#An input error is a tool error]] {level: integration}
def inputError : IO (List String) := do
  let r ← send (call 32 "check" [("data", "no-such-file.nt"), ("query", ex "certificate-check" "query-kurt-person.nt"),
    ("cert", ex "certificate-check" "kurt-person.json")])
  let q ← send (call 33 "query" [("location", ex "sparql-library" "library.ttl"), ("query", "SELECT WHERE")])
  let s ← send (call 34 "validate" [("data", "no-such-file.ttl"), ("shapes", ex "shacl-employees" "shapes.ttl")])
  return [r, q, s].flatMap fun r =>
    expect "input error" (get r ["result", "isError"] == Json.bool true &&
      get r ["result", "structuredContent", "verdict"] == "input-error" &&
      get r ["result", "structuredContent", "exit"] == (3 : Nat)) r.compress

/-- Evidence written by `entail` is accepted by `check`: the two tools compose. -/
def entailThenCheck : IO (List String) := do
  IO.FS.createDirAll ".lake/mcp-tests"
  let ev := ".lake/mcp-tests/kurt-person.json"
  let cc := "certificate-check"
  let e ← send (call 40 "entail" [("data", ex cc "university.nt"), ("query", ex cc "query-kurt-person.nt"),
    ("evidence", ev)])
  let c ← send (call 41 "check" [("data", ex cc "university.nt"), ("query", ex cc "query-kurt-person.nt"),
    ("cert", ev)])
  return expect "entail writes evidence" (get e ["result", "structuredContent", "emitted"] == Json.str ev) e.compress ++
    expect "check accepts it" (get c ["result", "structuredContent", "verdict"] == "proven" &&
      get c ["result", "structuredContent", "bound"] == Json.bool true) c.compress

-- @tg: verifies:: [[openspec:mcp-server#JSON-RPC over stdio#A session writes one line per request]] {level: e2e}
def session : IO (List String) := do
  let lines := [
    request 1 "initialize" (Json.mkObj [("protocolVersion", "2025-06-18")]),
    "{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\"}",
    "",
    request 2 "tools/list" (Json.mkObj []),
    call 3 "check" [("data", ex "certificate-check" "university.nt"),
      ("query", ex "certificate-check" "query-kurt-person.nt"), ("cert", ex "certificate-check" "kurt-person.json")],
    "not json",
    request 4 "ping" (Json.mkObj [])]
  let input ← IO.mkRef ({ data := String.toUTF8 (String.join (lines.map (· ++ "\n"))) } : IO.FS.Stream.Buffer)
  let output ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  Mcp.serve (IO.FS.Stream.ofBuffer input) (IO.FS.Stream.ofBuffer output)
  let text := String.fromUTF8! (← output.get).data
  let outLines := (text.splitOn "\n").filter (· ≠ "")
  let msgs := outLines.filterMap fun l => (Json.parse l).toOption
  let ids := msgs.map (get · ["id"])
  return expect "session" (text.endsWith "\n" && msgs.length == outLines.length &&
    msgs.all (get · ["jsonrpc"] == "2.0") &&
    ids == [toJson (1 : Nat), toJson (2 : Nat), toJson (3 : Nat), Json.null, toJson (4 : Nat)]) text

-- @tg: verifies:: [[openspec:domain-rules#Domain rules option#The MCP tools take axioms]] {level: e2e}
/-- `entail`, `check` and `policy_decide` with `axioms`: the result is the command line's, with
the `_under` theorem and the rules listed. -/
def axiomsTools : IO (List String) := do
  let dr := "domain-rules"
  let rules := ex dr "rules.n3"
  let req := ["--agent", "ex:alice", "--action", "ex:read", "--target", "ex:spec42", "--purpose", "ex:review"]
  let underThm (thm : String) : UInt32 → Json → Bool := fun _ j =>
    get j ["theorem"] == Json.str thm && get j ["axioms", "count"] == toJson (2 : Nat)
  let entail ← sameAsCli "entail: axioms" "entail"
    [("data", ex dr "data.nt"), ("query", ex dr "alice-reads.nt"), ("axioms", rules)]
    Decide.Cli.run ["--data", ex dr "data.nt", "--query", ex dr "alice-reads.nt", "--axioms", rules]
    fun c j => verdictIs "proven" 0 c j && underThm "checkQuery_sound_under" c j
  let check ← sameAsCli "check: axioms" "check"
    [("data", ex dr "data.nt"), ("query", ex dr "alice-reads.nt"), ("cert", ex dr "alice-reads.json"),
     ("axioms", rules)]
    Check.Cli.run ["--data", ex dr "data.nt", "--query", ex dr "alice-reads.nt", "--cert",
      ex dr "alice-reads.json", "--axioms", rules]
    fun c j => verdictIs "proven" 0 c j && underThm "checkQuery_sound_under" c j
  let policy ← sameAsCli "policy_decide: axioms" "policy_decide"
    [("policies", ex dr "policies.ttl"), ("data", ex dr "data.nt"), ("agent", "ex:alice"),
     ("action", "ex:read"), ("target", "ex:spec42"), ("purpose", "ex:review"),
     ("permit", ex dr "alice-permit.json"), ("absence", ex dr "alice-absence.json"), ("axioms", rules)]
    Policy.Cli.run (["decide", "--policies", ex dr "policies.ttl", "--data", ex dr "data.nt"] ++ req ++
      ["--permit", ex dr "alice-permit.json", "--absence", ex dr "alice-absence.json", "--axioms", rules])
    fun c j => c == 0 && underThm "decide_permit_sound_under" c j
  let mapped := Mcp.entailTool.args (Json.mkObj [("data", "d.nt"), ("query", "q.nt"), ("axioms", "r.n3")])
  return entail ++ check ++ policy ++
    expect "axioms argument" (mapped.toOption == some ["--data", "d.nt", "--query", "q.nt",
      "--axioms", "r.n3", "--json"]) s!"{mapped.toOption}"

-- @tg: verifies:: [[openspec:sparql-entailment#Regime command line#The MCP tool and the wrappers take a regime]] {level: e2e}
-- @tg: verifies:: [[openspec:mcp-server#Argument mapping#A query regime becomes a flag]] {level: unit}
/-- `query` with `regime` and `axioms`: the result is the command line's, with the regime, the
closure size, the theorem and the completeness flag. -/
def regimeQuery : IO (List String) := do
  let se := "sparql-entailment"
  let dr := "domain-rules"
  let q := "PREFIX ex: <http://example.org/campus#> SELECT ?x WHERE { ?x a ex:Person MINUS { ?x a ex:Staff } } ORDER BY ?x"
  let rdfs ← sameAsCli "query: rdfs regime" "query"
    [("location", ex se "campus.ttl"), ("query", Json.str q), ("regime", "rdfs")]
    SparqlEntail.runCommand ["query", "--location", ex se "campus.ttl", "--query", q, "--regime", "rdfs"]
    fun c j => verdictIs "proven" 0 c j && get j ["theorem"] == "regimeRows_answer" &&
      get j ["regime"] == "rdfs" && get j ["complete"] == Json.bool true
  let mq := "PREFIX ex: <http://example.org/> SELECT ?x ?d WHERE { ?x ex:mayRead ?d }"
  let rules ← sameAsCli "query: domain rules" "query"
    [("location", ex dr "data.nt"), ("query", Json.str mq), ("regime", "rdfs"), ("axioms", ex dr "rules.n3")]
    SparqlEntail.runCommand ["query", "--location", ex dr "data.nt", "--query", mq, "--regime", "rdfs",
      "--axioms", ex dr "rules.n3"]
    fun c j => verdictIs "proven" 0 c j && get j ["complete"] == Json.bool false &&
      get j ["axioms", "count"] == toJson (2 : Nat)
  let mapped := Mcp.queryTool.args (Json.mkObj [("location", "d.ttl"), ("query", "ASK {}"),
    ("regime", "rdf"), ("axioms", "r.n3")])
  return rdfs ++ rules ++
    expect "regime argument" (mapped.toOption == some ["query", "--location", "d.ttl", "--query", "ASK {}",
      "--regime", "rdf", "--axioms", "r.n3", "--json"]) s!"{mapped.toOption}"

-- @tg: verifies:: [[openspec:mcp-server#Explain tool#The explanation is the command line's]] {level: e2e}
-- @tg: verifies:: [[openspec:mcp-server#Explain tool#A rejected certificate is not a tool error]] {level: e2e}
-- @tg: verifies:: [[openspec:mcp-server#Argument mapping#Minimize becomes a flag]] {level: unit}
/-- `explain` and `check` with `minimize`: the result is the command line's; a rejected
certificate gives a null explanation and is not a tool error. -/
def explainTools : IO (List String) := do
  let xp := "explanations"
  let dr := "domain-rules"
  let chain ← sameAsCli "explain: chain" "explain"
    [("data", ex xp "chain.nt"), ("query", ex xp "query-ada-agent.nt"), ("cert", ex xp "ada-agent.json")]
    Check.Cli.run ["--explain", "--data", ex xp "chain.nt", "--query", ex xp "query-ada-agent.nt",
      "--cert", ex xp "ada-agent.json"]
    fun c j => verdictIs "proven" 0 c j && get j ["explanation", "nodes", "after"] == toJson (9 : Nat) &&
      get j ["theorem"] == "checkQuery_sound"
  let rules ← sameAsCli "explain: domain rules" "explain"
    [("data", ex dr "data.nt"), ("query", ex dr "alice-reads.nt"), ("cert", ex dr "alice-reads.json"),
     ("axioms", ex dr "rules.n3")]
    Check.Cli.run ["--explain", "--data", ex dr "data.nt", "--query", ex dr "alice-reads.nt",
      "--cert", ex dr "alice-reads.json", "--axioms", ex dr "rules.n3"]
    fun c j => verdictIs "proven" 0 c j &&
      get j ["explanation", "assumptions"] == Json.arr #["nda-holder", "nda-holder-reads-design-docs"]
  let tampered ← sameAsCli "explain: tampered" "explain"
    [("data", ex xp "chain.nt"), ("query", ex xp "query-ada-agent.nt"), ("cert", ex xp "ada-agent-tampered.json")]
    Check.Cli.run ["--explain", "--data", ex xp "chain.nt", "--query", ex xp "query-ada-agent.nt",
      "--cert", ex xp "ada-agent-tampered.json"]
    fun c j => verdictIs "rejected" 2 c j && get j ["explanation"] == Json.null
  let refuted ← sameAsCli "explain: refuted" "explain"
    [("data", ex dr "data.nt"), ("query", ex dr "dave-reads.nt"), ("countermodel", ex dr "dave-reads.json"),
     ("axioms", ex dr "rules.n3")]
    Check.Cli.run ["--explain", "--data", ex dr "data.nt", "--query", ex dr "dave-reads.nt",
      "--countermodel", ex dr "dave-reads.json", "--axioms", ex dr "rules.n3"]
    fun c j => verdictIs "refuted" 5 c j &&
      ((get j ["explanation", "falseInModel"]).getArr?.toOption.map (·.size)) == some 1
  let minimized ← sameAsCli "check: minimize" "check"
    [("data", ex xp "chain.nt"), ("query", ex xp "query-ada-agent.nt"), ("cert", ex xp "ada-agent-padded.json"),
     ("minimize", Json.bool true)]
    Check.Cli.run ["--data", ex xp "chain.nt", "--query", ex xp "query-ada-agent.nt",
      "--cert", ex xp "ada-agent-padded.json", "--minimize"]
    fun c j => verdictIs "proven" 0 c j && get j ["minimized", "before"] == toJson (12 : Nat) &&
      get j ["minimized", "after"] == toJson (9 : Nat)
  let mapped := Mcp.checkTool.args (Json.mkObj [("data", "d.nt"), ("cert", "c.json"),
    ("minimize", Json.bool true), ("out", "m.json")])
  let unmapped := Mcp.checkTool.args (Json.mkObj [("data", "d.nt"), ("cert", "c.json"),
    ("minimize", Json.bool false)])
  let explainArgs := Mcp.explainTool.args (Json.mkObj [("data", "d.nt"), ("cert", "c.json")])
  let badFlag ← send (call 21 "check" [("data", "d.nt"), ("cert", "c.json"), ("minimize", "yes")])
  return chain ++ rules ++ tampered ++ refuted ++ minimized ++
    expect "minimize argument" (mapped.toOption == some ["--data", "d.nt", "--cert", "c.json",
      "--minimize", "--out", "m.json", "--json"]) s!"{mapped.toOption}" ++
    expect "minimize false" (unmapped.toOption == some ["--data", "d.nt", "--cert", "c.json", "--json"])
      s!"{unmapped.toOption}" ++
    expect "explain arguments" (explainArgs.toOption == some ["--explain", "--data", "d.nt", "--cert",
      "c.json", "--json"]) s!"{explainArgs.toOption}" ++
    expect "a Boolean argument" (errorCode badFlag == some (-32602)) badFlag.compress

def main : IO UInt32 := do
  let fails := (← initializeEcho) ++ (← initializeFallback) ++ (← ping) ++ (← notification) ++
    (← malformed) ++ (← unknownMethod) ++ (← toolsList) ++ (← argumentMapping) ++
    (← badArguments) ++ (← everyTool) ++ (← notErrors) ++ (← inputError) ++
    (← entailThenCheck) ++ (← session) ++ (← axiomsTools) ++ (← regimeQuery) ++ (← explainTools)
  for f in fails do IO.eprintln s!"FAIL {f}"
  IO.println (if fails.isEmpty then "leanrdf-mcp tests: ok" else s!"leanrdf-mcp tests: {fails.length} failure(s)")
  return if fails.isEmpty then 0 else 1
