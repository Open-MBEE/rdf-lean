import LeanRDFCheck.Cli
import LeanRDFDecide.Cli
import LeanRDFGate.Cli
import LeanRDFPolicy.Cli
import LeanRDFShacl
import LeanRDFSparql.Entail.Run

/-!
# The tools

Each tool is a command line of LeanRDF: a list of parameters, each mapped to one flag of that
command line, and the command line's `run`. `Tool.args` turns the `arguments` of a `tools/call`
into the command line's arguments, with `--json` last; `Tool.inputSchema` is the JSON Schema of
the same parameters, so the schema and the mapping cannot drift apart.

Nothing here decides anything: the verdicts, theorems and evidence are the command lines'.
Untrusted glue, like every command line.
-/

namespace LeanRDF.Mcp

open Lean (Json)

/-- What a parameter holds, and how it becomes arguments. -/
inductive Kind where
  /-- A file path, relative to the server's working directory. -/
  | path
  /-- A string. -/
  | text
  /-- One of the strings listed. -/
  | enum (values : List String)
  /-- A natural number. -/
  | nat
  /-- An integer. -/
  | int
  /-- An array of strings, each after its own flag (or each a positional argument when the
  parameter has no flag). -/
  | repeated
  /-- An array of strings, joined by commas after the flag. -/
  | joined
  /-- A Boolean: the flag alone when `true`, nothing when `false`. -/
  | flag
  deriving Inhabited

/-- One parameter of a tool. -/
structure Param where
  key : String
  /-- The flag, such as `--data`; `none` for positional arguments. -/
  flag : Option String
  kind : Kind
  required : Bool := false
  doc : String
  deriving Inhabited

/-- A tool: its name, its description, its parameters, the arguments that come before them
(a subcommand), and the command line's `run`. -/
structure Tool where
  name : String
  title : String
  description : String
  command : List String := []
  params : List Param
  run : List String → IO (UInt32 × String)

/-! ## The input schema -/

/-- The JSON Schema of one parameter. -/
def Param.schema (p : Param) : Json :=
  let desc := ("description", Json.str p.doc)
  let strings := Json.mkObj [("type", "string")]
  match p.kind with
  | .path | .text => Json.mkObj [("type", "string"), desc]
  | .enum vs => Json.mkObj [("type", "string"), ("enum", Json.arr (vs.map Json.str).toArray), desc]
  | .nat => Json.mkObj [("type", "integer"), ("minimum", (0 : Nat)), desc]
  | .int => Json.mkObj [("type", "integer"), desc]
  | .repeated =>
    Json.mkObj ([("type", Json.str "array"), ("items", strings), desc] ++
      (if p.required then [("minItems", Lean.toJson (1 : Nat))] else []))
  | .joined => Json.mkObj [("type", "array"), ("items", strings), ("minItems", (1 : Nat)), desc]
  | .flag => Json.mkObj [("type", "boolean"), desc]

/-- The JSON Schema of a tool's `arguments`: an object with exactly the tool's parameters. -/
def Tool.inputSchema (t : Tool) : Json :=
  Json.mkObj [
    ("type", "object"),
    ("properties", Json.mkObj (t.params.map fun p => (p.key, p.schema))),
    ("required", Json.arr ((t.params.filter (·.required)).map (Json.str ·.key)).toArray),
    ("additionalProperties", Json.bool false)]

/-- A tool as `tools/list` lists it. -/
def Tool.toJson (t : Tool) : Json :=
  Json.mkObj [("name", Json.str t.name), ("title", Json.str t.title),
    ("description", Json.str t.description), ("inputSchema", t.inputSchema)]

/-! ## From arguments to a command line -/

/-- The strings of an array argument. -/
private def strings (key : String) (v : Json) : Except String (List String) := do
  let a ← v.getArr? |>.mapError fun _ => s!"argument {key}: expected an array of strings"
  a.toList.mapM fun x => x.getStr? |>.mapError fun _ => s!"argument {key}: expected an array of strings"

/-- The arguments of one parameter, given its value. -/
def Param.toArgs (p : Param) (v : Json) : Except String (List String) := do
  let flag := p.flag.toList
  let str : Except String String :=
    v.getStr? |>.mapError fun _ => s!"argument {p.key}: expected a string"
  match p.kind with
  | .path | .text => return flag ++ [← str]
  | .enum vs =>
    let s ← str
    unless vs.contains s do throw s!"argument {p.key}: expected one of {", ".intercalate vs}, not {s}"
    return flag ++ [s]
  | .nat =>
    let n ← v.getNat? |>.mapError fun _ => s!"argument {p.key}: expected a natural number"
    return flag ++ [toString n]
  | .int =>
    let n ← v.getInt? |>.mapError fun _ => s!"argument {p.key}: expected an integer"
    return flag ++ [toString n]
  | .repeated =>
    let ss ← strings p.key v
    if p.required && ss.isEmpty then throw s!"argument {p.key}: expected at least one value"
    return ss.flatMap fun s => flag ++ [s]
  | .joined =>
    let ss ← strings p.key v
    if ss.isEmpty then throw s!"argument {p.key}: expected at least one value"
    return flag ++ [",".intercalate ss]
  | .flag =>
    let b ← v.getBool? |>.mapError fun _ => s!"argument {p.key}: expected a Boolean"
    return if b then flag else []

/-- The keys of a JSON object. -/
def objKeys : Json → List String
  | .obj kvs => kvs.toList.map (·.1)
  | _ => []

-- @tg: implements:: [[openspec:mcp-server#Argument mapping]]
/-- The command line of a call: the tool's subcommand, each parameter given in `arguments` as
its flags, in the order of the parameters, and `--json`. A missing required parameter, an
unknown key or a value of the wrong type is an error, which the server answers with -32602. -/
def Tool.args (t : Tool) (arguments : Json) : Except String (List String) := do
  match arguments with
  | .obj _ => pure ()
  | _ => throw "arguments: expected an object"
  for k in objKeys arguments do
    unless t.params.any (·.key == k) do throw s!"unknown argument {k} for {t.name}"
  let mut out := t.command
  for p in t.params do
    match arguments.getObjVal? p.key with
    | .ok .null | .error _ =>
      if p.required then throw s!"missing argument {p.key} for {t.name}"
    | .ok v => out := out ++ (← p.toArgs v)
  return out ++ ["--json"]

/-! ## The tools of LeanRDF -/

/-- The closing sentences of every description. -/
def verdictNote : String :=
  " Verdicts come from one vocabulary: proven, unknown, rejected, input-error, inconsistent, refuted (exit codes 0 to 5); `unknown` never means `refuted`. The result is the command line's JSON, unchanged; isError is set only for input-error (exit 3)."

private def regimeParam (values : List String) : Param :=
  { key := "regime", flag := some "--rules", kind := .enum values,
    doc := s!"The entailment regime: {", ".intercalate values}. Default rdfs." }

private def datatypesParam : Param :=
  { key := "datatypes", flag := some "--datatypes", kind := .joined,
    doc := "Recognized XSD datatypes (xsd:string, xsd:integer, xsd:decimal, xsd:boolean, xsd:dateTime): check modulo their values, under simple, rdf or rdfs." }

-- @tg: implements:: [[openspec:domain-rules#Domain rules option]]
/-- `axioms`: domain rules the verdict rests on (`--axioms`). -/
private def axiomsParam : Param :=
  { key := "axioms", flag := some "--axioms", kind := .path,
    doc := "Domain rules (an N3 rules file) the verdict is relative to: g ∪ R ⊨ q. The rules are trusted input, listed in the result's `axioms`; the theorem named is the _under one." }

/-- `check`: `leanrdf-check` on a certificate. -/
def checkTool : Tool where
  name := "check"
  title := "Check a certificate"
  description :=
    "Check a LeanRDF certificate with the verified checker of leanrdf-check, which never searches. " ++
    "proven (exit 0): the data entails the query under the regime, by the theorem named in `theorem` (such as checkQuery_sound). " ++
    "inconsistent (4): a clash certificate (checked without a query) was accepted, so the data has no model. " ++
    "rejected (2): the certificate was not accepted, which proves nothing about entailment either way. " ++
    "With `statements` (and `view`) in place of `data`, the data is the export of statement records and the certificate's citations are checked too." ++
    verdictNote
  params := [
    { key := "data", flag := some "--data", kind := .path,
      doc := "The data graph: N-Triples, or Turtle when the name ends in .ttl." },
    { key := "statements", flag := some "--statements", kind := .path,
      doc := "Statement records (JSON lines), in place of data, for a memory certificate." },
    { key := "view", flag := some "--view", kind := .text,
      doc := "With statements: now, asof:T or history, optionally followed by @MS. Default now." },
    { key := "valid_at", flag := some "--valid-at", kind := .int,
      doc := "With statements: a valid-time point in epoch milliseconds." },
    { key := "query", flag := some "--query", kind := .path,
      doc := "The query graph (N-Triples or .ttl); omitted for a clash certificate." },
    { key := "cert", flag := some "--cert", kind := .path, required := true,
      doc := "The certificate (JSON)." },
    regimeParam ["simple", "rdf", "rdfs", "owl", "el"],
    datatypesParam, axiomsParam,
    { key := "minimize", flag := some "--minimize", kind := .flag,
      doc := "Minimize an accepted certificate to the nodes the query (or the clash) depends on, renumbered, and check it again (minimize_accepted); the result's `minimized` gives the sizes before and after. Not with statements." },
    { key := "out", flag := some "--out", kind := .path,
      doc := "With minimize: write the minimized certificate to this path." }]
  run := Check.Cli.run

-- @tg: implements:: [[openspec:mcp-server#Explain tool]]
/-- `explain`: `leanrdf-check --explain`. -/
def explainTool : Tool where
  name := "explain"
  title := "Explain a verdict"
  description :=
    "Check a certificate with the verified checker of leanrdf-check and explain the verdict from it (leanrdf-check --explain). " ++
    "proven (exit 0) or inconsistent (4): `explanation` holds the derivation read off the accepted certificate, minimized to the nodes the query depends on: `steps` (each a node of the certificate: its conclusion, the rule, `kind` fact, rule or domain-rule, and its premises), `goals` (each query triple and the step that concludes it), and `assumptions` (the domain rules used, trusted input). " ++
    "Every step is a node the checker accepted (explain_faithful), so each conclusion is entailed by the theorem named in `theorem`; nothing in the explanation is written beside the certificate. " ++
    "refuted (5), with `countermodel`: `explanation.falseInModel` lists the ground query triples the accepted countermodel makes false. " ++
    "rejected (2): `explanation` is null; a rejected certificate explains nothing." ++
    verdictNote
  command := ["--explain"]
  params := [
    { key := "data", flag := some "--data", kind := .path, required := true,
      doc := "The data graph: N-Triples, or Turtle when the name ends in .ttl." },
    { key := "query", flag := some "--query", kind := .path,
      doc := "The query graph (N-Triples or .ttl); omitted for a clash certificate." },
    { key := "cert", flag := some "--cert", kind := .path,
      doc := "The certificate (JSON). One of cert and countermodel." },
    { key := "countermodel", flag := some "--countermodel", kind := .path,
      doc := "A countermodel (JSON), to explain a refutation under simple, rdf or rdfs." },
    regimeParam ["simple", "rdf", "rdfs", "owl", "el"],
    datatypesParam, axiomsParam]
  run := Check.Cli.run

/-- `check_countermodel`: `leanrdf-check --countermodel`. -/
def countermodelTool : Tool where
  name := "check_countermodel"
  title := "Check a countermodel"
  description :=
    "Check a countermodel with the verified model checker of leanrdf-check. " ++
    "refuted (exit 5): the data does NOT entail the query under simple, rdf or rdfs entailment, by the theorem named in the result. " ++
    "rejected (2): the countermodel was not accepted, which proves nothing." ++
    verdictNote
  params := [
    { key := "data", flag := some "--data", kind := .path, required := true,
      doc := "The data graph: N-Triples, or Turtle when the name ends in .ttl." },
    { key := "query", flag := some "--query", kind := .path, required := true,
      doc := "The query graph (N-Triples or .ttl)." },
    { key := "countermodel", flag := some "--countermodel", kind := .path, required := true,
      doc := "The countermodel (JSON)." },
    regimeParam ["simple", "rdf", "rdfs"],
    datatypesParam, axiomsParam]
  run := Check.Cli.run

/-- `impact`: `leanrdf-check impact`. -/
def impactTool : Tool where
  name := "impact"
  title := "Retraction impact on memory certificates"
  description :=
    "Say of each memory certificate whether a change of view of the statement records impacts it (leanrdf-check impact). " ++
    "holds: still accepted in the new view (unimpacted_checks_regime); impacted: a cited record is live in `from` and not in `to` (its eids are listed); " ++
    "unknown: the certificate is not strict, so nothing is claimed either way; rejected: not accepted in `from`. " ++
    "exit is 2 when a certificate is rejected, otherwise 0." ++
    verdictNote
  command := ["impact"]
  params := [
    { key := "statements", flag := some "--statements", kind := .path, required := true,
      doc := "Statement records (JSON lines)." },
    { key := "from", flag := some "--from", kind := .text, required := true,
      doc := "The view the certificates were checked in: now, asof:T or history, optionally @MS." },
    { key := "to", flag := some "--to", kind := .text, required := true,
      doc := "The new view." },
    regimeParam ["simple", "rdf", "rdfs", "owl", "el"],
    { key := "certificates", flag := none, kind := .repeated, required := true,
      doc := "The memory certificates (JSON paths)." }]
  run := Check.Cli.run

/-- `entail`: `leanrdf-decide`. -/
def entailTool : Tool where
  name := "entail"
  title := "Decide entailment"
  description :=
    "Decide whether the data entails the query under simple, rdf or rdfs entailment (leanrdf-decide), with evidence the verified checkers accept. " ++
    "proven (exit 0): entailed, with a certificate accepted by the checker (the theorem is named). " ++
    "refuted (5): not entailed, with a countermodel accepted by the model checker. " ++
    "inconsistent (4): the data has no model, by an accepted clash certificate. " ++
    "unknown (1): a resource limit was hit, or the input is outside the fragment on which the procedure is complete (`fragment`, `condition` and `reasonKind` say which); unknown is not a no. " ++
    "With `evidence`, the certificate or countermodel is written to that path with an envelope, for the check tools." ++
    verdictNote
  params := [
    { key := "data", flag := some "--data", kind := .path, required := true,
      doc := "The data graph: N-Triples, or Turtle when the name ends in .ttl." },
    { key := "query", flag := some "--query", kind := .path, required := true,
      doc := "The query graph (N-Triples or .ttl)." },
    regimeParam ["simple", "rdf", "rdfs"],
    { key := "evidence", flag := some "--evidence", kind := .path,
      doc := "Write the certificate or countermodel (version 2, with an envelope) to this path." },
    { key := "max_triples", flag := some "--max-triples", kind := .nat,
      doc := "The saturation limit. Default 4194304." },
    { key := "max_assignments", flag := some "--max-assignments", kind := .nat,
      doc := "The countermodel search limit. Default 1000000." },
    axiomsParam]
  run := Decide.Cli.run

/-- `validate`: `leanrdf-shacl validate`. -/
def validateTool : Tool where
  name := "validate"
  title := "Validate with SHACL"
  description :=
    "Validate a data graph against SHACL Core shapes (recursive shapes included) with the proven validator of leanrdf-shacl. " ++
    "proven (exit 0): the data conforms (validateSchema_conforms). " ++
    "rejected (exit 1): the data does not conform; each entry of `results` is a real violation (validateSchema_sound), and each entry of `undetermined` is a focus node whose typing is undetermined, neither proven to conform nor to violate (validateSchema_undetermined)." ++
    verdictNote
  command := ["validate"]
  params := [
    { key := "data", flag := some "--data", kind := .path, required := true,
      doc := "The data graph: N-Triples (.nt) or Turtle." },
    { key := "shapes", flag := some "--shapes", kind := .path, required := true,
      doc := "The shapes graph: N-Triples (.nt) or Turtle." }]
  run := Shacl.runCommand

/-- `query`: `leanrdf-sparql query`. -/
def queryTool : Tool where
  name := "query"
  title := "Run a SPARQL query"
  description :=
    "Run a SPARQL 1.1 query on an RDF file (N-Triples, N-Quads, Turtle, TriG or RDF/XML, by extension) with the proven reference evaluator of leanrdf-sparql. " ++
    "proven (exit 0): the rows are the answer of the SPARQL algebra over the query dataset (executeRows_answer); the parser, the query form and the result writers are untrusted. " ++
    "SELECT and ASK give SPARQL Query Results JSON in `results`, CONSTRUCT and DESCRIBE give N-Triples in `graph`. " ++
    "Without `regime` the query sees the asserted triples, with no entailment: a missing row is not a refutation. " ++
    "With `regime` rdf or rdfs (and optionally `axioms`), the query runs over the certified closure of the default graph (regimeRows_answer): every row is entailed (bgp_entailed). " ++
    "`complete` true means the closure holds every entailed triple over its vocabulary (bgp_complete), so MINUS, NOT EXISTS, OPTIONAL and aggregates are correct for the regime; " ++
    "`complete` false means the answer is relative to the closure (`incomplete` says why) and a missing row is not a refutation." ++
    verdictNote
  command := ["query"]
  params := [
    { key := "location", flag := some "--location", kind := .path, required := true,
      doc := "The RDF file to query; FROM <file:…> graphs are read from files, never from the network." },
    { key := "query", flag := some "--query", kind := .text, required := true,
      doc := "The SPARQL query text." },
    { key := "regime", flag := some "--regime", kind := .enum ["simple", "rdf", "rdfs"],
      doc := "The entailment regime: simple (plain matching), rdf or rdfs. Default: none, plain matching with the output of earlier versions." },
    { axiomsParam with
      doc := "Domain rules (an N3 rules file) added to the closure: the rows are entailed by g ∪ R. The rules are trusted input, listed in the result's `axioms`; the answer is then never marked complete." }]
  run := SparqlEntail.runCommand

/-- `gate`: `leanrdf-gate admit`. -/
def gateTool : Tool where
  name := "gate"
  title := "Admit a write to memory"
  description :=
    "Decide whether to admit a write to a statement-graph memory (leanrdf-gate admit); nothing is written, the new records are returned. " ++
    "proven (exit 0): admitted; the post-state conforms to the shapes and every derived triple has an accepted certificate (admit_conforms, admit_derived; admit_consistent under require-model). " ++
    "rejected (exit 1 for shapes or a missing model, 2 for a rejected certificate or model): each SHACL result is a real violation (reject_sound). " ++
    "inconsistent (4): a clash certificate was accepted on the post-state. " ++
    "`consistency: unknown` means that no model was checked, not that the post-state is inconsistent." ++
    verdictNote
  command := ["admit"]
  params := [
    { key := "store", flag := some "--store", kind := .path, required := true,
      doc := "The memory: statement records (JSON lines)." },
    { key := "add", flag := some "--add", kind := .path, required := true,
      doc := "The triples to add (N-Triples, or .ttl)." },
    { key := "remove", flag := some "--remove", kind := .path,
      doc := "The triples to retract (N-Triples, or .ttl)." },
    { key := "shapes", flag := some "--shapes", kind := .path, required := true,
      doc := "The shapes of the memory (SHACL)." },
    { key := "manifest", flag := some "--manifest", kind := .path,
      doc := "The derived triples and their certificates (JSON); certificate paths are relative to the manifest." },
    { key := "tx", flag := some "--tx", kind := .nat, required := true,
      doc := "The transaction number of the write." },
    { key := "first_eid", flag := some "--first-eid", kind := .nat, required := true,
      doc := "The first record id to assign." },
    { key := "policy", flag := some "--policy", kind := .enum ["default", "require-model"],
      doc := "require-model also needs a model of the post-state. Default default." },
    { key := "clash", flag := some "--clash", kind := .repeated,
      doc := "Clash certificates to check on the post-state." },
    { key := "clash_rules", flag := some "--clash-rules", kind := .enum ["rdfs", "owl", "el"],
      doc := "The rule set of the clash certificates. Default owl." },
    { key := "model", flag := some "--model", kind := .path,
      doc := "A model of the post-state (countermodel JSON), for require-model." }]
  run := Gate.Cli.run

/-- `policy_decide`: `leanrdf-policy decide`. -/
def policyTool : Tool where
  name := "policy_decide"
  title := "Decide a tool call against a policy"
  description :=
    "Decide whether an agent may make a tool call, against a policy base, on the evidence supplied (leanrdf-policy decide); it never searches (entail with `evidence` is a finder). " ++
    "decision permit (verdict proven, exit 0): a permission applies and no prohibition does (decide_permit_sound, permit_consistent). " ++
    "decision deny (verdict refuted, exit 5): a prohibition applies (decide_deny_sound). " ++
    "inconsistent (4): the decision graph has no model (decide_inconsistent_sound). " ++
    "decision not-decided (verdict unknown, exit 1): the evidence decides nothing; refuse the call, but it is neither a permit nor a deny. " ++
    "rejected (2): a checker rejected the evidence." ++
    verdictNote
  command := ["decide"]
  params := [
    { key := "policies", flag := some "--policies", kind := .path, required := true,
      doc := "The policy base (Turtle), checked against the policy shapes." },
    { key := "data", flag := some "--data", kind := .path, required := true,
      doc := "The data (N-Triples, or .ttl); it may not mention the policy vocabulary." },
    { key := "agent", flag := some "--agent", kind := .text, required := true,
      doc := "The agent: <iri>, an absolute IRI, or a prefixed name (pol:, rdf:, rdfs:, xsd:, ex: or a declared prefix)." },
    { key := "action", flag := some "--action", kind := .text, required := true, doc := "The action." },
    { key := "target", flag := some "--target", kind := .text, required := true, doc := "The target." },
    { key := "purpose", flag := some "--purpose", kind := .text, required := true, doc := "The purpose." },
    { key := "permit", flag := some "--permit", kind := .path,
      doc := "A certificate for the permission pattern." },
    { key := "absence", flag := some "--absence", kind := .path,
      doc := "A countermodel for the prohibition pattern." },
    { key := "deny", flag := some "--deny", kind := .path,
      doc := "A certificate for the prohibition pattern." },
    { key := "clash", flag := some "--clash", kind := .path,
      doc := "A clash certificate for the decision graph." },
    { key := "prefixes", flag := some "--prefix", kind := .repeated,
      doc := "Extra prefixes, each p=IRI." },
    axiomsParam]
  run := Policy.Cli.run

-- @tg: implements:: [[openspec:mcp-server#Tools]]
/-- The tools, in the order `tools/list` lists them. -/
def tools : List Tool :=
  [checkTool, countermodelTool, impactTool, entailTool, validateTool, queryTool, gateTool,
   policyTool, explainTool]

/-- The tool of a name. -/
def findTool? (name : String) : Option Tool := tools.find? (·.name == name)

end LeanRDF.Mcp
