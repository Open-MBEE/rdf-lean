import LeanRDFMcp.Tools

/-!
# The server

The Model Context Protocol over stdio: JSON-RPC 2.0, one message per line. `handle` answers
one message (`none` for a notification or a response), `handleLine` one line of input, and
`serve` reads lines until the end of the input and writes each answer as one line. Nothing but
protocol messages goes to the output stream; `serve` writes no logs.

Methods: `initialize`, `notifications/initialized` (no answer, as every notification), `ping`,
`tools/list` and `tools/call`. An unknown method is -32601, a line that is not JSON -32700, a
message that is not a request -32600, and bad parameters (an unknown tool, a missing or
ill-typed argument) -32602.

A `tools/call` runs the tool's command line in-process (`Tool.run`) and returns its output as
the text content and, parsed, as `structuredContent`; `isError` is true only for exit code 3,
an input error. Every verdict, and the theorem it names, is the command line's.
-/

namespace LeanRDF.Mcp

open Lean (Json)

/-- The protocol version answered when the client asks for one the server does not know. -/
def protocolVersion : String := "2025-06-18"

/-- The protocol versions the server speaks: the client's is echoed when it is one of them. -/
def supportedVersions : List String := ["2025-06-18", "2025-03-26", "2024-11-05"]

/-- The server's name. -/
def serverName : String := "leanrdf-mcp"

/-! ## JSON-RPC messages -/

/-- A result. -/
def response (id : Json) (result : Json) : Json :=
  Json.mkObj [("jsonrpc", "2.0"), ("id", id), ("result", result)]

/-- An error. -/
def errorResponse (id : Json) (code : Int) (message : String) : Json :=
  Json.mkObj [("jsonrpc", "2.0"), ("id", id),
    ("error", Json.mkObj [("code", Lean.toJson code), ("message", Json.str message)])]

def parseError : Int := -32700
def invalidRequest : Int := -32600
def methodNotFound : Int := -32601
def invalidParams : Int := -32602
def internalError : Int := -32603

/-! ## Methods -/

-- @tg: implements:: [[openspec:mcp-server#Initialization]]
/-- The result of `initialize`: the client's protocol version when the server speaks it,
otherwise `protocolVersion`; the tools capability; the server's name and the release. -/
def initializeResult (params : Json) : Json :=
  let asked := (params.getObjValAs? String "protocolVersion").toOption
  let v := match asked with
    | some a => if supportedVersions.contains a then a else protocolVersion
    | none => protocolVersion
  Json.mkObj [
    ("protocolVersion", Json.str v),
    ("capabilities", Json.mkObj [("tools", Json.mkObj [])]),
    ("serverInfo", Json.mkObj [("name", Json.str serverName), ("title", "LeanRDF"),
      ("version", Json.str LeanRDF.release)]),
    ("instructions", Json.str ("LeanRDF's checkers as tools. Each result is the JSON verdict of a LeanRDF command line: " ++
      "proven, unknown, rejected, input-error, inconsistent or refuted, with the theorem it stands for. " ++
      "unknown never means refuted, and rejected evidence proves nothing. File arguments are paths relative to the server's working directory."))]

/-- The result of `tools/list`. -/
def toolsListResult : Json :=
  Json.mkObj [("tools", Json.arr (tools.map Tool.toJson).toArray)]

-- @tg: implements:: [[openspec:mcp-server#Tool results]]
/-- A tool result from a command line's exit code and output: the output as text, and parsed
as `structuredContent` when it is a JSON object; `isError` for exit code 3 only, or when the
output is not a JSON object (which the command lines never print with `--json`). -/
def toolResult (code : UInt32) (out : String) : Json :=
  let content := ("content", Json.arr #[Json.mkObj [("type", "text"), ("text", Json.str out)]])
  match Json.parse out with
  | .ok j@(.obj _) =>
    Json.mkObj [content, ("structuredContent", j), ("isError", Json.bool (code == 3))]
  | _ => Json.mkObj [content, ("isError", Json.bool true)]

-- @tg: implements:: [[openspec:mcp-server#Tool results]] {note: "callTool"}
/-- Answer `tools/call`: find the tool, map the arguments, run the command line. -/
def callTool (id params : Json) : IO Json := do
  let some name := (params.getObjValAs? String "name").toOption
    | return errorResponse id invalidParams "tools/call: params.name must be a string"
  let some t := findTool? name
    | return errorResponse id invalidParams s!"Unknown tool: {name}"
  let arguments := match params.getObjVal? "arguments" with
    | .ok .null | .error _ => Json.mkObj []
    | .ok a => a
  match t.args arguments with
  | .error e => return errorResponse id invalidParams e
  | .ok args =>
    try
      let (code, out) ← t.run args
      return response id (toolResult code out)
    catch e =>
      return errorResponse id internalError s!"{name}: {e}"

-- @tg: implements:: [[openspec:mcp-server#JSON-RPC over stdio]]
/-- Answer one message: `none` for a notification or a response from the client. -/
def handle (msg : Json) : IO (Option Json) := do
  let .obj _ := msg
    | return some (errorResponse .null invalidRequest
        (match msg with
         | .arr _ => "Invalid Request: batches are not supported"
         | _ => "Invalid Request: expected an object"))
  let id? := (msg.getObjVal? "id").toOption
  let some method := (msg.getObjValAs? String "method").toOption
    | -- a response to the server (it sends no requests), or not a request
      if (msg.getObjVal? "result").isOk || (msg.getObjVal? "error").isOk then return none
      else return some (errorResponse (id?.getD .null) invalidRequest "Invalid Request: no method")
  unless (msg.getObjValAs? String "jsonrpc").toOption == some "2.0" do
    return some (errorResponse (id?.getD .null) invalidRequest "Invalid Request: jsonrpc must be \"2.0\"")
  -- a notification gets no answer, whatever its method
  let some id := id? | return none
  let params := match msg.getObjVal? "params" with
    | .ok p => p
    | .error _ => Json.mkObj []
  match method with
  | "initialize" => return some (response id (initializeResult params))
  | "ping" => return some (response id (Json.mkObj []))
  | "tools/list" => return some (response id toolsListResult)
  | "tools/call" => return some (← callTool id params)
  | m => return some (errorResponse id methodNotFound s!"Method not found: {m}")

/-- Answer one line of input: `none` for a blank line and for a message that gets no
answer; a line that is not JSON is -32700. -/
def handleLine (line : String) : IO (Option String) := do
  let line := line.trimAscii.toString
  if line.isEmpty then return none
  match Json.parse line with
  | .error e => return some (errorResponse .null parseError s!"Parse error: {e}").compress
  | .ok msg => return (← handle msg).map (·.compress)

/-- Read messages from `input` until it ends, and write each answer to `output` as one line. -/
partial def serve (input output : IO.FS.Stream) : IO Unit := do
  let line ← input.getLine
  if line.isEmpty then return
  if let some out ← handleLine line then
    output.putStrLn out
    output.flush
  serve input output

end LeanRDF.Mcp
