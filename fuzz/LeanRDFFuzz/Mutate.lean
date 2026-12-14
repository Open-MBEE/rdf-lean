import LeanRDFFuzz.Rng
import LeanRDFFuzz.Format

/-!
# Mutators

Mutations of a text by characters, by tokens and by lines, and of bytes, for certificates.
They turn the W3C test files under `Tests/data/` and `sparql/SparqlTests/data/`, the generated
documents and the recorded certificates into inputs the grammar generators would not produce.

The W3C files are listed by `seedFiles`, sorted by path, so that a case picks the same file on
every machine.
-/

namespace LeanRDF.Fuzz.Mutate

open Gen

/-- Characters that matter to the RDF and SPARQL grammars. -/
def interesting : List Char :=
  ['<', '>', '"', '\'', '\\', '{', '}', '[', ']', '(', ')', '.', ',', ';', ':', '@', '^', '_', '#',
   '~', '|', '?', '$', '\n', '\r', '\t', ' ', 'a', '0', 'é', '\u0000', '-', '%', '+', '=', '&', '/']

/-- Snippets inserted whole. -/
def snippets : List String :=
  ["<<(", ")>>", "<<", ">>", "{|", "|}", "\"\"\"", "'''", "^^", "@en", "--ltr", "\\u00", "_:", "[]",
   "()", "GRAPH", "PREFIX", "@prefix", "BASE", "VERSION", "a", " ~ ", "<http://e/x>", "rdf:", "<!--",
   "]]>", "&amp;", "rdf:parseType=\"Triple\"", "FILTER", "OPTIONAL", "SELECT", "*", "+", "?x", "FROM"]

/-- One character-level edit. -/
def charEdit (cs : Array Char) : Gen (Array Char) := do
  let n := cs.size
  let i ← below (n + 1)
  oneOf ("byte", 3, do return cs.eraseIdxIfInBounds i)
    [("byte", 3, do return cs.insertIdxIfInBounds i (← pick interesting)),
     ("byte", 3, do
        if i < n then return cs.set! i (← pick interesting) else return cs.push (← pick interesting)),
     ("byte", 2, do return insertManyAt cs i (← pick snippets).toList.toArray),
     ("byte", 1, do
        let len ← range 1 8
        return insertManyAt cs i (cs.extract i (i + len))),
     ("byte", 1, do return cs.extract 0 i)]
where
  insertManyAt (cs : Array Char) (i : Nat) (xs : Array Char) : Array Char :=
    cs.extract 0 i ++ xs ++ cs.extract i cs.size

/-- Split at whitespace, keeping it as tokens of its own. -/
def tokens (s : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut cur := ""
  let mut curWs := false
  for c in s.toList do
    let w := c.isWhitespace
    if cur.isEmpty then
      cur := c.toString; curWs := w
    else if w == curWs then cur := cur.push c
    else
      out := out.push cur; cur := c.toString; curWs := w
  if !cur.isEmpty then out := out.push cur
  return out.toList

/-- One edit of a list: drop, duplicate or swap. -/
def listEdit {α : Type} [Inhabited α] (xs : List α) : Gen (List α) := do
  if xs.isEmpty then return xs
  let i ← below xs.length
  let j ← below xs.length
  oneOf ("token", 3, do return xs.eraseIdx i)
    [("token", 2, do return xs.insertIdx i xs[i]!),
     ("token", 2, do return (xs.set i xs[j]!).set j xs[i]!)]

/-- One to three mutations of a text, by characters, tokens or lines. -/
def text (s : String) : Gen String := do
  let mut s := s
  for _ in [0:(← range 1 3)] do
    s ← oneOf ("byte", 4, do return String.ofList (← charEdit s.toList.toArray).toList)
      [("token", 2, do return String.join (← listEdit (tokens s))),
       ("line", 2, do return "\n".intercalate (← listEdit (s.splitOn "\n")))]
  return s

/-- Bytes that matter to JSON and to UTF-8. -/
def jsonBytes : List UInt8 :=
  "{}[]\",:0123456789eE+-. \\tnfu".toList.map (·.toNat.toUInt8) ++ [0x00, 0x0A, 0x7F, 0x80, 0xC3, 0xFF, 0xEF, 0xBB]

/-- Byte snippets for JSON. -/
def jsonSnippets : List String :=
  ["NaN", "Infinity", "-Infinity", "\"version\": 1, ", "\"goals\": [0], ", "\"nodes\": [], ", "1e400",
   "-0", "0.0", "true", "null", "\\u0000", "\\ud800", "\"", "[[[[", "]]", "{\"a\":1}", ",", "é"]

/-- One to three byte mutations of a certificate. -/
def bytes (b : ByteArray) : Gen ByteArray := do
  let mut a := b.toList.toArray
  for _ in [0:(← range 1 3)] do
    let n := a.size
    let i ← below (n + 1)
    a ← oneOf ("byte", 3, do return a.eraseIdxIfInBounds i)
      [("byte", 3, do return a.insertIdxIfInBounds i (← pick jsonBytes)),
       ("byte", 3, do if i < n then return a.set! i (← pick jsonBytes) else return a),
       ("byte", 2, do
          let s := (← pick jsonSnippets).toUTF8.toList.toArray
          return a.extract 0 i ++ s ++ a.extract i a.size),
       ("byte", 1, do
          let len ← range 1 16
          return a.extract 0 i ++ a.extract i (i + len) ++ a.extract i a.size),
       ("byte", 1, do return a.extract 0 i)]
  return ⟨a⟩

/-- The extensions of a format's W3C seed files. -/
def seedExtensions : Fmt → List String
  | .nt => ["nt"] | .nq => ["nq"] | .ttl => ["ttl"] | .trig => ["trig"] | .rdf => ["rdf"]
  | .rq => ["rq"]

/-- The directories W3C seed files are read from, under the repository root. -/
def seedDirs : Fmt → List String
  | .rq => ["sparql/SparqlTests/data"]
  | _ => ["Tests/data"]

/-- The largest seed file read, in bytes: larger files make slow cases. -/
def maxSeedSize : Nat := 4096

/-- The W3C files a format's mutated cases start from, sorted by path. -/
def seedFiles (root : System.FilePath) (f : Fmt) : IO (Array System.FilePath) := do
  let mut out : Array System.FilePath := #[]
  for d in seedDirs f do
    let dir := root / d
    unless ← dir.pathExists do continue
    for p in ← dir.walkDir do
      if (seedExtensions f).any (p.extension == some ·) then
        let size := (← p.metadata).byteSize
        if size.toNat ≤ maxSeedSize then out := out.push p
  return out.qsort (fun a b => a.toString < b.toString)

end LeanRDF.Fuzz.Mutate
