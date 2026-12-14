import LeanRDF

/-!
# Formats

The formats the fuzzer generates, their file extensions and LeanRDF's parser for each.
-/

namespace LeanRDF.Fuzz

/-- A format of the fuzzer: five RDF syntaxes and SPARQL queries. -/
inductive Fmt where
  | nt | nq | ttl | trig | rdf | rq
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Fmt

/-- The document formats, in order. -/
def docs : List Fmt := [.nt, .nq, .ttl, .trig, .rdf]

/-- Every format, in order. -/
def all : List Fmt := docs ++ [.rq]

/-- The name on the command line, which is also the file extension. -/
def name : Fmt → String
  | .nt => "nt" | .nq => "nq" | .ttl => "ttl" | .trig => "trig" | .rdf => "rdf" | .rq => "rq"

instance : ToString Fmt := ⟨name⟩

/-- Read a format name. -/
def ofName? (s : String) : Option Fmt := all.find? (·.name == s)

/-- The salt that keeps the cases of different formats apart under one seed. -/
def salt : Fmt → UInt64
  | .nt => 1 | .nq => 2 | .ttl => 3 | .trig => 4 | .rdf => 5 | .rq => 6

end Fmt

/-- Parse a document with LeanRDF: its quads, or the positioned error. Turtle, TriG and RDF/XML
get the empty base, as oxilite does when it loads a file. -/
def parseDoc (f : Fmt) (src : String) : Except NTriples.ParseError (Array Quad) :=
  match f with
  | .nt => (NTriples.parseTriples src).map (·.map (Quad.ofTriple · none))
  | .nq => NTriples.parseQuads src
  | .ttl => (Turtle.parseTriples src "").map (·.map (Quad.ofTriple · none))
  | .trig => Turtle.parseTriG src ""
  | .rdf => (RdfXml.parseTriples src "").map (·.map (Quad.ofTriple · none))
  | .rq => .error ⟨1, 1, "not a document format"⟩

end LeanRDF.Fuzz
