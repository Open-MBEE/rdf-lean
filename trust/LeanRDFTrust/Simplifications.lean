import Lean.Data.Json

/-!
# The simplifications

The knowing departures from the W3C texts, read from `tg.md/simplifications.md`: one entry per
`##` section, with its `impact::` and `source::` lines, so an auditor sees what the theorems do
not cover next to the theorems.
-/

namespace LeanRDF.Trust

open Lean

structure Simplification where
  title : String
  impact : String
  source : String
  deriving Inhabited, Repr, BEq

/-- The `- key:: value` line of a section, if any. -/
def edgeValue? (lines : List String) (key : String) : Option String :=
  lines.findSome? fun l =>
    let t := l.trimAscii.toString
    let pre := s!"- {key}::"
    if t.startsWith pre then some (t.drop pre.length).trimAscii.toString else none

/-- Every `##` section of the file with its impact and source. -/
def parseSimplifications (src : String) : Array Simplification := Id.run do
  let mut out := #[]
  let mut cur : Option (String × List String) := none
  for l in src.splitOn "\n" ++ ["## "] do
    if l.startsWith "## " then
      if let some (title, body) := cur then
        if !title.isEmpty then
          out := out.push { title, impact := (edgeValue? body "impact").getD "",
                            source := (edgeValue? body "source").getD "" }
      cur := some ((l.drop 3).trimAscii.toString, [])
    else if let some (t, body) := cur then
      cur := some (t, l :: body)
  return out

def Simplification.toJson (s : Simplification) : Json :=
  Json.mkObj [("title", s.title), ("impact", s.impact), ("source", s.source)]

end LeanRDF.Trust
