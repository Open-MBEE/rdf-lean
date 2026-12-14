import LeanRDFFuzz.Rng

/-!
# Generators for SPARQL queries and their datasets

A query case is a small dataset, written as N-Quads, and a `SELECT` query over it. The queries
stay in the evaluator's fragment: basic graph patterns, property paths, `OPTIONAL`, `UNION`,
`MINUS`, `FILTER`, `GRAPH`, `VALUES`, `DISTINCT`, `GROUP BY` with `COUNT`, `ORDER BY` with
`LIMIT` and `OFFSET`, and, since `complete-sparql-datasets`, `FROM` and `FROM NAMED` naming
graphs of the dataset, which both engines resolve against the store.

Answers are compared as sequences under `ORDER BY`, so an ordered query orders by every
projected variable, and each of them is the subject of a plain triple pattern: its values are
IRIs, whose order every engine agrees on. Datasets with blank nodes get no `ORDER BY`.

Productions: `path`, `optional`, `union`, `minus`, `filter`, `graph`, `values`, `distinct`,
`aggregate`, `order`, `from`, `bnode`, `literal`.
-/

namespace LeanRDF.Fuzz.Sparql

open Gen

/-- The namespace of generated IRIs. -/
def ns : String := "http://e/"

/-- A dataset case: its N-Quads and whether it holds blank nodes. -/
structure Data where
  nquads : String
  bnodes : Bool

/-- Nodes, predicates and graph names. -/
def nodes : List String := ["a", "b", "c", "d", "e", "f"]
def preds : List String := ["p", "q", "r"]
def graphs : List String := ["g1", "g2"]

/-- An object of the dataset. -/
def dataObject (bn : Bool) : Gen String :=
  oneOf ("iri", 6, do return s!"<{ns}{← pick nodes}>")
    [("literal", 3, pick ["\"1\"^^<http://www.w3.org/2001/XMLSchema#integer>",
        "\"2\"^^<http://www.w3.org/2001/XMLSchema#integer>", "\"10\"^^<http://www.w3.org/2001/XMLSchema#integer>",
        "\"a\"@en", "\"b\"", "\"a\"", "\"1.5\"^^<http://www.w3.org/2001/XMLSchema#decimal>"]),
     ("bnode", if bn then 1 else 0, do return s!"_:b{← below 3}")]

/-- A dataset: a chain along `p` (for paths) and random quads, in the default graph and in
`g1` and `g2`. -/
def dataset : Gen Data := do
  let bn := !(← excluded "bnode") && (← chance 1 4)
  let mut lines : Array String := #[]
  let len ← range 1 4
  for i in [0:len] do
    lines := lines.push s!"<{ns}{nodes[i]!}> <{ns}p> <{ns}{nodes[i + 1]!}> ."
  for _ in [0:(← range 2 10)] do
    let s ← if bn && (← chance 1 5) then do pure s!"_:b{← below 3}" else do pure s!"<{ns}{← pick nodes}>"
    let g ← oneOf ("graph", 3, pure "") [("graph", 2, do return s!" <{ns}{← pick graphs}>")]
    lines := lines.push s!"{s} <{ns}{← pick preds}> {← dataObject bn}{g} ."
  return { nquads := "\n".intercalate lines.toList ++ "\n", bnodes := bn }

/-- What a pattern generator produced: its text, the variables it binds, and those that are
the subject of a plain triple pattern outside `OPTIONAL` and `UNION`. -/
structure Pat where
  text : String
  vars : List String
  subjVars : List String
  deriving Inhabited

/-- The variables of generated queries. -/
def vars : List String := ["x", "y", "z", "w"]

/-- A variable or a constant node. -/
def termPat (allowLit : Bool) : Gen (String × List String) := do
  oneOf ("var", 6, do let v ← pick vars; return (s!"?{v}", [v]))
    [("iri", 3, do return (s!"<{ns}{← pick nodes}>", [])),
     ("literal", if allowLit then 1 else 0, do return (← pick ["1", "\"a\"@en", "\"b\""], []))]

/-- A predicate: an IRI, sometimes a property path. -/
def predPat : Gen (String × Bool) := do
  let p ← pick preds
  oneOf ("iri", 8, do return (s!"<{ns}{p}>", false))
    [("path", 4, do
        let q ← pick preds
        let path ← pick [s!"<{ns}{p}>+", s!"<{ns}{p}>*", s!"<{ns}{p}>?", s!"<{ns}{p}>/<{ns}{q}>",
          s!"<{ns}{p}>|<{ns}{q}>", s!"^<{ns}{p}>", s!"!<{ns}{p}>", s!"!(<{ns}{p}>|^<{ns}{q}>)",
          s!"(<{ns}{p}>/<{ns}{q}>)*", s!"<{ns}{p}>+/<{ns}{q}>?"]
        return (path, true))]

/-- A triple pattern. -/
def triplePat : Gen Pat := do
  let (s, sv) ← termPat false
  let (p, isPath) ← predPat
  let (o, ov) ← termPat true
  return { text := s!"{s} {p} {o} .", vars := sv ++ ov, subjVars := if isPath then [] else sv }

/-- A filter expression over the variables `vs`. -/
def filterExpr (vs : List String) : Gen String := do
  let v ← if vs.isEmpty then pure "x" else pick vs
  let w ← if vs.isEmpty then pure "y" else pick vs
  let atom : Gen String := pick [s!"isIRI(?{v})", s!"BOUND(?{v})", s!"?{v} = <{ns}a>", s!"?{v} != ?{w}",
    s!"?{v} > 1", s!"?{v} + 1 >= 3", s!"lang(?{v}) = \"en\"", s!"STR(?{v}) = \"a\"",
    s!"regex(STR(?{v}), \"^h\")", s!"isLiteral(?{v})", s!"COALESCE(?{v}, 0) < 5", s!"sameTerm(?{v}, ?{w})"]
  oneOf ("filter", 4, atom)
    [("filter", 1, do return s!"!({← atom})"),
     ("filter", 1, do return s!"({← atom}) && ({← atom})"),
     ("filter", 1, do return s!"({← atom}) || ({← atom})")]

/-- A group graph pattern's elements, nested at most `d` deep. -/
partial def group (d : Nat) (fromNamed : Bool) : Gen Pat := do
  let n ← range 1 3
  let mut text := ""
  let mut vs : List String := []
  let mut sv : List String := []
  for _ in [0:n] do
    let el ← if d == 0 then triplePat else
      oneOf ("triple", 6, triplePat)
        [("optional", 2, do
            let g ← group (d - 1) fromNamed
            return { text := s!"OPTIONAL \{ {g.text} }", vars := g.vars, subjVars := [] }),
         ("union", 2, do
            let a ← group (d - 1) fromNamed
            let b ← group (d - 1) fromNamed
            return { text := s!"\{ {a.text} } UNION \{ {b.text} }", vars := a.vars ++ b.vars, subjVars := [] }),
         ("minus", 1, do
            let g ← group (d - 1) fromNamed
            return { text := s!"MINUS \{ {g.text} }", vars := [], subjVars := [] }),
         ("graph", 2, do
            let g ← group (d - 1) fromNamed
            let (name, gv) ← oneOf ("graph", 2, do return ("?g", ["g"]))
              [("graph", 1, do return (s!"<{ns}{← pick graphs}>", []))]
            return { text := s!"GRAPH {name} \{ {g.text} }", vars := gv ++ g.vars, subjVars := [] }),
         ("values", 1, do
            let v ← pick vars
            return { text := s!"VALUES ?{v} \{ <{ns}a> <{ns}b> \"1\" UNDEF }", vars := [v], subjVars := [] })]
    text := text ++ el.text ++ " "
    vs := vs ++ el.vars
    sv := sv ++ el.subjVars
  if !(← excluded "filter") && (← chance 1 3) then
    text := text ++ s!"FILTER({← filterExpr vs}) "
  return { text, vars := vs.eraseDups, subjVars := sv.eraseDups }

/-- A query over a dataset: `SELECT`, with dataset clauses, a pattern and solution modifiers. -/
def query (data : Data) : Gen String := do
  let (fromCl, named) ← if (← excluded "from") || !(← chance 1 4) then pure ("", false) else do
    let froms ← many (← range 0 2) (do pure s!"FROM <{ns}{← pick graphs}> ")
    let nameds ← many (← range 0 2) (do pure s!"FROM NAMED <{ns}{← pick graphs}> ")
    pure (String.join froms ++ String.join nameds, !nameds.isEmpty)
  let g ← group 2 named
  let vs := g.vars
  if vs.isEmpty then return s!"SELECT * {fromCl}WHERE \{ {g.text}}"
  if !(← excluded "aggregate") && (← chance 1 8) then
    let v ← pick vs
    return s!"SELECT ?{v} (COUNT(*) AS ?n) {fromCl}WHERE \{ {g.text}} GROUP BY ?{v}"
  let proj ← if ← chance 1 3 then pure vs else do
    let k ← range 1 vs.length
    pure (vs.take k)
  let distinct ← if (← excluded "distinct") then pure "" else pick ["", "", "DISTINCT "]
  let ordered := !data.bnodes && !(← excluded "order") && proj.all g.subjVars.contains && (← chance 1 2)
  let projText := " ".intercalate (proj.map ("?" ++ ·))
  let mut q := s!"SELECT {distinct}{projText} {fromCl}WHERE \{ {g.text}}"
  if ordered then
    q := q ++ " ORDER BY " ++ " ".intercalate (proj.map fun v => s!"?{v}")
    if ← chance 1 2 then q := q ++ s!" LIMIT {← range 0 4}"
    if ← chance 1 3 then q := q ++ s!" OFFSET {← range 0 2}"
  return q

end LeanRDF.Fuzz.Sparql
