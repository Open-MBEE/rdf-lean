import LeanRDFStatements

/-! The Lean of the article "Statement graphs in Lean" (`docs/articles/statement-graphs-in-lean.html`),
compiled with the tests so the article stays true: a travel memory built from statements about
statements (an edge property, provenance, confidence, an n-ary booking, a group and an edge between
edges), a broken graph cut down to its kernel, and two small theorems for graphs built in layers. -/

namespace LeanRDF.Statements.Article

open LeanRDF LeanRDF.Statements StatementExport StatementGraph

/-! ## Building blocks -/

def ex (n : String) : IRI := ⟨"http://example.org/" ++ n⟩
def thing (n : String) : Node := .term (.iri (ex n))
def num (n : Int) : Node := .term (.lit (.typed (toString n) xsdInteger))
def str (s : String) : Node := .term (.lit (.typed s ⟨Xsd.ns ++ "string"⟩))
def stmt (e : Nat) : Node := .eid e

/-- A statement with id `e`, added in transaction `e`, so later statements only point back. -/
def say (e : Nat) (s : Node) (p : String) (o : Node) : Record :=
  { eid := e, s, p := ex p, o, txAdded := e }

/-! ## A travel memory -/

def memoryRecords : List Record := [
  say 1 (thing "FRA") "route" (thing "LHR"),          -- a plain fact
  say 2 (stmt 1) "distanceKm" (num 655),              -- a property of the edge 1
  say 3 (stmt 2) "source" (thing "atlas"),            -- who said the distance
  say 4 (stmt 3) "confidencePct" (num 90),            -- how sure we are of that source
  say 5 (thing "alice") "booked" (stmt 1),            -- an n-ary event, with 5 as its hub
  say 6 (stmt 5) "seat" (str "12A"),
  say 7 (stmt 5) "fare" (num 120),
  say 8 (stmt 1) "partOf" (thing "tripPlan"),         -- a group of statements
  say 9 (stmt 5) "partOf" (thing "tripPlan"),
  say 10 (stmt 1) "distanceKm" (num 650),             -- a second opinion
  say 11 (stmt 10) "conflictsWith" (stmt 2)           -- an edge between two edges
]

/-- The records are listed by increasing id, which `decide` checks. -/
def memory : StatementGraph := ⟨memoryRecords, by decide⟩

#guard memory.check == []                             -- well formed
#guard memory.isClosed && memory.isAcyclic            -- no dangling reference, no cycle
#guard memory.kernel == [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
#guard (memory.toRDF {}).size == 33                   -- 11 × (reifier, clock, asserted triple)
#guard (decode {} (memory.toRDF {})).toOption.map (·.records) == some memory.records  -- read back exactly

-- Statement 4 quoted all the way down: a triple term inside a triple term inside a triple term.
#guard (memory.quote 4).toOption.map (·.toNTriples) == some
  ("<<( <<( <<( <<( <http://example.org/FRA> <http://example.org/route> <http://example.org/LHR> )>> " ++
   "<http://example.org/distanceKm> \"655\"^^<http://www.w3.org/2001/XMLSchema#integer> )>> " ++
   "<http://example.org/source> <http://example.org/atlas> )>> " ++
   "<http://example.org/confidencePct> \"90\"^^<http://www.w3.org/2001/XMLSchema#integer> )>>")

/-! ## A broken graph and its kernel -/

def broken : StatementGraph := (StatementGraph.ofList? [
  say 1 (thing "FRA") "route" (thing "LHR"),
  say 2 (stmt 99) "source" (thing "rumour"),          -- points at a statement that is not there
  say 3 (stmt 2) "confidencePct" (num 10),            -- leans on the dangling one
  say 4 (stmt 5) "supports" (thing "x"),              -- 4 and 5 point at each other
  say 5 (stmt 4) "supports" (thing "y"),
  say 6 (stmt 1) "distanceKm" (num 655)
]).toOption.getD .empty

#guard broken.check == []                             -- every record is fine on its own
#guard !broken.isClosed && !broken.isAcyclic          -- the graph as a whole is not
#guard broken.kernel == [1, 6]                        -- the largest part that is a statement graph

/-! ## Graphs built in layers -/

/-- If every statement points only at statements added in earlier transactions, the graph has
a Statement Graph export (Gelling, Fletcher and Schmidt), whatever it says. -/
theorem layered_exports (g : StatementGraph) (h : g.TxStrict) :
    ∃ G : SGraph Nat Term, G.IsSG ∧ DirectExport g.content id g.S G := by
  have ordered : g.TxOrdered := fun r hr x hx => by
    obtain ⟨r', hr', he, hlt⟩ := h r hr x hx
    exact ⟨r', hr', he, Nat.le_of_lt hlt⟩
  exact (criterion g).2
    ⟨(isClosed_iff g).2 (history_closed ordered), (isAcyclic_iff g).2 (history_kernel h).1⟩

/-- In such a graph every statement can be written as one nested RDF 1.2 triple term. -/
theorem layered_quotes (g : StatementGraph) (h : g.TxStrict) {e : Nat} (he : e ∈ g.eids) :
    ∃ t, g.quote e = .ok t :=
  quote_kernel ((history_kernel h).2 e |>.2 he)

/-- The travel memory is built in layers. -/
theorem memory_layered : memory.TxStrict := by unfold TxStrict; decide

/-- So it has a Statement Graph export, proved rather than tested. -/
theorem memory_exports : ∃ G : SGraph Nat Term, G.IsSG ∧ DirectExport memory.content id memory.S G :=
  layered_exports memory memory_layered

end LeanRDF.Statements.Article
