---
type: Concept
status: stable
---
# Concepts

The vocabulary of RDF 1.2 and statement graphs as LeanRDF uses it, planned in [[changes#add-rdf12-core]] and [[changes#add-statement-graphs]]. Each concept is defined once here and cited by the decisions in [[decisions]].

## Triple term

A triple used as an RDF term, written `<<( s p o )>>`. In strict RDF 1.2 it may appear only as an object, and its own subject is an IRI or a blank node.

A triple term *denotes* a proposition through the injective `IT` of a simple interpretation. It is never asserted by appearing: `ex:r rdf:reifies <<( ex:a ex:p ex:b )>>` does not entail `ex:a ex:p ex:b`. In LeanRDF it is the constructor `Term.triple s p o`. `Triple` stays generalized, so derivations may hold triple terms anywhere, while `Triple.WellFormed` keeps the strict positions.

```mermaid
flowchart LR
  r(("ex:r")) -- "rdf:reifies" --> tt["&lt;&lt;( ex:a ex:p ex:b )&gt;&gt;"]
  tt -. "subject" .-> a(("ex:a"))
  tt -. "predicate" .-> p(("ex:p"))
  tt -. "object" .-> b(("ex:b"))
  a -. "not asserted" .- b
```

- defines:: [[decisions#Triple terms are a recursive Term constructor]]

## Reifier

The subject of a reifying triple `r rdf:reifies <<( s p o )>>`: an IRI or blank node that names one occurrence of a triple, so other triples can talk about it.

Several reifiers may reify the same triple term; they stay distinct occurrences, while the triple term, like any triple, is one. Turtle 1.2 writes `<< s p o ~ r >>` for the reifying triple alone and `s p o ~ r {| … |}` for the asserted triple, its reifier and the annotations on it.

```mermaid
flowchart LR
  subgraph turtle["Turtle 1.2"]
    src[":a :name &quot;Alice&quot; ~ :t {| :statedBy :bob |} ."]
  end
  subgraph graph["RDF 1.2 graph"]
    g1[":a :name &quot;Alice&quot; ."]
    g2[":t rdf:reifies &lt;&lt;( :a :name &quot;Alice&quot; )&gt;&gt; ."]
    g3[":t :statedBy :bob ."]
  end
  src --> g1
  src --> g2
  src --> g3
```

- defines:: [[decisions#Reifier export is primary]]

## RDF 1.2 Basic

Data with no triple term anywhere: what RDF 1.2 Basic conformance supports, and what every RDF 1.1 document parses to. LeanRDF decides it with `Term.Basic`, `Triple.Basic`, `Graph.Basic` and `Dataset.Basic`.

A Basic graph without directional literals serializes to the same canonical N-Triples as under RDF 1.1, so Basic is how RDF 1.1 guarantees survive inside the one RDF 1.2 model.

- defines:: [[decisions#Strict well-formedness is recursive; Triple stays generalized]]

## Statement record

One stored statement in tiramemsu's sense: an eid, a subject and an object that are each a term or another record's eid, a predicate IRI, and two clocks.

The clocks are a transaction interval `[txAdded, txRetracted)` over transaction numbers and a valid-time interval `[validFrom, validTo)` in epoch milliseconds. A statement graph is a finite set of records with distinct eids. It may hold dangling references (a snapshot) and reference cycles (a correction replay); only self-reference is forbidden.

```mermaid
classDiagram
  class Record {
    eid : Nat
    s : Node
    p : IRI
    o : Node
    txAdded : Nat
    txRetracted : Option Nat
    validFrom : Option Int
    validTo : Option Int
  }
  class Node {
    <<inductive>>
    term (t : Term)
    eid (e : Nat)
  }
  Record --> Node : subject, object
  Node --> Record : eid refers to
```

- defines:: [[decisions#Bitemporal records with eid references]]

## Statement graph

In the sense of Gelling, Fletcher and Schmidt: a directed acyclic graph whose internal vertices are statements with exactly three role edges, and whose leaves are values.

A subject or object edge may point at another statement; the predicate edge may not. A set of statement records has an identity-preserving export to such a graph exactly when it is closed and acyclic. That export is unique, and it is the paper's `thm:criterion`. tiramemsu's own documentation also uses "statement graph" for a named graph named by a statement id. LeanRDF does not use that sense.

```mermaid
flowchart TB
  e2["e2"] -- subject --> e1["e1"]
  e2 -- predicate --> d((":distance"))
  e2 -- object --> v(("655"))
  e1 -- subject --> f((":FRA"))
  e1 -- predicate --> r((":route"))
  e1 -- object --> l((":LHR"))
```

- defines:: [[decisions#Vendored abstract proofs, concrete layer on top]]

## View

A selection of what is asserted: a transaction selector (`now`, `asOf t` or `history`) together with a valid-time selector (`unfiltered` or `at d`). A record is live in a view when both of its intervals admit the view.

The reifier export reifies every record and asserts only the live ones, so the same statement graph has one export per view. All of them decode back to the same records.

A view is also what a memory certificate is certified in: an accepted `checkMem` in `v` is a theorem about `sg.toRDF v`, and the envelope's `view` and `export` digest record which one. On the command line a view is written `now`, `asof:T` or `history`, then `@MS`.

- defines:: [[decisions#Assertion is derived from a view]]
- defines:: [[decisions#Memory checks run on the export]]

## Citation

A pair `(node id, eid)` attached to a certificate: the node's fact is the base triple of that statement record. A citation is accepted in a view when the record exists, is live there, and the node is that `fact`.

Citations make a certificate's support explicit, so a change of view can be traced to the certificates it touches. A certificate whose every fact is cited, or is a reifying or clock triple, is strict.

- defines:: [[decisions#Citations live beside the certificate]]
- defines:: [[decisions#Strict citations make impact exact]]

## Export kernel

The greatest closed, acyclic subset of a set of records: the part that has a Statement Graph export and a quoting image. It is computed by peeling the records whose references cannot be resolved.

The full history of a store built under tiramemsu's write rules is closed, and its cycles stay inside one transaction. A snapshot can dangle, and the kernel shows what quoting would drop.

```mermaid
flowchart LR
  all["all records"] --> peel{"every reference<br/>already resolved?"}
  peel -- yes --> k["kernel"]
  k -- "resolves dependents" --> peel
  peel -- "no, at fixpoint" --> out["dropped: dangling or on a cycle"]
```

- defines:: [[decisions#Executable kernel proven against K]]

## Clash certificate

A certificate that the data has no model. It is a proof DAG, checked as any certificate, plus a clash: a clash rule, a rule with conclusion `false`, and the ids of its premise nodes.

An accepted clash certificate proves that every query follows from the data, vacuously. So the tools report INCONSISTENT (exit 4) instead of any entailment. "No clash found" is never a claim of consistency.

- defines:: [[decisions#Clash rules are a separate rule kind]]
- defines:: [[decisions#Clash certificates extend the envelope, not the node list]]

## Write gate

Admission control for agent writes: a delta enters memory only when its post-state conforms to the shapes, every derived triple carries an accepted certificate, and no supplied clash is accepted.

The gate checks and never searches. What it admits becomes statement records, and each derived triple gets a provenance record citing its certificate's digest. "Consistency unknown" is the default verdict; a supplied model makes it proven.

- defines:: [[decisions#The gate checks and never searches]]
- defines:: [[decisions#Admission is a pure function with theorems]]
- defines:: [[decisions#Provenance as statements about statements]]

## Policy decision

A verdict on an agent's tool call against a policy base: PERMIT, DENY or INCONSISTENT, each a theorem about the decision graph, or NOT DECIDED with reasons.

The decision graph joins the policy base, the data, the request's purpose typed with `pol:AnyPurpose`, and the value facts of value classes. A rule applies when the graph RDFS-entails its match pattern. The package checks evidence and never searches; `leanrdf-decide` or Elpi find it.

- defines:: [[decisions#Applicability is entailment of a match pattern]]
- defines:: [[decisions#Absence by countermodel, not by query]]
- defines:: [[decisions#Prohibition overrides permission]]
- defines:: [[decisions#Value classes as computed facts]]
