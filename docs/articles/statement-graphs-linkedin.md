Your agent's memory remembers facts. It forgets everything about them.

"Frankfurt to London is 655 km." Fine. But who said so? How sure were we? When did we learn it? And what about the other source that says 650?

A plain triple can't answer, because nothing can point at it.

Statement graphs fix that at the root: every statement gets an id, and a statement may point at other statements. From that one brick you get:

→ properties on edges
→ provenance as deep as you need: a source, then how much you trust the source
→ events with many parts (Alice booked the route, seat 12A, €120)
→ groups of statements
→ edges between edges: "#10 conflicts with #2"

The catch is that real data has dangling references and cycles. LeanRDF computes the kernel: the largest part that is a proper statement graph, proved to be the largest.

Then the part I care about most. In Lean, we prove the export to RDF 1.2 is exact: decode what you exported and you get the same graph back. That holds for every well-formed input, not just a few test cases. A new theorem adds that if statements only point at earlier ones, which is how real memory grows, the graph always has a Statement Graph export.

What it doesn't prove: that the atlas is right. That's what the provenance statements are for.

Full article, with diagrams and the Lean code: [link]

#KnowledgeGraphs #RDF #Lean4 #AIAgents #AgentMemory #FormalVerification #GraphDatabases #SemanticWeb
