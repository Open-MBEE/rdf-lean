import LeanRDF.Model.Canonical
import LeanRDF.Model.Check

/-!
# Seeds

The representative triples of the decision procedure. They replace `Canonical.repTriples` there:
the literal representatives and the representative triple term are objects of the fresh
property `repProp`, every IRI of the query is the subject of a `repProp` triple, and the
representative `rdf:_n` (`repCmp`) is never used as a predicate. Its axioms are given as triples
instead, so the default `rdf:_n` sort carries exactly the facts every interpretation forces on
an `rdf:_n` and no extension of its own.

`repTriples` uses `repCmp` as a predicate so that the container rules fire for it; with
`rdfs:member rdfs:subPropertyOf ex:p` in the data, rdfs7 then puts a `repCmp` pair into
`ex:p`'s extension, which no triple of the data entails, and the candidate fails on the query
`_:a ex:p _:b`. The seeds avoid that (`seeds_conservative`).
-/

namespace LeanRDF.Decide

open Vocab Model Canonical

/-- The axioms of the representative `rdf:_n`, as triples, under a regime. -/
def cmpSeeds : CRegime → List Triple
  | .simple => []
  | .rdf => [⟨.iri repCmp, .iri rdf.type, .iri rdf.Property⟩]
  | .rdfs =>
    [⟨.iri repCmp, .iri rdf.type, .iri rdf.Property⟩,
     ⟨.iri repCmp, .iri rdf.type, .iri rdfs.ContainerMembershipProperty⟩,
     ⟨.iri repCmp, .iri rdfs.domain, .iri rdfs.Resource⟩,
     ⟨.iri repCmp, .iri rdfs.range, .iri rdfs.Resource⟩]

/-- The representative triples of the decision procedure for a regime and a query. -/
def seeds (r : CRegime) (q : Graph) : List Triple :=
  let p := Term.iri repProp
  [⟨.iri repIri, p, .lit repString⟩, ⟨.iri repIri, p, .lit repLang⟩, ⟨.iri repIri, p, .lit repDir⟩,
   ⟨.iri repIri, p, .lit repOther⟩, ⟨.iri repIri, p, repTriple⟩] ++
  cmpSeeds r ++ (graphIris q).map fun i => ⟨.iri i, p, .iri repIri⟩

end LeanRDF.Decide
