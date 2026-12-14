import LeanRDFDecide.Seeds

/-!
# The candidate countermodel

The presentation the decision procedure proposes when the query has no instance in the closure.
It is built from the closure `C` of the data and the seeds, and its definitions are chosen for the
completeness proof rather than for size:
- every term at a position of a closure triple, triple terms included, gets the sort that is
  its index in `sortTerms C`, after the seven representatives at fixed indices;
- `IEXT` is the image of the closure, so `(τ p, τ s, τ o) ∈ ext` exactly when `⟨s, p, o⟩ ∈ C`
  for terms of `sortTerms C` (`τ` is injective on them);
- every sort is a resource, and a sort is a property when it is the sort of a predicate or is
  typed `rdf:Property`;
- the triple-sort table is empty: every triple term denotes the sort of `repTriple`, and the sorts
  of the closure's triple terms carry their facts in `IEXT` only.

`Canonical.build`, which the Elpi finder uses and whose countermodels are recorded, is unchanged.
-/

namespace LeanRDF.Decide

open Vocab Model Canonical

/-- The representatives, at the sorts 0 to 6: the default IRI, the default `rdf:_n`, the four
literal kinds and the default triple sort. -/
def fixedTerms : List Term :=
  [.iri repIri, .iri repCmp, .lit repString, .lit repLang, .lit repDir, .lit repOther, repTriple]

/-- The terms at the positions of a list of triples. -/
def termsAt (C : List Triple) : List Term := C.flatMap fun t => [t.s, t.p, t.o]

/-- The terms that get a sort: the representatives, then every other term of the closure once. -/
def sortTerms (C : List Triple) : List Term :=
  fixedTerms ++ dedupX ((termsAt C).filter (· ∉ fixedTerms))

/-- The kind of a term's sort. -/
def kindOfTerm : Term → SortKind
  | .iri _ | .bnode _ => .base
  | .lit l => kindOfLit l
  | .triple _ _ _ => .triple

/-- The sort of a term: its index. -/
def sortIn (D : List Term) (x : Term) : Nat := D.idxOf x

/-- The `IEXT` table of a closure. -/
def extOf (D : List Term) (C : List Triple) : List (Nat × Nat × Nat) :=
  dedupX (C.map fun t => (sortIn D t.p, sortIn D t.s, sortIn D t.o))

/-- The property flag of a sort: the sort of a predicate, or typed `rdf:Property`. -/
def isPropSort (D : List Term) (ext : List (Nat × Nat × Nat)) (k : Nat) : Bool :=
  ext.any (·.1 == k) || ext.contains (sortIn D (.iri rdf.type), k, sortIn D (.iri rdf.Property))

/-- The entries `(a, k)` for the terms of a list that a partial map sends to `a`, with their
index `k`. -/
def indexed {α : Type} (f : Term → Option α) (D : List Term) : List (α × Nat) :=
  (D.zipIdx).filterMap fun e => (f e.1).map (·, e.2)

def iriOf : Term → Option IRI | .iri i => some i | _ => none
def litOf : Term → Option Literal | .lit l => some l | _ => none
def bnodeOf : Term → Option BlankNode | .bnode b => some b | _ => none

-- @tg: implements:: [[openspec:entailment-decision#Decision function]] {note: "the candidate countermodel"}
/-- The candidate presentation of a closure (which includes the seeds). -/
def cand (C : List Triple) : Presentation :=
  let D := sortTerms C
  let ext := extOf D C
  { kinds := (D.map kindOfTerm).toArray
    ir := Array.replicate D.length true
    ip := ((List.range D.length).map (isPropSort D ext)).toArray
    iris := indexed iriOf D
    defaultIri := 0, defaultCmp := 1
    strSort := 2, langSort := 3, dirSort := 4, otherSort := 5
    overrides := indexed litOf D
    tripleSort := 6, tripleSorts := []
    ext
    assign := indexed bnodeOf D }

end LeanRDF.Decide
