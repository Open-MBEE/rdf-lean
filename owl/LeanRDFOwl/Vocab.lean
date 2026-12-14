module
public import LeanRDF

@[expose] public section

/-!
# The OWL vocabulary

The IRIs of the OWL 2 vocabulary that the OWL 2 RL rules use (OWL 2 RDF-Based Semantics §3).
-/

namespace LeanRDF.Owl

/-- The OWL namespace. -/
def ns : String := "http://www.w3.org/2002/07/owl#"

/-- The IRI of `n` in the OWL namespace. -/
def o (n : String) : IRI := ⟨ns ++ n⟩

def Thing := o "Thing"
def Nothing := o "Nothing"
def «Class» := o "Class"
def Restriction := o "Restriction"
def sameAs := o "sameAs"
def equivalentClass := o "equivalentClass"
def equivalentProperty := o "equivalentProperty"
def inverseOf := o "inverseOf"
def intersectionOf := o "intersectionOf"
/-- `owl:propertyChainAxiom`: relates a property to the `rdf:List` of properties whose composition
it contains. -/
def propertyChainAxiom := o "propertyChainAxiom"
def FunctionalProperty := o "FunctionalProperty"
def InverseFunctionalProperty := o "InverseFunctionalProperty"
def SymmetricProperty := o "SymmetricProperty"
def TransitiveProperty := o "TransitiveProperty"
def ObjectProperty := o "ObjectProperty"
def DatatypeProperty := o "DatatypeProperty"
def AnnotationProperty := o "AnnotationProperty"
def onProperty := o "onProperty"
def onClass := o "onClass"
def someValuesFrom := o "someValuesFrom"
def allValuesFrom := o "allValuesFrom"
def hasValue := o "hasValue"
def maxCardinality := o "maxCardinality"
def maxQualifiedCardinality := o "maxQualifiedCardinality"
def deprecated := o "deprecated"
def versionInfo := o "versionInfo"
def priorVersion := o "priorVersion"
def backwardCompatibleWith := o "backwardCompatibleWith"
def incompatibleWith := o "incompatibleWith"
def disjointWith := o "disjointWith"
def complementOf := o "complementOf"
def propertyDisjointWith := o "propertyDisjointWith"
def differentFrom := o "differentFrom"
def IrreflexiveProperty := o "IrreflexiveProperty"
def AsymmetricProperty := o "AsymmetricProperty"
def NegativePropertyAssertion := o "NegativePropertyAssertion"
def sourceIndividual := o "sourceIndividual"
def assertionProperty := o "assertionProperty"
def targetIndividual := o "targetIndividual"
def targetValue := o "targetValue"

/-! ## The rest of the vocabulary of §5

The IRIs that the full conditions of `Full.lean` name and the rules do not. -/

def unionOf := o "unionOf"
def oneOf := o "oneOf"
def minCardinality := o "minCardinality"
def cardinality := o "cardinality"
def minQualifiedCardinality := o "minQualifiedCardinality"
def qualifiedCardinality := o "qualifiedCardinality"
def onDataRange := o "onDataRange"
def onProperties := o "onProperties"
def onDatatype := o "onDatatype"
def withRestrictions := o "withRestrictions"
def hasSelf := o "hasSelf"
def hasKey := o "hasKey"
def members := o "members"
def distinctMembers := o "distinctMembers"
def disjointUnionOf := o "disjointUnionOf"
def datatypeComplementOf := o "datatypeComplementOf"
def topObjectProperty := o "topObjectProperty"
def bottomObjectProperty := o "bottomObjectProperty"
def topDataProperty := o "topDataProperty"
def bottomDataProperty := o "bottomDataProperty"
def annotatedProperty := o "annotatedProperty"
def annotatedSource := o "annotatedSource"
def annotatedTarget := o "annotatedTarget"
def imports := o "imports"
def versionIRI := o "versionIRI"
def ReflexiveProperty := o "ReflexiveProperty"
def AllDifferent := o "AllDifferent"
def AllDisjointClasses := o "AllDisjointClasses"
def AllDisjointProperties := o "AllDisjointProperties"
def Annotation := o "Annotation"
def Axiom := o "Axiom"
def DataRange := o "DataRange"
def DeprecatedClass := o "DeprecatedClass"
def DeprecatedProperty := o "DeprecatedProperty"
def NamedIndividual := o "NamedIndividual"
def Ontology := o "Ontology"
def OntologyProperty := o "OntologyProperty"

/-- `xsd:nonNegativeInteger`, the datatype of cardinalities (§5.3: `INNI`). -/
def nonNegativeInteger : IRI := ⟨"http://www.w3.org/2001/XMLSchema#nonNegativeInteger"⟩
/-- `xsd:boolean`, the datatype of the object of `owl:hasSelf` in OWL 2 DL. -/
def boolean : IRI := ⟨"http://www.w3.org/2001/XMLSchema#boolean"⟩

/-- The literal `"1"^^xsd:nonNegativeInteger` of cardinality restrictions. -/
def one : Literal := .typed "1" ⟨"http://www.w3.org/2001/XMLSchema#nonNegativeInteger"⟩

/-- The literal `"0"^^xsd:nonNegativeInteger` of cardinality restrictions. -/
def zero : Literal := .typed "0" ⟨"http://www.w3.org/2001/XMLSchema#nonNegativeInteger"⟩

open Vocab in
/-- The axiomatic triples that `prp-ap`, `cls-thing` and `cls-nothing1` state (OWL 2 Profiles §4.3,
OWL 2 RDF-Based Semantics §5.2 and §5.5). -/
def owlAxioms : List (IRI × IRI × IRI) :=
  [(Thing, rdf.type, «Class»), (Nothing, rdf.type, «Class»)] ++
  [rdfs.label, rdfs.comment, rdfs.seeAlso, rdfs.isDefinedBy, deprecated, versionInfo, priorVersion,
   backwardCompatibleWith, incompatibleWith].map fun p => (p, rdf.type, AnnotationProperty)

end LeanRDF.Owl
