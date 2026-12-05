module
public import LeanRDFShacl

/-! A module can import the SHACL package and use the validator's correctness theorem. The
build fails if a file of the package stops being a module. -/

namespace ShaclTests.Module

open LeanRDF LeanRDF.Shacl

example (G : Graph) (S : List Shape) : (validate G S).conforms = true ↔ DataConforms G S :=
  validate_conforms G S

end ShaclTests.Module
