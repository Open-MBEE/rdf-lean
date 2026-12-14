## Why

`leanrdf-shacl` rejects every shapes graph in which a shape refers to itself, directly or through other shapes. `readShape` keeps a stack and throws `recursive shape`. This is allowed: SHACL §3.4 leaves validation with recursive shapes to implementations. It is recorded as [[simplifications#Recursive shapes are rejected]].

It is also the most common reason a real shapes graph cannot be used. A `PersonShape` whose `ex:knows` values must again be persons, a tree of `sh:node` references for nested documents, or an ontology-derived shapes graph with cycles all get no report today. The write gate inherits the limit, because it reads its shapes with `readShapes`.

A recursive shapes graph needs a fixed semantics before a validator can be proven against it. This change chooses one and proves a second validator against it. The existing `Conforms`, `validate`, `validate_conforms` and `validate_sound` stay as they are.

## What Changes

- A new reader, `readSchema`, reads any shapes graph into a `Schema` (new): the shapes numbered by their node, with shape references held as indices instead of subtrees. `readShapes` and the tree type `Shape` stay unchanged and keep rejecting recursion.
- Each occurrence of a shape reference gets a polarity: positive when more conformance to the referenced shape can only help the component hold, negative when it can only hurt, mixed when it does both.
  - positive: `sh:node`, `sh:property`, `sh:and`, `sh:or`; under `sh:qualifiedMinCount` the qualified shape; under `sh:qualifiedMaxCount` the disjoint sibling shapes, since conforming to a sibling removes a value node from the count;
  - negative: `sh:not`; under `sh:qualifiedMaxCount` the qualified shape; under `sh:qualifiedMinCount` the disjoint sibling shapes, since conforming to a sibling removes a value node from the qualifying ones;
  - mixed: each operand of `sh:xone`, which occurs positively in its own disjunct and negatively in the others.

  A schema is *stratified* when no cycle passes through a negative or mixed reference.
- A semantics for every schema, `Typing G Σ x i` (new), with three values: `conforms`, `violates`, `undetermined`. It is the well-founded fixpoint, in approximation fixpoint theory (Bogaerts and Jakubowski, ICLP 2021), of the schema's *violation* operator. In plain terms:
  - a node violates a shape only for a finite reason, so positive cycles conform (the ShEx "maximal typing");
  - on a stratified schema, every pair is `conforms` or `violates`, and the result is the greatest fixpoint stratum by stratum;
  - on a schema with recursion through negation, a pair can be `undetermined`, for example a focus node of `ex:S sh:not ex:S`.
- Theorems linking the two semantics: on a schema built from trees, `Typing` is two-valued and equals `Conforms` (`typing_ofShapes`, `schemaConforms_ofShapes`). A total typing is a supported model in the sense of Corman, Reutter and Savković (ISWC 2018) (`typing_supported`).
- A second proven validator, `validateSchema`, which computes the typing over the finite domain of the graph's terms and the target nodes. Its theorems:
  - `validateSchema_conforms`: the report conforms exactly when every focus node `conforms`;
  - `validateSchema_sound`: every result is a real violation under the typing;
  - `validateSchema_undetermined`: the undetermined list is exactly the focus nodes whose typing is `undetermined`.
- The report gains a list of undetermined focus nodes. It is written with a LeanRDF term, `lrsh:UndeterminedResult`, because the SHACL report vocabulary has none.
- `leanrdf-shacl validate` reads with `readSchema` and validates with `validateSchema`. An undetermined focus node gives exit 1, as a violation does, and the report says which: it has `lrsh:reason "undetermined"` and no `sh:ValidationResult`. No new exit code is added, because [[decisions#One verdict vocabulary for every tool]] fixes 4 as `inconsistent` for every tool.
- The write gate validates its post-state with `validateSchema`. An undetermined focus node is a rejection reason. `admit_conforms` is stated over `SchemaConforms`. A new corollary, `admit_conforms_shapes`, gives back the old statement `DataConforms` when the schema comes from trees.
- [[simplifications#Recursive shapes are rejected]] is removed. A new simplification, *Recursive shapes by a chosen fixpoint semantics*, records the choice and the extra `undetermined` value.

## Capabilities

### New Capabilities

None.

### Modified Capabilities

- `shacl-core`: shape schemas with polarity and stratification, the recursive semantics, the schema validator and its theorems, the command line, and the W3C run without the `recursive` skip reason.
- `write-gate`: admission over a schema, with undetermined focus nodes as a rejection reason.

## Impact

**Roadmap:** Ontology/verification track, item O4 (roadmap F18). No dependency on other changes in this track. It touches the validator that `add-policy-decisions` uses. That change keeps working unchanged, because `validate` and `readShapes` stay, and its policy shapes are not recursive.


**Compatibility.** `validate`, `readShapes`, `Conforms` and their theorems keep their names and statements. The write gate's API changes: `Input.shapes : List Shape` becomes `Input.schema : Schema`, so a caller that builds an `Input` writes `schema := Schema.ofShapes S` instead of `shapes := S`, and `admit_conforms` is stated over `SchemaConforms`; `admit_conforms_shapes` gives back the old statement for such an input. No pending change builds a gate `Input` (`add-proof-carrying-memory` and `add-policy-decisions` do not), so none needs a rebase.

**Code:**
- `shacl/LeanRDFShacl/Schema.lean` (new): `Schema`, `RShape`, `RComponent`, `Polarity`, `Schema.ofShapes`, `Schema.Stratified`, `stratify?`;
- `shacl/LeanRDFShacl/Fixpoint.lean` (new): `Truth3`, `violOp`, the stable operator, `Typing`, `SchemaConforms`, `ViolationR`;
- `shacl/LeanRDFShacl/ValidateSchema.lean` and `CorrectSchema.lean` (new): `validateSchema`, the domain, the finite iterations, and their theorems;
- `shacl/LeanRDFShacl/Read.lean`: `readSchema`, sharing the component reading of `readShape`;
- `shacl/LeanRDFShacl/Report.lean`, `Run.lean`: undetermined results, `lrsh:reason`, exit 1 for undetermined;
- `shacl/ShaclTests/`: `Recursion.lean` (new), `Axioms.lean`, `W3C.lean` (both validators), `data/skip.txt` (the `recursive` reason removed);
- `gate/LeanRDFGate/Admit.lean`, `Cli.lean`, `GateTests/Scenarios.lean`, `GateTests/Axioms.lean`;
- docs: `site/content/docs/shacl.md`, `docs/ROADMAP.md` (F18 and O4).

**tg.md sections touched:**
- binding decisions: [[decisions#SHACL Core with a validator proven against its semantics]], [[decisions#Admission is a pure function with theorems]], [[decisions#Axiom-clean library]], [[decisions#Fast trusted code proven equal to its specification]], [[decisions#Elpi finds, Lean checks]], [[decisions#One verdict vocabulary for every tool]] (no new exit code);
- binding constraint: [[constraints#SHACL Core]], which leaves recursion undefined and so allows the choice;
- removed simplification: [[simplifications#Recursive shapes are rejected]];
- new decisions: *Recursive shapes by the well-founded violation fixpoint*, *Schemas beside trees*, *Undetermined is a third outcome, not a violation*, *The gate rejects undetermined focus nodes*;
- new constraint: *Approximation fixpoint theory for recursive SHACL* (source: Bogaerts and Jakubowski 2021), constraining [[openspec:shacl-core#Recursive shape semantics]];
- new simplification: *Recursive shapes by a chosen fixpoint semantics*.

**Requirements:**
- added: [[openspec:shacl-core#Shape schemas]], [[openspec:shacl-core#Shape reference polarity]], [[openspec:shacl-core#Recursive shape semantics]], [[openspec:shacl-core#Agreement with the tree semantics]], [[openspec:shacl-core#Proven schema validator]];
- modified: [[openspec:shacl-core#SHACL W3C conformance]], [[openspec:shacl-core#SHACL command line and oxilite comparison]], [[openspec:write-gate#Admission decision]], [[openspec:write-gate#Admission soundness]], [[openspec:write-gate#Rejection reports]];
- unchanged and kept: [[openspec:shacl-core#Shapes]], [[openspec:shacl-core#SHACL Core semantics]], [[openspec:shacl-core#Proven validator]].
