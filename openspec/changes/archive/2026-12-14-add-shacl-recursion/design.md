## Context

- `Shape` (`shacl/LeanRDFShacl/Shapes.lean`) is a finite tree. Its references (`Component.not`, `.and`, `.or`, `.xone`, `.node`, `.property`, `.qualifiedMin`, `.qualifiedMax` with their siblings) hold the shapes themselves. `readShape` keeps a stack and throws `recursive shape: … refers to itself`.
- `Conforms`, `CompsHold`, `CompHolds`, `AllConform`, `SomeConforms`, `NoneConform` and `OneConforms` (`Semantics.lean`) are defined by structural recursion on the tree. `results_nil`, `validate_conforms` and `validate_sound` (`Correct.lean`) are proven by the same recursion.
- `DataConforms G S` quantifies over the focus nodes of each shape (`IsFocus`, `TargetHolds`).
- The gate's `Input.shapes : List Shape` is validated with `validate`. `admit_conforms` is `(validate_conforms i.full i.shapes).1`, and `reject_sound` uses `validate_sound`.
- The W3C SHACL Core suite passes in full, with an empty skip list. Its allowed skip reasons still include `recursive`. The suite has no recursive test.
- SHACL 1.0 §3.4 says that validation with recursive shapes is not defined. The SHACL 1.2 Core working drafts of 2026 do not define it either; see Open Questions.

Published semantics for recursive SHACL:
- **Supported models** (Corman, Reutter, Savković, "Semantics and Validation of Recursive SHACL", ISWC 2018). An assignment of shapes to nodes is a fixpoint of the conformance operator. Validation asks whether *some* such assignment satisfies the targets (brave validation). This is NP-complete in general.
- **Stable models** (Andresel, Corman, Ortiz, Reutter, Savković, Šimkus, "Stable Model Semantics for Recursive SHACL", WWW 2020). This semantics excludes self-supporting conformance. Validation stays intractable.
- **Approximation fixpoint theory** (Bogaerts and Jakubowski, "Fixpoint Semantics for Recursive SHACL", ICLP 2021, EPTCS 345). One three-valued operator yields the supported, stable, Kripke–Kleene and well-founded semantics, related in the expected ways. The well-founded fixpoint is unique and polynomial.
- **ShEx** (Boneva, Labra Gayo, Prud'hommeaux, ISWC 2017). Negation must be stratified, and validation uses the *maximal* typing, the greatest fixpoint.

## Goals / Non-Goals

**Goals:**
- Every shapes graph that `readShapes` rejects only for recursion gets a report.
- The report is proven against a stated semantics, with the same shape of theorem as `validate_conforms` (an iff) and `validate_sound`.
- On non-recursive shapes, nothing changes: the same results, and the existing theorems keep their statements and axioms.
- On stratified recursion, the answer is two-valued and follows ShEx's maximal typing.

**Non-Goals:**
- Brave or cautious validation under supported or stable models. Both are intractable, and a "does not conform" answer could not be certified.
- SHACL-SPARQL, SHACL rules, or SHACL 1.2 features.
- A finder for recursion. The validator computes the fixpoint itself.

## Decisions

### Recursive shapes by the well-founded violation fixpoint

The semantics of a schema Σ over a data graph G is the well-founded fixpoint of its violation operator, in approximation fixpoint theory.

```lean
-- new, Fixpoint.lean
abbrev Assign := Term → Nat → Prop
-- V: violations read at positive occurrences, W: at negative ones
def violOp (G : Graph) (Σ : Schema) (V W : Assign) : Assign := fun x i =>
  (Σ.get i).deactivated = false ∧
  ∃ c ∈ (Σ.get i).comps, ¬ CompHoldsR G Σ (fun v j => ¬ V v j) (fun v j => ¬ W v j) (Σ.get i).path c x
theorem violOp_mono : V ≤ V' → violOp G Σ V W ≤ violOp G Σ V' W
theorem violOp_anti : W ≤ W' → violOp G Σ V W' ≤ violOp G Σ V W
def stable (W : Assign) : Assign := lfp (fun V => violOp G Σ V W)  -- antitone in W
def certain  : Assign := lfp (stable ∘ stable)   -- certain violations
def possible : Assign := stable certain           -- = gfp (stable ∘ stable)
inductive Truth3 | conforms | violates | undetermined
def Typing (G) (Σ) (x : Term) (i : Nat) : Truth3 :=
  if certain x i then .violates else if possible x i then .undetermined else .conforms
def SchemaConforms (G) (Σ) : Prop :=
  ∀ i < Σ.size, ∀ x, IsFocusR G (Σ.get i) x → Typing G Σ x i = .conforms
```

`CompHoldsR` (new) is `CompHolds` with each *occurrence* of a shape reference read from an assignment: a positive occurrence reads conformance as `¬ V`, a negative one as `¬ W`. An occurrence is positive when more conformance to the referenced shape can only make the component hold more, and negative when it can only make it hold less. Read off the definitions in `Semantics.lean`:
- `.node`, `.property`, `.and`, `.or`: positive.
- `.not`: negative.
- `.qualifiedMin s n sibs`: a value node counts when it conforms to `s` and to no sibling (`Conforms s y ∧ NoneConform sibs y`), and at least `n` must count. More conformance to `s` gives more counted nodes, so `s` is positive. More conformance to a sibling gives fewer, so the siblings are negative.
- `.qualifiedMax s n sibs`: the same nodes count, and at most `n` may. The order flips: `s` is negative and the siblings are positive.
- `.xone ss`: `OneConforms (s :: ss) v` is `(Conforms s v ∧ NoneConform ss v) ∨ (¬ Conforms s v ∧ OneConforms ss v)`. Unfolded, it is a disjunction over `i` of `Conforms sᵢ v ∧ ⋀ j ≠ i, ¬ Conforms sⱼ v`. Each operand occurs positively in its own disjunct and negatively in the others. `OneConformsR` reads the positive occurrence from `V` and every negative one from `W`.

With this split, `violOp_mono` and `violOp_anti` hold occurrence by occurrence. The stratification graph has one edge per occurrence, labelled with its polarity. An `sh:xone` operand gets both a positive and a negative edge, so a cycle through `sh:xone` is not stratified, as a cycle through `sh:not` is not.

`lfp` is the Knaster–Tarski least fixpoint on `Assign`, the intersection of all pre-fixpoints, so no finiteness is needed in the definition.

- **Alternative rejected:** the well-founded semantics of the *conformance* operator, the usual orientation. It makes conformance need a finite reason. Two people who know each other then violate `PersonShape sh:property [ sh:path ex:knows ; sh:node PersonShape ]`. This is the most common recursive shape, and every implementation we know of accepts it.
- **Alternative rejected:** supported models with brave validation (Corman et al. 2018). Validation is NP-complete. It also disagrees with the stratified maximal typing: with `S1 sh:node S1`, `S2 sh:not S1` and a target `x` of `S2`, brave validation picks `S1(x)` false and conforms, while the maximal typing has `S1(x)` true and reports a violation.
- **Alternative rejected:** stable models (Andresel et al. 2020). Validation is intractable, a schema may have no stable model, and "no stable model satisfies the targets" has no small certificate. The house rule "untrusted finds, Lean checks" does not help for the negative answer.
- **Alternative rejected:** the Kripke–Kleene fixpoint. It is also polynomial, but it leaves `S sh:node S` undetermined, so many positive cycles get no answer.
- **Reason:** the violation operator is monotone in its positive references and antitone in its negative ones (`violOp_mono`, `violOp_anti`). That is exactly what approximation fixpoint theory needs. Its well-founded fixpoint exists, is unique, and is computed in polynomial time. A violation is the least fixpoint, so it always has a finite reason, and positive cycles conform as in ShEx. On stratified schemas it is two-valued and stratum-wise maximal (`typing_total_of_stratified`, `typing_stratified_greatest`). When it is two-valued, it is a supported model in Corman's sense (`typing_supported`). Motivated by [[constraints#SHACL Core]], which leaves the choice open, and by [[decisions#SHACL Core with a validator proven against its semantics]], which needs an iff.

### Schemas beside trees

`Schema` (new) is an array of `RShape`. An `RShape` is a `Shape` whose references are indices into the schema. `Schema.ofShapes S` numbers every subshape of the trees in `S`. The tree type `Shape`, `Conforms`, `readShapes`, `validate`, `results_nil`, `validate_conforms` and `validate_sound` are not changed.

```lean
-- new, Agreement.lean (with the other agreement theorems, apart from the validator's proofs)
theorem typing_ofShapes (S : List Shape) (s : Shape) (hs : s ∈ Schema.subshapes S) (x : Term) :
    (Typing G (Schema.ofShapes S) x (Schema.idx S s) = .conforms ↔ Conforms G s x) ∧
    (Typing G (Schema.ofShapes S) x (Schema.idx S s) = .violates ↔ ¬ Conforms G s x)
theorem schemaConforms_ofShapes (S : List Shape) :
    SchemaConforms G (Schema.ofShapes S) ↔ DataConforms G S
```

- **Alternative rejected:** change `Shape` to hold indices, and restate `Conforms` as the fixpoint. Every theorem and every user of `Shape` changes, the gate and `add-policy-decisions` included. `validate_conforms` would keep its name but change its meaning.
- **Reason:** the guarantee that users rely on stays word for word. The new semantics is tied to the old one by a theorem, not by a rewrite. Motivated by [[decisions#Axiom-clean library]] and [[decisions#Fast trusted code proven equal to its specification]], which keep the statements of the main theorems.

### A finite domain for the computation

`validateSchema` computes `certain` and `possible` over the domain `D = graphTerms G ∪ targetNodeTerms Σ`. Every value node of a node in `D` is in `D`: a node shape's value node is the focus node itself, and a property shape's value nodes are terms of `G` by `valueNodes_iff`. Each `lfp` is computed by iterating from the empty assignment, at most `|D| · |Σ|` times. The alternation `stable ∘ stable` is iterated at most `|D| · |Σ|` times too. As implemented, the iteration runs on the pairs of `D × indices` that the focus pairs reach through the pairs a violation reads (each value node with each referenced shape): that set is closed, so the operators restricted to it are exact (`violOp_local`, `lfp_onU`), and it keeps `shacl-shacl` fast. Since a closed set can be grown from any seed pair, `typingB_eq` holds for every pair, without the hypothesis `x ∈ D`.

```lean
-- new
theorem violOp_local : x ∈ D → (∀ v ∈ D, ∀ j, V v j ↔ V' v j) → ... → (violOp G Σ V W x i ↔ violOp G Σ V' W' x i)
theorem typingB_eq : x ∈ D → typingB G Σ x i = Typing G Σ x i
theorem validateSchema_conforms (Σ : Schema) :
    (validateSchema G Σ).conforms = true ↔ SchemaConforms G Σ
theorem validateSchema_sound (Σ : Schema) {r : Result} (h : r ∈ (validateSchema G Σ).results) :
    ViolationR G Σ r
theorem validateSchema_undetermined (Σ : Schema) {x : Term} {i : Nat} :
    (x, i) ∈ (validateSchema G Σ).undetermined ↔ IsFocusR G (Σ.get i) x ∧ Typing G Σ x i = .undetermined
```

`ViolationR G Σ r` (new) says that the result's source shape `i` has the result's component `c`, that `Typing G Σ r.focus i = .violates`, and that `c` fails at the focus node when references are read from `certain` (positive) and `possible` (negative).

- **Alternative rejected:** compute over all terms. The assignment would not be finite.
- **Reason:** the theorem is about `Typing` on all terms. Only the computation is restricted, and `typingB_eq` proves the restriction exact, as [[decisions#Fast trusted code proven equal to its specification]] requires.

### Undetermined is a third outcome, not a violation

`validateSchema` returns `undetermined : List (Term × Nat)` beside `results`. The report conforms only when both are empty. In Turtle, each pair is written as `[] a lrsh:UndeterminedResult ; sh:focusNode x ; sh:sourceShape s`, with `lrsh:` = `https://volland.github.io/rdf-lean/ns/shacl#`, and `sh:conforms false`. The command line exits with 0 when the data conforms and with 1 otherwise, for a violation and for an undetermined focus node alike. The report node gives the reason: `lrsh:reason "violation"` when there is a `sh:ValidationResult`, otherwise `lrsh:reason "undetermined"`.

- **Alternative rejected:** a new exit code 4 for "undetermined". `LeanRDF.Check.Verdict.exitCode` fixes 4 as `inconsistent`, and [[decisions#One verdict vocabulary for every tool]] fixes the codes for every LeanRDF tool. `leanrdf-shacl` does not import `Verdict`, but it already uses 3 for an input error as the vocabulary does, and an agent that read exit 4 from it would take the data for inconsistent. Exit 1 already means "does not conform" in `leanrdf-shacl` and "rejected" in `leanrdf-gate`; neither proves conformance, which is true of an undetermined node too.

- **Alternative rejected:** report an undetermined node as a `sh:ValidationResult`. `validateSchema_sound` would then be false, since no component is known to fail.
- **Alternative rejected:** treat undetermined as conforming. "Conforms" would then no longer be a theorem.
- **Reason:** each outcome stays a theorem: conforms, violates, undetermined. Motivated by [[decisions#SHACL Core with a validator proven against its semantics]] and, for the exit code, by [[decisions#One verdict vocabulary for every tool]].

### The gate rejects undetermined focus nodes

`Input.shapes : List Shape` becomes `Input.schema : Schema`, read with `readSchema`. `Checks.report` is the schema report. `Checks.pass` requires `conforms`, so an undetermined focus node rejects the delta with exit 1 and is listed among the reasons.

```lean
theorem admit_conforms (h : admit i = .ok rs) : SchemaConforms i.full i.schema
-- new corollary: the old statement for tree shapes
theorem admit_conforms_shapes (h : admit i = .ok rs) (hs : i.schema = Schema.ofShapes S) :
    DataConforms i.full S
theorem reject_sound (h : admit i = .error rej) : ∀ r ∈ rej.shacl, ViolationR i.full i.schema r
-- new: a ViolationR of a tree schema is a Violation
theorem violationR_ofShapes : ViolationR G (Schema.ofShapes S) r → Violation G r
```

- **Alternative rejected:** keep the gate on trees. Agent memories with recursive shapes, such as an `ex:reportsTo` chain of staff, could not be gated.
- **Alternative rejected:** admit with a warning when a focus node is undetermined. An admitted write must stand for a theorem.
- **Reason:** follows [[decisions#Admission is a pure function with theorems]]. With `admit_conforms_shapes` and `violationR_ofShapes`, the old guarantees hold for every non-recursive shapes graph.

## Constraints

- [[constraints#SHACL Core]] (SHACL §2 to §4) binds the components, targets and value nodes, and §3.4 leaves recursion open. It constrains [[openspec:shacl-core#Recursive shape semantics]] with `{strength: must}` for the non-recursive case (`typing_ofShapes`).
- A new Constraint, *Approximation fixpoint theory for recursive SHACL* (source: Bogaerts and Jakubowski, Fixpoint Semantics for Recursive SHACL, ICLP 2021 Technical Communications, EPTCS 345, pp. 41–47; Denecker, Marek and Truszczyński for AFT itself), binds the construction of `stable`, `certain` and `possible`. It constrains [[openspec:shacl-core#Recursive shape semantics]] with `{strength: must}`.
- The SHACL report vocabulary (§3.6) binds the report: undetermined nodes must not appear as `sh:ValidationResult`.

## Risks / Trade-offs

- **Other validators differ on recursive graphs.** TopBraid, pySHACL and rudof each choose their own treatment. → The oxilite comparison records each difference in `tg.md`. The simplification states the chosen semantics.
- **Proof effort.** Knaster–Tarski on `Assign`, the two monotonicity lemmas through every component (with each `xone` operand read from `V` in its own disjunct and from `W` in the others, and the qualified shapes and their siblings read with opposite polarities), and the equality of the finite iteration with `lfp` are new proofs. They are the bulk of the work. → `CompHoldsR` is defined by the same recursion as `CompHolds`, and `typing_ofShapes` is proven by induction on the tree, by showing that a non-recursive schema has a unique fixpoint.
- **Cost.** In the worst case, the alternating fixpoint is quadratic in `|D| · |Σ|` operator applications. → On stratified schemas, the alternation takes at most one round per stratum. The non-recursive path `validate` stays available and is used by the policy package.
- **The choice of orientation is ours.** Bogaerts and Jakubowski define the operator over conformance. We apply the same theory to the order-dual lattice, the violations. → The decision states it, and the scenarios fix the behaviour on the examples that distinguish the choices.

## Open Questions

- The SHACL 1.2 Core working drafts do not yet define recursive validation. If the Data Shapes Working Group adopts a semantics, a later change should compare the two and add a supersedes edge if they differ.
- Whether `lrsh:UndeterminedResult` should be an `rdfs:subClassOf sh:AbstractResult`. That would let SHACL tools show it, but it might also make them count it as a result.
