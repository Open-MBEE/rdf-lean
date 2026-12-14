## Context

- A `Rule` is `{name, body : List TPat, head : TPat, guards : List Guard}`; `checkQuery rules g q c` looks rules up by name, so a rule list may be extended. `Rule.SoundIn C r` says a rule holds in every interpretation of class `C`; `Derives.satisfies_graph` turns sound rules into satisfaction.
- Countermodels are finite `Presentation`s with sorts; `checkCountermodel` decides the regime's conditions and the query's failure (`checkCountermodel_sound_rdfs`).
- Envelopes bind the data, the query, the rules digest and the regime (`Envelope.verifyDigest`).
- The policy decision (`add-policy-decisions`) takes membership in the assignee class from RDFS entailment, so a rule deriving `?x a ex:NDAHolder` can make a permission apply.

## Goals / Non-Goals

**Goals:**
- Rules a user writes, named, taken as axioms; verdicts that are theorems about `g ∪ R`.
- One syntax, read by a parser with positioned errors and bounded input.
- Envelopes that bind the rules; nothing changes without them.

**Non-Goals:**
- Proving that the rules are right. They are trusted input.
- Completeness under domain rules: no fragment theorem, and a countermodel the guard-free check cannot confirm gives unknown.
- Rules with several head triples, existential heads (blank nodes), negation or arithmetic.
- Domain rules with `--datatypes`, memory certificates (`--statements`) or `--emit-lean`.

## Decisions

### Domain rules are trusted axioms

A rule set `R` is a set of axioms: `I.SatisfiesRules R` restricts the interpretations, and `g.RDFSEntailsUnder R q` is `∀ I, IsRDFS I → SatisfiesRules R → I ⊨ g → I ⊨ q`. A rule of `R` is then sound in the class "regime ∧ satisfies R" by definition (`Rule.soundIn_satisfies`), so the existing checkers prove `g ∪ R ⊨ q` with the rule list `regimeRules ++ R` (`rulesUnder_sound`). Verdicts list the rules, their digest and "trusted input".

- **Alternative rejected:** prove domain rules against an ontology (for example as OWL axioms). Most business rules are not expressible there, and the rules would still be trusted.
- **Alternative rejected:** add the rules' conclusions to the data. The verdict would hide what it rests on.

### N3 subset for domain rules

Rules are N3 `{ body } => { head } .` with a `# name:` comment, `?v` variables, prefixes and the terms of Turtle, and `math:` comparisons as value guards. The Turtle parser reads each block, after variables are mapped into a reserved namespace.

- **Alternative rejected:** a Datalog syntax (`head :- body.`). It needs its own syntax for IRIs and literals, which N3 takes from Turtle, and N3 reasoners (EYE) read the same files.
- **Alternative rejected:** SHACL rules or SWRL. Heavier syntax, and neither has a small Horn subset that maps one to one to `Rule`.

### Countermodels check domain rules over sorts

`checkRulesModel` evaluates each rule of `R` over the sorts of a countermodel, for every assignment of its body variables (within a budget), and ignores its guards. A model accepted this way satisfies the rule (`ruleOK_sound`), because ignoring a guard only weakens the body. A model that satisfies a rule only because a comparison fails is rejected, and `leanrdf-decide` answers unknown.

- **Alternative rejected:** evaluate guards over sorts. A sort is not a literal value; the check would need the value of every literal sort, and its soundness proof would follow the D-interpretation, for little gain in the policy use case.

## Constraints

- [[decisions#Axiom-clean library]] binds every theorem (must).
- [[decisions#Rules digest from a canonical rendering]] binds the axioms digest (must).

## Risks / Trade-offs

- **A wrong rule gives a correct theorem about a wrong premise.** → The verdict names the rules and their digest, and the envelope binds them.
- **A rule with many body variables makes the countermodel check exponential.** → The rule check has its own budget (`--max-assignments`); over it, the verdict is unknown.
- **Rule names could shadow regime rules.** → Names of the regime's rules and `fact` are refused.
