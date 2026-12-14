module
public import LeanRDF.Entailment.Soundness

@[expose] public section

/-!
# Domain rules as axioms

A domain rule is a `Rule` a user writes: a Horn clause over triple patterns, such as "a contractor
with an active NDA may read the design documents". No W3C semantics makes it true, so LeanRDF
does not prove it sound; it takes it as an *axiom*. An interpretation satisfies a rule when the
rule, read as a Horn clause over the interpretation's extension, holds in it
(`SimpleInterp.SatisfiesRule`), through the same pattern semantics that `Rule.SoundIn` uses for
the rules of the regimes.

Entailment under a set `R` of axioms (`Graph.SimpleEntailsUnder`, `RDFEntailsUnder`,
`RDFSEntailsUnder`) quantifies over the interpretations of the regime that satisfy every rule of
`R`: `g ∪ R ⊨ q`. With `R = []` it is the entailment of the regime (`…EntailsUnder_nil`). A rule
of `R` is sound in those interpretations by definition (`Rule.soundIn_satisfies`), so a
derivation by the regime's rules followed by `R` is sound for entailment under `R`
(`rulesUnder_sound`). The trust moves to the rules the user wrote, and nowhere else.
-/

namespace LeanRDF

/-- An interpretation satisfies a rule: under every blank-node mapping and every substitution
whose guards hold, true body instances make the head instance true. This is `Rule.SoundIn` for
the one interpretation `I`. -/
def SimpleInterp.SatisfiesRule (I : SimpleInterp) (r : Rule) : Prop :=
  ∀ (A : BlankNode → I.Dom) (σ : Subst), (∀ gd ∈ r.guards, gd.Holds σ) →
    (∀ b ∈ r.body, I.Holds A (b.apply σ)) → I.Holds A (r.head.apply σ)

/-- An interpretation satisfies every rule of a list. -/
def SimpleInterp.SatisfiesRules (I : SimpleInterp) (R : List Rule) : Prop :=
  ∀ r ∈ R, I.SatisfiesRule r

/-- Every interpretation satisfies the empty list of rules. -/
theorem SimpleInterp.satisfiesRules_nil (I : SimpleInterp) : I.SatisfiesRules [] :=
  fun _ h => absurd h List.not_mem_nil

/-- A rule of `R` is sound in the interpretations that satisfy `R`: the axioms are sound by
assumption. -/
theorem Rule.soundIn_satisfies {R : List Rule} {r : Rule} (hr : r ∈ R) :
    r.SoundIn (fun I => I.SatisfiesRules R) :=
  fun _ hI A σ hg hb => hI r hr A σ hg hb

-- @tg: implements:: [[openspec:domain-rules#Entailment under domain rules]]
/-- The rules of a regime followed by domain rules `R` are sound in the interpretations of the
regime's class that satisfy `R`. -/
theorem rulesUnder_sound {C : SimpleInterp → Prop} {rules R : List Rule}
    (hr : ∀ r ∈ rules, r.SoundIn C) :
    ∀ r ∈ rules ++ R, r.SoundIn (fun I => C I ∧ I.SatisfiesRules R) := by
  intro r hm
  rcases List.mem_append.1 hm with hm | hm
  · exact (hr r hm).mono fun _ h => h.1
  · exact (Rule.soundIn_satisfies hm).mono fun _ h => h.2

namespace Graph

-- @tg: implements:: [[openspec:domain-rules#Entailment under domain rules]]
/-- Simple entailment under domain rules `R`: every simple interpretation that satisfies every
rule of `R` and satisfies `g` satisfies `h`. -/
def SimpleEntailsUnder (R : List Rule) (g h : Graph) : Prop :=
  ∀ I : SimpleInterp, I.SatisfiesRules R → I.Satisfies g → I.Satisfies h

/-- RDF entailment under domain rules `R`. -/
def RDFEntailsUnder (R : List Rule) (g h : Graph) : Prop :=
  ∀ I : DInterp, I.IsRDF → I.SatisfiesRules R → I.Satisfies g → I.Satisfies h

/-- RDFS entailment under domain rules `R`. -/
def RDFSEntailsUnder (R : List Rule) (g h : Graph) : Prop :=
  ∀ I : DInterp, I.IsRDFS → I.SatisfiesRules R → I.Satisfies g → I.Satisfies h

-- @tg: implements:: [[openspec:domain-rules#No axioms is the regime]]
/-- With no domain rules, simple entailment under them is simple entailment. -/
theorem simpleEntailsUnder_nil {g h : Graph} : g.SimpleEntailsUnder [] h ↔ g.SimpleEntails h :=
  ⟨fun e I => e I I.satisfiesRules_nil, fun e I _ => e I⟩

/-- With no domain rules, RDF entailment under them is RDF entailment. -/
theorem rdfEntailsUnder_nil {g h : Graph} : g.RDFEntailsUnder [] h ↔ g.RDFEntails h :=
  ⟨fun e I hI => e I hI I.satisfiesRules_nil, fun e I hI _ => e I hI⟩

/-- With no domain rules, RDFS entailment under them is RDFS entailment. -/
theorem rdfsEntailsUnder_nil {g h : Graph} : g.RDFSEntailsUnder [] h ↔ g.RDFSEntails h :=
  ⟨fun e I hI => e I hI I.satisfiesRules_nil, fun e I hI _ => e I hI⟩

/-- Entailment without axioms is entailment under any axioms: adding rules removes
interpretations. -/
theorem RDFSEntails.under {g h : Graph} (e : g.RDFSEntails h) (R : List Rule) :
    g.RDFSEntailsUnder R h :=
  fun I hI _ => e I hI

end Graph

end LeanRDF
