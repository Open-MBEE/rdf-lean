module
public import LeanRDF.Entailment.Rule
public import LeanRDF.Entailment.Template
public import LeanRDF.Canon.Digest

@[expose] public section

/-!
# Certificate envelopes

A version-2 certificate carries an envelope: what the certificate is about and what it was
checked under. The envelope is untrusted metadata. `checkQuery` never reads it, and its
soundness theorem is unchanged. A checker verifies the envelope beside the proof, by
recomputing the digests from the files it read. A wrong envelope can therefore make a check
fail, never pass.

- `graph`, `query`: the digests (`Graph.digest`) of the data and the query;
- `rules`: a rule set's name and the digest of its canonical rendering (`rulesDigest`);
- `regime`, `theorem`: the entailment regime and the theorem an acceptance stands for;
- `checker`, `toolchain`: the package and version that wrote the certificate, and the Lean
  toolchain;
- `axioms` (optional): the names of the domain rules a certificate under domain rules rests on,
  and the digest of their canonical rendering (`axiomsDigest`). The `rules` digest is then the
  digest of the regime's rule system extended by them.
-/

namespace LeanRDF

/-- The release of the LeanRDF packages, as written in envelopes. `scripts/check_release.py`
checks it against the lakefiles. -/
def release : String := "0.13.0"

/-- The Lean toolchain, as written in envelopes. -/
def toolchain : String := "leanprover/lean4:v" ++ Lean.versionString

/-! ## The canonical rendering of rules -/

/-- A pattern: variables as `?name`, constants in N-Triples syntax. -/
def Pat.render : Pat → String
  | .var n => "?" ++ n
  | .const t => t.toNTriples
  | .triple s p o => "<<( " ++ s.render ++ " " ++ p.render ++ " " ++ o.render ++ " )>>"

/-- A triple pattern. -/
def TPat.render (t : TPat) : String := t.s.render ++ " " ++ t.p.render ++ " " ++ t.o.render

/-- A comparison operator, by its name. -/
def CmpOp.render : CmpOp → String
  | .lt => "lt"
  | .le => "le"
  | .eq => "eq"
  | .ne => "ne"
  | .ge => "ge"
  | .gt => "gt"

/-- An argument of a comparison: a variable as `?name`, a literal in N-Triples syntax. -/
def GArg.render : GArg → String
  | .var n => "?" ++ n
  | .lit l => (Term.lit l).toNTriples

-- @tg: implements:: [[openspec:rdfs-entailment#Value guards]]
-- @tg: implements:: [[openspec:rdfs-entailment#Value comparison guards]]
/-- A guard. The five guards of the base rule lists render as before the value guards were
added, so `rulesDigest` of `rdfsRules`, `rdfRules` and `owlRules` keeps its value; the datatype
IRIs of a value guard are written in N-Triples syntax. -/
def Guard.render : Guard → String
  | .containerMembership v => "containerMembership(?" ++ v ++ ")"
  | .stringLiteral v => "stringLiteral(?" ++ v ++ ")"
  | .langLiteral v => "langLiteral(?" ++ v ++ ")"
  | .dirLangLiteral v => "dirLangLiteral(?" ++ v ++ ")"
  | .illTypedString v => "illTypedString(?" ++ v ++ ")"
  | .valueIn v d => "valueIn(?" ++ v ++ ", " ++ (Term.iri d.iri).toNTriples ++ ")"
  | .containsIllTyped ds v =>
    "containsIllTyped(" ++ ", ".intercalate (ds.map fun d => (Term.iri d.iri).toNTriples) ++
      (if ds.isEmpty then "" else ", ") ++ "?" ++ v ++ ")"
  | .valueCompare op a b =>
    "valueCompare(" ++ op.render ++ ", " ++ a.render ++ ", " ++ b.render ++ ")"

/-- A rule as one line: name, body patterns, head, guards. -/
def Rule.render (r : Rule) : String :=
  r.name ++ ": " ++ " , ".intercalate (r.body.map TPat.render) ++ " => " ++ r.head.render ++
    (if r.guards.isEmpty then "" else " | " ++ " , ".intercalate (r.guards.map Guard.render)) ++ "\n"

/-- The digest of a rule list: SHA-256 of one line per rule, in list order. Any change to a
rule, or to the order, changes it. -/
def rulesDigest (rs : List Rule) : String :=
  "sha256:" ++ Hash.sha256 (String.join (rs.map Rule.render))

/-- The caps of a list rule expansion: the longest list a template is expanded for, and the
longest for a `pair` template. -/
structure ListCaps where
  maxList : Nat
  maxPair : Nat
  deriving Repr, DecidableEq

/-- The caps as the last line of a rule-system rendering. -/
def ListCaps.render (c : ListCaps) : String :=
  "caps: max-list-length=" ++ toString c.maxList ++ " max-pair-list-length=" ++
    toString c.maxPair ++ "\n"

-- @tg: implements:: [[openspec:certificate-check#Rules digest of a rule system]]
/-- The digest of a rule system: SHA-256 of one line per static rule (`Rule.render`), then one
line per list template (`ListTemplate.render`), then the caps. With no template it is
`rulesDigest rs`, so the digests of rule systems without templates do not change. It names the
templates, not their instances, so it does not depend on the data. -/
def rulesDigestWith (rs : List Rule) (ts : List ListTemplate) (caps : ListCaps) : String :=
  if ts.isEmpty then rulesDigest rs
  else "sha256:" ++ Hash.sha256 (String.join (rs.map Rule.render) ++
    String.join (ts.map ListTemplate.render) ++ caps.render)

/-- Without templates, the digest of a rule system is the digest of its rules. -/
theorem rulesDigestWith_nil (rs : List Rule) (caps : ListCaps) :
    rulesDigestWith rs [] caps = rulesDigest rs := by
  simp [rulesDigestWith]

-- @tg: implements:: [[openspec:domain-rules#Axioms in the envelope]]
/-- The digest of a list of domain rules: `rulesDigest` of the list, one canonical line per rule,
in the order of the file. -/
def axiomsDigest (R : List Rule) : String := rulesDigest R

/-- The digest of a rule system extended by domain rules `R`: the static rules followed by `R`,
then the templates and the caps. With no domain rules it is the digest of the rule system. -/
def rulesDigestUnder (rs : List Rule) (ts : List ListTemplate) (caps : ListCaps) (R : List Rule) :
    String :=
  rulesDigestWith (rs ++ R) ts caps

theorem rulesDigestUnder_nil (rs : List Rule) (ts : List ListTemplate) (caps : ListCaps) :
    rulesDigestUnder rs ts caps [] = rulesDigestWith rs ts caps := by
  simp [rulesDigestUnder]

namespace Cert

/-- The domain rules an envelope binds: their names, in order, and `axiomsDigest`. -/
structure AxiomsRef where
  names : List String
  digest : String
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The axioms reference of a list of domain rules. -/
def AxiomsRef.ofRules (R : List Rule) : AxiomsRef := ⟨R.map (·.name), axiomsDigest R⟩

/-- A rule set named in an envelope. -/
structure RulesRef where
  id : String
  digest : String
  deriving Repr, BEq, DecidableEq, Inhabited

-- @tg: implements:: [[openspec:certificates#Certificate format]] {since: "0.4.0"}
/-- The envelope of a version-2 certificate. -/
structure Envelope where
  graph : String
  query : String
  rules : RulesRef
  regime : String
  checker : String
  toolchain : String
  thm : String
  /-- The domain rules the certificate rests on; `none` for a certificate of a regime alone. -/
  axioms : Option AxiomsRef := none
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Fill an envelope from the data, the query and the rules a certificate was checked under. -/
def Envelope.build (g q : Graph) (rulesId : String) (rules : List Rule)
    (regime thm checker : String) : Except String Envelope := do
  return { graph := ← g.digest, query := ← q.digest,
           rules := { id := rulesId, digest := rulesDigest rules },
           regime, checker, toolchain := LeanRDF.toolchain, thm }

/-- Fill an envelope with a given rules digest (for a rule system, `rulesDigestWith`). -/
def Envelope.buildDigest (g q : Graph) (rulesId rulesDigest : String)
    (regime thm checker : String) : Except String Envelope := do
  return { graph := ← g.digest, query := ← q.digest,
           rules := { id := rulesId, digest := rulesDigest },
           regime, checker, toolchain := LeanRDF.toolchain, thm }

/-- Verify an envelope against what a checker read and the digest of the rule system it checks
under: the first field that does not match, as the reason of a rejection. -/
def Envelope.verifyDigest (e : Envelope) (g q : Graph) (rulesDigest : String) (regime : String) :
    Except String Unit := do
  unless e.axioms.isNone do
    throw "envelope: the certificate rests on domain rules; supply them with --axioms"
  unless e.regime == regime do throw "envelope: regime mismatch"
  unless e.graph == (← g.digest) do throw "envelope: graph digest mismatch"
  unless e.query == (← q.digest) do throw "envelope: query digest mismatch"
  unless e.rules.digest == rulesDigest do throw "envelope: rules digest mismatch"

-- @tg: implements:: [[openspec:domain-rules#Axioms in the envelope]]
/-- Verify an envelope against what a checker read under domain rules `R` (`[]` for none): the
axioms the envelope binds must be the rules supplied, by names and digest, and the rules digest
that of the regime's rule system extended by them. -/
def Envelope.verifyUnder (e : Envelope) (g q : Graph) (rulesDigest : String) (regime : String)
    (R : List Rule) : Except String Unit := do
  match e.axioms, R with
  | none, [] => pure ()
  | none, _ :: _ => throw "envelope: no domain rules are bound, but domain rules were supplied"
  | some _, [] =>
    throw "envelope: the certificate rests on domain rules; supply them with --axioms"
  | some a, _ =>
    unless a.names == R.map (·.name) do throw "envelope: axioms names mismatch"
    unless a.digest == axiomsDigest R do throw "envelope: axioms digest mismatch"
  { e with axioms := none }.verifyDigest g q rulesDigest regime

/-- Verify an envelope against what a checker read: the first field that does not match, as
the reason of a rejection. -/
def Envelope.verify (e : Envelope) (g q : Graph) (rules : List Rule) (regime : String) :
    Except String Unit :=
  e.verifyDigest g q (rulesDigest rules) regime

end Cert

end LeanRDF
