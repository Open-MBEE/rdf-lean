import LeanRDFCheck.Regime

/-!
# The kernel regime checker

`checkRegimeK` is `checkRegime` over the kernel checker of `LeanRDF.Cert.Kernel`: data and query
are lists of triples, so `decide +kernel` can evaluate it on literals. Under `owl` and `el` it
checks with the regime's fixed rule list, without the list rules that `Regime.rulesFor` adds for
the data, so a certificate that uses a list rule is not small. It takes the regime as an argument
and never reads a certificate's envelope: the envelope's digests are SHA-256 over RDFC-1.0
canonical N-Quads, which the kernel does not reduce. `checkRegimeK_sound` follows from
`checkQueryK_ok` and the soundness theorems of the regime's rule list, so the kernel path proves
the same theorem as the compiled tool.
-/

namespace LeanRDF.Check

open Cert

/-- Simple entailment needs a well-formed query; this is `queryWellFormed` over a list. -/
def queryWellFormedK (ql : List Triple) : Bool := ql.all (fun t => decide t.WellFormed)

theorem queryWellFormedK_ok {ql : List Triple} (h : queryWellFormedK ql = true) :
    queryWellFormed (Graph.ofList ql) = true := by
  unfold queryWellFormed
  rw [List.all_eq_true]
  intro t ht
  exact List.all_eq_true.1 h t (Graph.mem_ofList.1 (Graph.mem_toList.1 ht))

-- @tg: implements:: [[openspec:kernel-check#Kernel checker soundness]]
/-- Check a certificate for the query `ql` over the data `gl` under a regime, with the kernel
checker. -/
def checkRegimeK (r : Regime) (gl ql : List Triple) (c : Certificate) : Bool :=
  match r with
  | .simple => queryWellFormedK ql && checkQueryK r.rules gl ql c
  | _ => checkQueryK r.rules gl ql c

-- @tg: implements:: [[openspec:kernel-check#Kernel checker soundness]]
/-- Soundness: an accepted kernel check proves the regime's entailment of the literal query by
the literal data. Under `owl` and `el` the kernel checks with the fixed rule list, without the
list rules of the data (`Regime.rulesFor`), and soundness comes from that list's theorems. -/
theorem checkRegimeK_sound {r : Regime} {gl ql : List Triple} {c : Certificate}
    (h : checkRegimeK r gl ql c = true) : r.Entails (Graph.ofList gl) (Graph.ofList ql) := by
  cases r with
  | simple =>
    simp only [checkRegimeK, Bool.and_eq_true] at h
    exact checkQuery_sound_simple (queryWellFormed_spec (queryWellFormedK_ok h.1)) (checkQueryK_ok h.2)
  | rdf => exact checkQuery_sound_rdf (checkQueryK_ok h)
  | rdfs => exact checkQuery_sound (checkQueryK_ok h)
  | owl => exact Derives.owl_sound_graph c.mu (checkQuery_derives (checkQueryK_ok h))
  | el => exact Derives.el_sound_graph c.mu (checkQuery_derives (checkQueryK_ok h))

end LeanRDF.Check
