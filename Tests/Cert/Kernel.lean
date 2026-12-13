import LeanRDF

/-! Scenarios of `kernel-check`: the kernel checker on a small certificate, a guard it does not
evaluate, the bounds of a small certificate, and the kernel time at the bounds. The agreement of
the kernel and compiled checkers on the recorded corpus runs in the `check/` test driver. -/

namespace LeanRDF.Tests.CertKernel

open Vocab LeanRDF.Cert RDFS

private def ex (n : String) : Term := .iri ⟨"http://example.org/" ++ n⟩
private def T (s p o : Term) : Triple := ⟨s, p, o⟩
private def sc : Term := .iri rdfs.subClassOf
private def ty : Term := .iri rdf.type

/-! ## The certificate of `Tests/Cert/Check.lean` -/

private def gl : List Triple := [T (ex "A") sc (ex "B"), T (ex "B") sc (ex "C"), T (ex "x") ty (ex "A")]

/-- `ex:x rdf:type ex:C` by rdfs11 then rdfs9, with `_:who ↦ ex:x`. -/
private def qcert : Certificate :=
  { nodes := [ ⟨0, T (ex "A") sc (ex "B"), "fact", []⟩, ⟨1, T (ex "B") sc (ex "C"), "fact", []⟩,
               ⟨2, T (ex "x") ty (ex "A"), "fact", []⟩,
               ⟨3, T (ex "A") sc (ex "C"), "rdfs11", [0, 1]⟩,
               ⟨4, T (ex "x") ty (ex "C"), "rdfs9", [3, 2]⟩ ]
    goals := [4]
    mapping := [(⟨"who"⟩, ex "x")] }

private def ql : List Triple := [T (.bnode ⟨"who"⟩) ty (ex "C")]

-- @tg: verifies:: [[openspec:kernel-check#Kernel checker#The kernel accepts a small certificate]] {level: unit}
example : checkQueryK rdfsRules gl ql qcert = true := by decide +kernel

/- The kernel checker rejects what the compiled checker rejects: another goal, another
conclusion, a missing fact. -/
example : checkQueryK rdfsRules gl [T (ex "x") ty (ex "D")] qcert = false := by decide +kernel
example : checkK rdfsRules gl qcert (T (ex "x") ty (ex "B")) = false := by decide +kernel
example : checkK rdfsRules (gl.drop 1) qcert (T (ex "x") ty (ex "C")) = false := by decide +kernel
example : checkK rdfsRules gl qcert (T (ex "x") ty (ex "C")) = true := by decide +kernel

/-! ## A guard the kernel does not evaluate -/

/-- `rdf:_1 rdf:type rdfs:ContainerMembershipProperty` by a rule with a `containerMembership`
guard. -/
private def cmpG : List Triple := [T (ex "s") (.iri (rdf.member 1)) (ex "o")]
private def cmpCert : Certificate :=
  { nodes := [⟨0, T (ex "s") (.iri (rdf.member 1)) (ex "o"), "fact", []⟩,
              ⟨1, T (.iri (rdf.member 1)) ty (.iri rdfs.ContainerMembershipProperty),
                "rdfs-axiom-cmp-type", [0]⟩]
    goals := [1] }
private def cmpQ : List Triple := [T (.iri (rdf.member 1)) ty (.iri rdfs.ContainerMembershipProperty)]

-- @tg: verifies:: [[openspec:kernel-check#Kernel checker#A container guard is not kernel-safe]] {level: unit}
example : checkQueryK rdfsRules cmpG cmpQ cmpCert = false := by decide +kernel
#guard checkQueryB rdfsRules (Graph.ofList cmpG) (Graph.ofList cmpQ) cmpCert
#guard !cmpCert.isSmallK rdfsRules cmpG cmpQ

/-! ## Small certificates -/

private def C (i : Nat) : Term := .iri ⟨"http://example.org/vocabulary/class" ++ toString i⟩

/-- A chain `C0 ⊑ C1 ⊑ … ⊑ Cm`, the first `m` links of the data. -/
private def chainData (len : Nat) : List Triple := (List.range len).map fun i => T (C i) sc (C (i + 1))

/-- The `rdfs11` chain certificate: `m` facts, then `C0 ⊑ C(k+1)` from `C0 ⊑ Ck` and
`Ck ⊑ C(k+1)` for `k` from 1, `2m - 1` nodes in all. -/
private def chainCert (m : Nat) : Certificate :=
  { nodes := (List.range m).map (fun i => ⟨i, T (C i) sc (C (i + 1)), "fact", []⟩) ++
      (List.range (m - 1)).map fun j =>
        ⟨m + j, T (C 0) sc (C (j + 2)), "rdfs11", [if j = 0 then 0 else m + j - 1, j + 1]⟩
    goals := [2 * m - 2] }

/-- Eight query triples: `C0 ⊑ C(m-7)` to `C0 ⊑ Cm`. -/
private def chainQuery (m : Nat) : List Triple := (List.range 8).map fun i => T (C 0) sc (C (m - 7 + i))

-- @tg: verifies:: [[openspec:kernel-check#Small certificates#A certificate over the bounds is not small]] {level: unit}
example : (chainCert 17).nodes.length = 33 ∧
    (chainCert 17).isSmallK rdfsRules (chainData 17) (chainQuery 17) = false := by decide +kernel
example : (chainCert 16).isSmallK rdfsRules (chainData 64) (chainQuery 16) = true := by decide +kernel
example : (chainCert 16).isSmallK rdfsRules (chainData 65) (chainQuery 16) = false := by decide +kernel
example : (chainCert 16).isSmallK rdfsRules (chainData 64) (chainQuery 16 ++ [T (C 0) sc (C 1)]) = false := by
  decide +kernel

-- @tg: verifies:: [[openspec:kernel-check#Small certificates#Kernel time on the largest small certificate]] {level: unit}
/-- At the bounds: 64 data triples, 8 query triples, 31 nodes (the largest odd chain within 32).
Measured at about 1.5 s on Lean 4.37.0-rc1. -/
theorem chain_at_bounds : (Graph.ofList (chainData 64)).RDFSEntails (Graph.ofList (chainQuery 16)) :=
  checkQueryK_sound (c := chainCert 16) (by decide +kernel)

end LeanRDF.Tests.CertKernel
