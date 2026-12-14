import TrustAll
import TrustTests.Support

/-! Trusted executables, pins, the comparator configuration and the simplifications. -/

namespace LeanRDF.Trust.Tests

open Lean Elab Command

-- @tg: verifies:: [[openspec:trust-manifest#Trusted executables and source digests#The checker's sources are listed]] {level: unit}
#eval show CommandElabM Unit from do
  let root ← repoRoot
  let some e := trustedExecutables.find? (·.name == "leanrdf-check") | throwError "no leanrdf-check"
  let j ← executableEntry root e
  let files ← IO.ofExcept ((← IO.ofExcept (j.getObjVal? "files")).getArr?)
  let paths ← files.mapM fun f => IO.ofExcept (f.getObjValAs? String "path")
  for p in ["check/CheckMain.lean", "LeanRDF/Cert/Check.lean"] do
    expect (paths.contains p) s!"{p} is not listed"
  expect (!paths.any (·.startsWith "elpi/")) "a file of elpi/ is listed"
  for f in files do
    let d ← IO.ofExcept (f.getObjValAs? String "sha256")
    expect (d.length == 64 && d.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) s!"digest {d}"
  -- the digest of the executable is over the sorted `sha256sum` lines
  let pairs ← files.mapM fun f => do
    return (← IO.ofExcept (f.getObjValAs? String "path"), ← IO.ofExcept (f.getObjValAs? String "sha256"))
  expect ((j.getObjValAs? String "digest").toOption == some (listDigest pairs)) "executable digest"
  -- SHA-256 itself, on the FIPS 180-4 example
  expect (LeanRDF.Canon.sha256 "abc" == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") "sha256"

-- @tg: verifies:: [[openspec:trust-manifest#Pins agree with the manifest#A pin and the manifest agree]] {level: unit}
#eval show CommandElabM Unit from do
  let root ← repoRoot
  let env ← getEnv
  let pins ← readPins root
  let some p := pins.find? fun p => p.name == `LeanRDF.Triple.mk?_wellFormed && p.file == "Tests/Core/Axioms.lean"
    | throwError "the pin of mk?_wellFormed is not read"
  expect (p.axioms == #[`propext]) s!"pin {p.axioms}"
  let t : MainTheorem :=
    { name := p.name, package := "leanrdf", claim := "-", requirement := "openspec:rdf-core#Generalized triples" }
  let j ← theoremEntry env t
  expect ((j.getObjValAs? (Array String) "axioms").toOption == some #["propext"]) s!"manifest {j.compress}"
  -- every pin of the proven packages agrees
  let ts ← readTheorems (root / theoremsPath)
  let errs ← checkPins pins (fun n => (env.find? n).isSome) (axiomsOf env) (fun n => ts.any (·.name == n))
  expect errs.isEmpty s!"pins disagree: {errs}"
  expect (pins.size ≥ 61) s!"only {pins.size} pins read"
  -- a pin that disagrees is reported
  let wrong := { p with axioms := #[`propext, `Quot.sound] }
  let errs ← checkPins #[wrong] (fun _ => true) (axiomsOf env) (fun _ => true)
  expect (errs.size == 1) s!"a wrong pin is not reported: {errs}"

-- @tg: verifies:: [[openspec:trust-manifest#Comparator configuration#The core comparator configuration]] {level: unit}
#eval show CommandElabM Unit from do
  let root ← repoRoot
  let ts ← readTheorems (root / theoremsPath)
  let out : System.FilePath := ".lake/comparator-test"
  let _ ← writeComparator ts out
  let j ← readJson (out / "root" / "comparator.json")
  let names ← IO.ofExcept (j.getObjValAs? (Array String) "theorem_names")
  for n in ["LeanRDF.Cert.Challenge.checkQuery_sound", "LeanRDF.Canon.Challenge.canonical_iso",
            "LeanRDF.Model.Challenge.checkCountermodel_sound_rdfs"] do
    expect (names.contains n) s!"{n} is not in root/comparator.json"
  -- every name of the recorded run, package by package, is generated
  for d in ← (root / "docs/perf-10x/paranoid/comparator/2e68357").readDir do
    let old ← readJson (d.path / "comparator.json")
    let new ← readJson (out / d.fileName / "comparator.json")
    let o ← IO.ofExcept (old.getObjValAs? (Array String) "theorem_names")
    let n ← IO.ofExcept (new.getObjValAs? (Array String) "theorem_names")
    for x in o do expect (n.contains x) s!"{d.fileName}: {x} is not generated"
    expect (old.getObjValD "permitted_axioms" == new.getObjValD "permitted_axioms") "permitted_axioms"
    expect (old.getObjValD "challenge_module" == new.getObjValD "challenge_module") "challenge_module"

-- @tg: verifies:: [[openspec:trust-manifest#Manifest generation#Simplifications are listed with their impact]] {level: unit}
#eval show CommandElabM Unit from do
  let src ← IO.FS.readFile ((← repoRoot) / simplificationsPath)
  let ss := parseSimplifications src
  let sections := (src.splitOn "\n").filter (·.startsWith "## ")
  expect (ss.size == sections.length) s!"{ss.size} entries for {sections.length} sections"
  expect (ss.all (!·.impact.isEmpty)) "a simplification has no impact"
  expect (ss.any fun s => s.title == "Interpretations in universe zero" && s.impact == "soundness-neutral")
    "the first simplification is not read"

end LeanRDF.Trust.Tests
