import TrustTests.Support

/-! The lock, on fixture locks in `TrustTests/data/`: `lock-base.json` is a committed lock,
`lock-changed-axiom.json` what a change that adds `sorryAx` to `checkQuery_sound` regenerates,
and `lock-new-native.json` what a test with a new `native_decide` proof regenerates. -/

namespace LeanRDF.Trust.Tests

open Lean Elab Command

-- @tg: verifies:: [[openspec:trust-manifest#Manifest lock#A changed axiom fails CI]] {level: unit}
#eval show CommandElabM Unit from do
  let base ← readJson "TrustTests/data/lock-base.json"
  let changed ← readJson "TrustTests/data/lock-changed-axiom.json"
  expect (lockDiff base base).isEmpty "a lock differs from itself"
  let path : System.FilePath := ".lake/lock-test-committed.json"
  IO.FS.writeFile path (render base)
  -- the job compares without --update-lock: every difference is a problem, and it names the
  -- theorem with its old and new axioms
  let problems ← checkLock path changed false
  expect (!problems.isEmpty) "a changed axiom passes the lock check"
  expect (problems.any fun p =>
      (p.splitOn "LeanRDF.Cert.checkQuery_sound").length > 1 &&
      (p.splitOn "[Classical.choice, Quot.sound, propext] -> [Classical.choice, Quot.sound, propext, sorryAx]").length > 1)
    s!"the difference does not show the old and new axioms: {problems}"
  -- the committed lock is left as it was
  expect ((lockDiff (← readJson path) base).isEmpty) "the check rewrote the lock"

-- @tg: verifies:: [[openspec:trust-manifest#Manifest lock#A new native_decide use shows in the lock]] {level: unit}
#eval show CommandElabM Unit from do
  let base ← readJson "TrustTests/data/lock-base.json"
  let regenerated ← readJson "TrustTests/data/lock-new-native.json"
  let path : System.FilePath := ".lake/lock-test-updated.json"
  IO.FS.writeFile path (render base)
  let problems ← checkLock path regenerated true
  expect problems.isEmpty s!"--update-lock reports problems: {problems}"
  let updated ← readJson path
  let diff := lockDiff base updated
  expect (diff.size == 1 && (diff[0]!.splitOn "+ nativeDecide LeanRDF.Tests.Countermodels.new_native_test").length > 1)
    s!"the lock diff does not show the new declaration: {diff}"
  -- after the update the check passes
  expect (← checkLock path regenerated false).isEmpty "the updated lock still differs"
  -- and the file is sorted, keys included, as the generator writes it
  expect ((← IO.FS.readFile path) == render updated) "the lock is not written in its canonical form"

end LeanRDF.Trust.Tests
