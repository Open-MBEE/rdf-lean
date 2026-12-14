import LeanRDFFuzz

/-! Build-time scenarios of `differential-testing › Seeded generation`, and checks of the pure
parts of the oracles. -/

namespace LeanRDF.Fuzz.Tests

-- @tg: verifies:: [[openspec:differential-testing#Seeded generation#The generator is fixed]] {level: unit}
-- The first three outputs of SplitMix64 from seed 0, as Vigna's `splitmix64.c` gives them.
#guard (Rng.ofSeed 0).outputs 3 == [0xE220A8397B1DCDAF, 0x6E789E6AA1B965F4, 0x06C45D188009454F]

-- A case depends on the seed, its number and its format only.
#guard Rng.forCase 0x1EAF 4000 == Rng.forCase 0x1EAF 4000 && Rng.forCase 0x1EAF 4000 != Rng.forCase 0x1EAF 4001
#guard Cli.caseRng 0x1EAF .ttl 7 != Cli.caseRng 0x1EAF .trig 7

-- The document oracle: equal canonical forms agree, one-sided acceptance disagrees, and an
-- oxilite failure that is not a verdict is not compared.
#guard Oracle.compareDocs (.accepted "a") (.accepted "a") == .agree
#guard Oracle.compareDocs (.accepted "a") (.accepted "b") == .disagree "dataset"
#guard Oracle.compareDocs (.rejected "x") (.accepted "a") == .disagree "acceptance"
#guard Oracle.compareDocs (.rejected "x") (.rejected "y") == .agree
#guard match Oracle.compareDocs (.accepted "a") (.error "e") with | .skipped _ => true | _ => false

-- oxilite's parse errors are recognised by their prefix; other errors are not parse errors.
-- Messages recorded from oxilite 0.10.0 (`fuzz/OXILITE_REV`).
#guard Oxilite.isParseError "error: error at 1:9: expected one of DESCRIBE, [_]"
#guard Oxilite.isParseError "error: error at 1:29: expected one of Duplicated variable name in SELECT, [_]"
#guard !Oxilite.isParseError "error: The service <http://x/> is not supported"

-- A structural mutant changes one hex digit of the digest, and only that.
#guard Cert.bumpDigest "sha256:00ab" 0 == "sha256:10ab" && Cert.bumpDigest "sha256:00ab" 1 == "sha256:01ab"

end LeanRDF.Fuzz.Tests
