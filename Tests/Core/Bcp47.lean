import LeanRDF

/-! Scenarios of `rdf-core#Language tag conformance`: the BCP 47 decider on the examples of
BCP 47 Appendix A and on malformed tags. `Bcp47.isWellFormed_iff` proves the decider equal to the
grammar; its axioms are pinned in `Tests/Core/Axioms.lean`. -/

namespace LeanRDF.Tests.Bcp47

open LeanRDF.Bcp47

-- @tg: verifies:: [[openspec:rdf-core#Language tag conformance#Well-formed tags are accepted]] {level: unit}
#guard ["en", "en-US", "zh-Hant-TW", "sl-rozaj-biske", "de-CH-1901", "en-a-bbb-x-a-ccc",
  "x-whatever", "i-klingon"].all isWellFormed

-- BCP 47 Appendix A
#guard ["de", "fr", "ja", "i-enochian", "zh-Hant", "zh-Hans", "sr-Cyrl", "sr-Latn",
  "zh-cmn-Hans-CN", "cmn-Hans-CN", "zh-yue-HK", "yue-HK", "zh-Hans-CN", "sr-Latn-RS",
  "sl-rozaj", "sl-rozaj-biske", "sl-nedis", "de-CH-1901", "sl-IT-nedis", "hy-Latn-IT-arevela",
  "de-DE", "en-US", "es-419", "de-CH-x-phonebk", "az-Arab-x-AZE-derbend", "x-whatever",
  "qaa-Qaaa-QM-x-southern", "de-Qaaa", "sr-Latn-QM", "sr-Qaaa-RS", "en-US-u-islamcal",
  "zh-CN-a-myext-x-private", "en-a-myext-b-another"].all isWellFormed

-- case-insensitive, and grandfathered in any case
#guard ["EN-us", "SGN-be-FR", "ZH-min-NAN"].all isWellFormed

-- @tg: verifies:: [[openspec:rdf-core#Language tag conformance#Malformed tags are rejected]] {level: unit}
#guard ["en-a-b", "en--US", "abcdefghi", "en-x", "123", "en-US-"].all (!isWellFormed ·)

-- a one-letter language, the empty tag, a non-ASCII subtag
#guard ["a-DE", "", "en-é"].all (!isWellFormed ·)

-- the decider is the grammar
example (s : String) : isWellFormed s = true ↔ WellFormed s := isWellFormed_iff s

end LeanRDF.Tests.Bcp47
