import LeanRDF

/-! Scenarios of `rdf-core#IRI conformance`: the RFC 3987 recognizer on the examples of
RFC 3986 §1.1.2 and RFC 3987 §3.1, and on malformed IRIs. The recognizer is tested, not proven
(tg.md decision "BCP 47 proven, RFC 3987 tested"). -/

namespace LeanRDF.Tests.Rfc3987

open LeanRDF.Rfc3987

-- @tg: verifies:: [[openspec:rdf-core#IRI conformance#Valid IRIs are accepted]] {level: unit}
#guard ["http://example.org/a?b#c", "urn:isbn:0451450523", "http://[::1]:80/",
  "scheme:!$%25&'()*+,-./0123456789:/@~?#", "http://例え.テスト/パス"].all isAbsoluteIri

-- RFC 3986 §1.1.2
#guard ["ftp://ftp.is.co.za/rfc/rfc1808.txt", "http://www.ietf.org/rfc/rfc2396.txt",
  "ldap://[2001:db8::7]/c=GB?objectClass?one", "mailto:John.Doe@example.com",
  "news:comp.infosystems.www.servers.unix", "tel:+1-816-555-1212", "telnet://192.0.2.16:80/",
  "urn:oasis:names:specification:docbook:dtd:xml:4.1.2"].all isAbsoluteIri

-- RFC 3987 §3.1, and IP literals of RFC 3986 §3.2.2
#guard ["http://www.example.org/red%09ros%C3%A9#red", "http://www.example.org/D%C3%BCrst",
  "http://www.example.org/Dürst", "http://[v7.abc]/", "http://[1:2:3:4:5:6:7:8]/",
  "http://[::ffff:192.0.2.1]/", "http://user:pw@host:8080/p", "file:///etc/passwd"].all isAbsoluteIri

-- @tg: verifies:: [[openspec:rdf-core#IRI conformance#Invalid IRIs are rejected]] {level: unit}
#guard ["http://example.org/a b", "http://example.org/%zz", "1http://x", "http://[::1/",
  "http://example.org/a#b#c"].all (!isAbsoluteIri ·)

-- the failing part is named
#guard (match check "http://example.org/%zz" with | .error e => e | .ok () => "") == "path"
#guard (match check "http://[1::2::3]/" with | .error e => e | .ok () => "") == "IP literal"
#guard (match check "http://h:8x/" with | .error e => e | .ok () => "") == "port"
#guard (match check "noscheme" with | .error e => e | .ok () => "") == "scheme"

end LeanRDF.Tests.Rfc3987
