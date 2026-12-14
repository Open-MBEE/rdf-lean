module

@[expose] public section

/-!
# RFC 3987 IRIs

A recognizer of the `IRI` production of RFC 3987 §2.2, which RDF 1.2 Concepts §3.2 requires of
every IRI in an RDF graph:

```
IRI            = scheme ":" ihier-part [ "?" iquery ] [ "#" ifragment ]
scheme         = ALPHA *( ALPHA / DIGIT / "+" / "-" / "." )
ihier-part     = "//" iauthority ipath-abempty / ipath-absolute / ipath-rootless / ipath-empty
iauthority     = [ iuserinfo "@" ] ihost [ ":" port ]
iuserinfo      = *( iunreserved / pct-encoded / sub-delims / ":" )
ihost          = IP-literal / IPv4address / ireg-name
IP-literal     = "[" ( IPv6address / IPvFuture ) "]"
IPvFuture      = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )
ireg-name      = *( iunreserved / pct-encoded / sub-delims )
port           = *DIGIT
ipath-abempty  = *( "/" isegment )
ipath-absolute = "/" [ isegment-nz *( "/" isegment ) ]
ipath-rootless = isegment-nz *( "/" isegment )
ipchar         = iunreserved / pct-encoded / sub-delims / ":" / "@"
iquery         = *( ipchar / iprivate / "/" / "?" )
ifragment      = *( ipchar / "/" / "?" )
iunreserved    = ALPHA / DIGIT / "-" / "." / "_" / "~" / ucschar
```

`IPv4address` is not checked on its own: its strings are `ireg-name` strings already. The
recognizer is tested on vectors and the W3C syntax suites, not proven; it only decides which
input is read, and no theorem depends on it.
-/

namespace LeanRDF.Rfc3987

/-! ## Character classes -/

/-- `ALPHA`. -/
def isAlpha (c : Char) : Bool := c.isAlpha

/-- `DIGIT`. -/
def isDigit (c : Char) : Bool := c.isDigit

/-- `HEXDIG`, either case. -/
def isHex (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- `sub-delims` (RFC 3986 §2.2). -/
def isSubDelim (c : Char) : Bool := "!$&'()*+,;=".contains c

/-- `unreserved` (RFC 3986 §2.3). -/
def isUnreserved (c : Char) : Bool := c.isAlpha || c.isDigit || "-._~".contains c

/-- `ucschar` (RFC 3987 §2.2). -/
def isUcschar (c : Char) : Bool :=
  let n := c.toNat
  (0xA0 ≤ n && n ≤ 0xD7FF) || (0xF900 ≤ n && n ≤ 0xFDCF) || (0xFDF0 ≤ n && n ≤ 0xFFEF) ||
  (0x10000 ≤ n && n ≤ 0xEFFFD && n % 0x10000 ≤ 0xFFFD)

/-- `iprivate` (RFC 3987 §2.2). -/
def isIprivate (c : Char) : Bool :=
  let n := c.toNat
  (0xE000 ≤ n && n ≤ 0xF8FF) || (0xF0000 ≤ n && n ≤ 0xFFFFD) || (0x100000 ≤ n && n ≤ 0x10FFFD)

/-- `iunreserved`. -/
def isIunreserved (c : Char) : Bool := isUnreserved c || isUcschar c

/-! ## Runs of characters -/

/-- Every character is in `ok`, or starts a `pct-encoded` triplet when `pct` is set. -/
def charsOk (pct : Bool) (ok : Char → Bool) : List Char → Bool
  | [] => true
  | '%' :: a :: b :: rest => pct && isHex a && isHex b && charsOk pct ok rest
  | c :: rest => ok c && charsOk pct ok rest

/-- `ipchar` without `pct-encoded`. -/
def isIpchar (c : Char) : Bool := isIunreserved c || isSubDelim c || c == ':' || c == '@'

/-- Split at the first character satisfying `p`. -/
def splitAt (p : Char → Bool) (cs : List Char) : List Char × List Char :=
  (cs.takeWhile (fun c => !p c), cs.dropWhile (fun c => !p c))

/-! ## IP literals -/

/-- `h16 = 1*4HEXDIG`. -/
def isH16 (cs : List Char) : Bool := 1 ≤ cs.length && cs.length ≤ 4 && cs.all isHex

/-- `dec-octet`: 0 to 255 with no leading zero. -/
def isDecOctet (cs : List Char) : Bool :=
  1 ≤ cs.length && cs.length ≤ 3 && cs.all isDigit &&
  (cs.length == 1 || cs.head? != some '0') &&
  (String.ofList cs).toNat! ≤ 255

/-- `IPv4address = dec-octet "." dec-octet "." dec-octet "." dec-octet`. -/
def isIPv4 (cs : List Char) : Bool :=
  let parts := cs.splitOn '.'
  parts.length == 4 && parts.all isDecOctet

/-- The number of 16-bit pieces of a run of `h16` groups separated by `:`, whose last group may
be an IPv4 address (two pieces); `none` when a group is malformed. -/
def pieces (groups : List (List Char)) : Option Nat :=
  match groups.reverse with
  | [] => some 0
  | last :: init =>
    if init.all isH16 then
      if isH16 last then some (init.length + 1)
      else if isIPv4 last then some (init.length + 2)
      else none
    else none

/-- `IPv6address` (RFC 3986 §3.2.2): eight pieces, or fewer with one `::`. -/
def isIPv6 (cs : List Char) : Bool :=
  let s := String.ofList cs
  match s.splitOn "::" with
  | [whole] =>
    pieces (whole.toList.splitOn ':') == some 8
  | [l, r] =>
    let lg := if l.isEmpty then some 0 else pieces (l.toList.splitOn ':')
    let rg := if r.isEmpty then some 0 else pieces (r.toList.splitOn ':')
    match lg, rg with
    | some a, some b =>
      -- an IPv4 tail is allowed on the right only
      (l.isEmpty || (l.toList.splitOn ':').all isH16) && a + b ≤ 7
    | _, _ => false
  | _ => false

/-- `IPvFuture = "v" 1*HEXDIG "." 1*( unreserved / sub-delims / ":" )`. -/
def isIPvFuture : List Char → Bool
  | v :: rest =>
    (v == 'v' || v == 'V') &&
    let (hex, tail) := splitAt (· == '.') rest
    match tail with
    | '.' :: more =>
      !hex.isEmpty && hex.all isHex && !more.isEmpty &&
        more.all (fun c => isUnreserved c || isSubDelim c || c == ':')
    | _ => false
  | [] => false

/-! ## The parts of an IRI -/

/-- `iauthority`: `[ iuserinfo "@" ] ihost [ ":" port ]`. -/
def checkAuthority (cs : List Char) : Except String Unit := do
  let (user, hostPort) :=
    match splitAt (· == '@') cs with
    | (u, '@' :: hp) => (some u, hp)
    | _ => (none, cs)
  if let some u := user then
    unless charsOk true (fun c => isIunreserved c || isSubDelim c || c == ':') u do
      throw "userinfo"
  match hostPort with
  | '[' :: rest =>
    let (lit, after) := splitAt (· == ']') rest
    match after with
    | ']' :: port =>
      unless isIPv6 lit || isIPvFuture lit do throw "IP literal"
      match port with
      | [] => pure ()
      | ':' :: digits => unless digits.all isDigit do throw "port"
      | _ => throw "host"
    | _ => throw "IP literal"
  | _ =>
    let (host, port) := splitAt (· == ':') hostPort
    unless charsOk true (fun c => isIunreserved c || isSubDelim c) host do throw "host"
    match port with
    | [] => pure ()
    | _ :: digits => unless digits.all isDigit do throw "port"

/-- A path: `isegment`s separated by `/`. -/
def checkPath (cs : List Char) : Except String Unit :=
  unless charsOk true (fun c => isIpchar c || c == '/') cs do throw "path"

/-- `ihier-part`. -/
def checkHier : List Char → Except String Unit
  | '/' :: '/' :: rest =>
    let (auth, path) := splitAt (· == '/') rest
    do checkAuthority auth; checkPath path
  | cs => checkPath cs

-- @tg: implements:: [[openspec:rdf-core#IRI conformance]]
/-- Check a string against the `IRI` production of RFC 3987 §2.2, naming the part that fails. -/
def check (s : String) : Except String Unit := do
  let cs := s.toList
  let (scheme, rest) := splitAt (· == ':') cs
  match scheme with
  | c :: more =>
    unless isAlpha c && more.all (fun c => isAlpha c || isDigit c || "+-.".contains c) do
      throw "scheme"
  | [] => throw "scheme"
  let rest ← match rest with
    | ':' :: r => pure r
    | _ => throw "scheme"
  let (beforeFrag, frag) := splitAt (· == '#') rest
  let (hier, query) := splitAt (· == '?') beforeFrag
  checkHier hier
  match query with
  | '?' :: q =>
    unless charsOk true (fun c => isIpchar c || isIprivate c || c == '/' || c == '?') q do
      throw "query"
  | _ => pure ()
  match frag with
  | '#' :: f =>
    unless charsOk true (fun c => isIpchar c || c == '/' || c == '?') f do throw "fragment"
  | _ => pure ()

/-- Check the scheme of a reference (RFC 3987 §2.2, `IRI-reference`): when its first path
segment has a colon, the reference is an IRI and the part before the colon is its scheme, since
an `irelative-ref` has no colon there (`ipath-noscheme`); so `1:` or `1http://e/` is neither an
IRI nor a relative reference. The rest of a reference is checked on the IRI it resolves to.
Found by `leanrdf-fuzz` (add-differential-testing): resolution against a base hid the colon. -/
def checkRefScheme (s : String) : Except String Unit :=
  let (first, _) := splitAt (fun c => c == '/' || c == '?' || c == '#') s.toList
  if first.contains ':' then
    match splitAt (· == ':') first with
    | (c :: more, _) =>
      if isAlpha c && more.all (fun c => isAlpha c || isDigit c || "+-.".contains c) then .ok ()
      else .error "scheme"
    | ([], _) => .error "scheme"
  else .ok ()

/-- An absolute IRI by RFC 3987 §2.2. -/
def isAbsoluteIri (s : String) : Bool := (check s).toBool

end LeanRDF.Rfc3987
