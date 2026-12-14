## Context

- `leanrdf-statements` models tiramemsu's records `(eid, s, p, o, txAdded, txRetracted?, validFrom?, validTo?)`. It decides `Record.live v r` for a `View` (`TxSel` now / asOf t / history, `ValidSel` unfiltered / at d). It exports `sg.toRDF v`: for every record, a reifier `stmt:e rdf:reifies <<( s p o )>>` and its clock triples; and for each record live in `v`, its base triple. `decode_toRDF` and `toRDF_decode` make the export exact ([[decisions#Exact decoder and the reserved names]]).
- The core checker's soundness is generic: `check_sound` gives `Derives rules g t` for any rule list, and `checkQuery_sound*` give entailment for the three regimes.
- `add-certificate-envelope` (F2) wraps a certificate in a version-2 envelope with graph, query and rule digests, and `leanrdf-check` (F1) recomputes the digests.
- A certificate's `fact` nodes are triples of the graph and carry no provenance.

## Goals / Non-Goals

**Goals:**
- A certificate can say which records it rests on, and that claim is checked.
- An accepted memory check is a Lean theorem about one view of the store.
- When the view moves (a new transaction, a correction, a different valid time), the certificates that may have lost support are found exactly, and the ones that did not are proven to still hold.

**Non-Goals:**
- Certifying tiramemsu's live database or its write path. The store is read from an export or from JSON-lines records, as today.
- Re-deriving a conclusion that has lost support. That is the finder's job.
- Valid-time *reasoning*, such as entailments that quantify over intervals. Valid time only selects which records are live.
- OWL countermodels, and citing records in `clash` certificates. These are possible later, since citations are independent of the goal kind.

## Decisions

### Citations live beside the certificate

A citation is a pair `(node id, eid)`. Citations are stored in the version-2 envelope (`citations`), not inside `Node`.

- **Alternative rejected:** a `cites : Option Nat` field on `Node`. It changes the core data type that every checker theorem is stated over, and every certificate producer, for a feature only statement graphs use.
- **Reason:** the core checker stays unchanged, and so do its theorems. Citations are checked by a separate function whose soundness is about the store, not about derivations.

Motivated by [[decisions#Own certificate format with a Datalog export]] and [[decisions#Layers as packages in one repository]].

### Memory checks run on the export

`checkMem rules sg v q c` first checks each citation: `sg.find? e = some r`, `r.live v`, and node `i` is a `fact` node whose conclusion is `r.base`. It then runs `checkQuery rules (sg.toRDF v) q c`. Soundness is the core theorem applied to the export graph: `checkMem_sound : checkMem rdfsRules sg v q c = .ok () → (sg.toRDF v).RDFSEntails q`.

- **Alternative rejected:** a new semantics of statement graphs, interpreting records directly. It would duplicate the export and need its own soundness proof.
- **Reason:** [[decisions#Assertion is derived from a view]] already makes the export *the* RDF meaning of a view, and [[decisions#Reifier export is primary]] makes it strict RDF 1.2. Entailment is then the standard notion, with no new definitions.

For an exported file `g` (for example from `tm export --format sg-nt12`), `checkMemRDF_sound` combines the decoder with the check: if `decode v g = .ok sg` and `checkMem rdfsRules sg v q c = .ok ()`, then `g.RDFSEntails q`. The proof rewrites along `toRDF_decode`, which says that `sg.toRDF v` and `g` have the same members, and uses the fact that entailment depends only on membership.

### Strict citations make impact exact

A certificate is *strict* in `v` when each `fact` node is either cited (the base triple of a record live in `v`), or the reifying or clock triple of some record of `sg`. Reifiers and clocks are exported in every view, so they never lose support. `impact v₁ v₂ cs` returns the certificates with a citation `(i, e)` where `e` is live in `v₁` and not in `v₂`. `unimpacted_checks` states: a strict certificate that is accepted in `v₁` and not in `impact v₁ v₂ [c]` is accepted in `v₂`.

- **Alternative rejected:** impact by re-checking every certificate in the new view. That is correct but gives no reason, and it costs a full check per certificate.
- **Alternative rejected:** impact for non-strict certificates. An uncited `fact` may be a base triple that silently disappears, so impact would be a heuristic.
- **Reason:** exactness is what an agent needs to revisit its conclusions after a correction. Non-strict certificates are still checked, and are reported as `impact: unknown`.

The proof uses `mem_toRDF` (a base triple is in the export exactly when its record is live) and the fact that `checkCert` depends on the graph only through `fact` membership.

### Memory in the statements package, its command in check

The library goes in `leanrdf-statements` (`LeanRDFStatements.Memory`), which still requires only the core. The command line goes in `leanrdf-check`, which now requires `leanrdf-statements` as well as the core and `leanrdf-owl`.

- **Alternative rejected:** a new package. It would be one more lakefile for one module.
- **Alternative rejected:** the library in `check/`. Users of statement graphs would then have to build the OWL rules to cite records.
- **Reason:** the check stays the single small trusted executable ([[decisions#Elpi finds, Lean checks]]), and statement graphs stay usable without it. Follows [[decisions#A separate package with a CLI]] and [[decisions#Layers as packages in one repository]].

### Memory envelope fields

The version-2 envelope gains three optional fields:

- `view`, for example `{"tx": "asOf", "t": 4, "validAt": 1730000000000}`;
- `export`, `sha256:` of the RDFC-1.0 canonical N-Quads of `sg.toRDF v`;
- `citations`, a list of `[nodeId, eid]` pairs.

`leanrdf-check` recomputes `export` from the records and the view and rejects a mismatch with exit 2. The envelope's `graph` digest, when present, must equal `export`.

## Constraints

- [[constraints#tiramemsu record model]] binds the meaning of `eid`, liveness and the clocks. Citations must name eids that exist in the store.
- [[constraints#Statement Graph definition]] binds the reserved `stmt:` and `tm:` names. A citation may target only base triples, never reserved-name triples.
- RDF 1.1 Semantics §5 (entailment over the export) binds `checkMem_sound`, through the existing [[constraints#Simple interpretations]] and [[constraints#RDFS interpretation conditions]].

## Risks / Trade-offs

- **`history` views are not consistent with time:** in `history`, every base triple is live, retracted ones included, so a certificate can rest on a fact and its correction together. The command line warns when the view is `history`. → Recommend `now` or `asOf t` for decisions.
- **Export digest cost:** canonicalizing the whole export per check is linear in the store. → Accept the cost for the reference tool. A per-record digest is a later optimization.
- **Strictness is opt-in for producers:** oxilite certificates have no citations. → Report `impact: unknown` instead of rejecting them.

## Implementation notes

What the implementation settled that the text above left open, and where it departs from it:

- **`impact` takes the store.** The signature is `impact sg v₁ v₂ cs`: liveness of a cited eid needs the records. `unimpacted_checks` is stated for any rule list; `impacted_rejected` proves the converse (an impacted certificate is rejected in `v₂`), so impact is exact in both directions for certificates accepted in `v₁`.
- **Strictness per node.** A `fact` node is strict through a citation `(i, e)` with `i` its own id and `e` a record live in `v` whose base triple is its conclusion, or by being a reifying or clock triple of a record. This avoids looking a node up by id, which is ambiguous for a certificate the checker would reject anyway.
- **The exhaustive scenario was corrected.** As first written, its outcome also said that a certificate *not* accepted in `v₁` is outside `impact v₁ v₂`. That is false: `impact` reads only citations, so an unaccepted certificate can be impacted. The scenario now states what the theorems give: a certificate accepted in `v₁` is outside `impact v₁ v₂` exactly when it is accepted in `v₂`. The test enumerates 6 views (`now`, `asOf 1`, `history`, each unfiltered and at valid time 5), stores of eids 1 to 3 over two mirrored triples and four lifecycles, and certificates of up to four steps (cite, reify, mirror by a symmetric rule, a bogus step), under the rule set `[sym]`: 12,312,696 cases.
- **`impact` also reports `rejected`.** A certificate that is not accepted in the first view (all nodes checked, no query) cannot be said to hold or not, so `impact` reports `rejected` and exits 2; the requirement text says so. `holds` stands for `unimpacted_checks_regime`. The envelope's `export` digest, when present, is checked against the first view.
- **Views on the command line.** A view is `now`, `asof:T` or `history`, then optionally `@MS` for a valid-time point, so that `--from` and `--to` can carry valid time; `--valid-at MS` sets it for `--view`.
- **Exit codes.** A memory check uses 0, 2 and 3; like the rest of `leanrdf-check` it never answers "not derived", so exit 1 is not produced and the requirement no longer lists it.
- **Envelope.** The memory fields are read and written in `LeanRDFStatements.MemoryJson`, beside the core `Envelope`, which is unchanged. An envelope with `export` and no `graph` reads `export` as `graph`. `leanrdf-check --emit-envelope` in memory mode writes `view`, `export` and the citations.
- **Clash certificates** are an input error with `--statements` (a non-goal of this change).
- **Regimes.** `checkMemRegime` in `leanrdf-check` runs the memory check under all five regimes, with `checkMemRegime_sound`; the library theorems of `certified-memory` cover RDFS, RDF and simple.
- **tg.md edges to unarchived requirements.** `tg check` does not resolve `[[openspec:certified-memory#…]]` from `tg.md/` while the change is unarchived, so the `constrains::` edges of task 5.2 point at the decisions *Citations live beside the certificate* and *Memory checks run on the export*, with a `note` naming the requirement. Code annotations use the `openspec:` targets directly.
- **Changelog.** The 0.8.0 entry is marked unreleased: the release is tagged only after the change is archived.
