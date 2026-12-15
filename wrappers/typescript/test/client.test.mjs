// Tests of @leanrdf/client (run `npm test`, which compiles src/ first).
// The argument mapping is tested without executables, against the expectations of the MCP
// server's own test (mcp/McpTestsMain.lean, argumentMapping). The calls run the executables on
// the files of examples/: found through LEANRDF_BIN or PATH, and skipped when absent.
import { test } from "node:test";
import assert from "node:assert/strict";
import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { fileURLToPath } from "node:url";
import { dirname, join } from "node:path";
import * as leanrdf from "../dist/index.js";

const EX = join(dirname(fileURLToPath(import.meta.url)), "..", "..", "..", "examples");
const ex = (group, name) => join(EX, group, name);

// With LEANRDF_BIN set, the calls run (and fail if an executable is missing there);
// without it, they are skipped unless every executable is on PATH.
function haveBinaries() {
  if (process.env.LEANRDF_BIN) return true;
  const names = new Set(Object.values(leanrdf.TOOLS).map((t) => t.exe));
  try {
    for (const n of names) leanrdf.findExecutable(n);
    return true;
  } catch {
    return false;
  }
}
const skip = haveBinaries() ? false : "LeanRDF executables not found (set LEANRDF_BIN)";

function verdictIs(v, verdict, code) {
  assert.equal(v.verdict, verdict, JSON.stringify(v.raw));
  assert.equal(v.exit, code);
  assert.equal(v.raw.exit, code);
}

// @tg: verifies:: [[openspec:distribution#Language wrappers#Arguments map as in the MCP server]] {level: unit}
test("argument mapping: gate", () => {
  assert.deepEqual(
    leanrdf.commandLine("gate", { store: "m.jsonl", add: "a.nt", shapes: "s.ttl", tx: 9, first_eid: 40, clash: ["a.json", "b.json"] }),
    ["leanrdf-gate", "admit", "--store", "m.jsonl", "--add", "a.nt", "--shapes", "s.ttl", "--tx", "9",
      "--first-eid", "40", "--clash", "a.json", "--clash", "b.json", "--json"]);
});

test("argument mapping: check, impact, policy", () => {
  assert.deepEqual(
    leanrdf.commandLine("check", { data: "d.nt", cert: "c.json", datatypes: ["xsd:integer", "xsd:decimal"], regime: "owl" }),
    ["leanrdf-check", "--data", "d.nt", "--cert", "c.json", "--rules", "owl", "--datatypes", "xsd:integer,xsd:decimal", "--json"]);
  assert.deepEqual(
    leanrdf.commandLine("impact", { statements: "s.jsonl", from: "asof:5", to: "now", certificates: ["x.json", "y.json"] }),
    ["leanrdf-check", "impact", "--statements", "s.jsonl", "--from", "asof:5", "--to", "now", "x.json", "y.json", "--json"]);
  assert.deepEqual(
    leanrdf.commandLine("policy_decide", { policies: "p.ttl", data: "d.nt", agent: "ex:a", action: "ex:x", target: "ex:t",
      purpose: "ex:u", prefixes: ["hr=http://example.org/hr#"] }),
    ["leanrdf-policy", "decide", "--policies", "p.ttl", "--data", "d.nt", "--agent", "ex:a", "--action", "ex:x",
      "--target", "ex:t", "--purpose", "ex:u", "--prefix", "hr=http://example.org/hr#", "--json"]);
});

// @tg: verifies:: [[openspec:sparql-entailment#Regime command line#The MCP tool and the wrappers take a regime]] {level: unit}
// @tg: verifies:: [[openspec:distribution#Language wrappers#The wrappers pass a query regime]] {level: unit}
test("argument mapping: regime", () => {
  assert.deepEqual(
    leanrdf.commandLine("query", { location: "d.ttl", query: "ASK {}", regime: "rdfs", axioms: "r.n3" }),
    ["leanrdf-sparql", "query", "--location", "d.ttl", "--query", "ASK {}", "--regime", "rdfs",
      "--axioms", "r.n3", "--json"]);
});

// @tg: verifies:: [[openspec:domain-rules#Domain rules option#The wrappers take axioms]] {level: unit}
test("argument mapping: axioms", () => {
  assert.deepEqual(
    leanrdf.commandLine("entail", { data: "d.nt", query: "q.nt", axioms: "r.n3" }),
    ["leanrdf-decide", "--data", "d.nt", "--query", "q.nt", "--axioms", "r.n3", "--json"]);
});

// @tg: verifies:: [[openspec:distribution#Wrapper explanations#The wrappers explain]] {level: unit}
test("argument mapping: explain and minimize", () => {
  assert.deepEqual(leanrdf.commandLine("explain", { data: "d.nt", cert: "c.json" }),
    ["leanrdf-check", "--explain", "--data", "d.nt", "--cert", "c.json", "--json"]);
  assert.deepEqual(leanrdf.commandLine("check", { data: "d.nt", cert: "c.json", minimize: true, out: "m.json" }),
    ["leanrdf-check", "--data", "d.nt", "--cert", "c.json", "--minimize", "--out", "m.json", "--json"]);
  assert.deepEqual(leanrdf.commandLine("check", { data: "d.nt", cert: "c.json", minimize: false }),
    ["leanrdf-check", "--data", "d.nt", "--cert", "c.json", "--json"]);
  assert.throws(() => leanrdf.commandLine("check", { data: "d.nt", cert: "c.json", minimize: "yes" }), TypeError);
});

test("bad arguments throw before anything runs", () => {
  for (const [tool, args] of [
    ["classify", { data: "x.nt" }],
    ["check", { data: "u.nt" }],
    ["validate", { data: "a.ttl", shapes: "b.ttl", strict: true }],
    ["gate", { store: "m", add: "a", shapes: "s", tx: "nine", first_eid: 1 }],
    ["entail", { data: "d.nt", query: "q.nt", regime: "owl" }],
  ]) {
    assert.throws(() => leanrdf.commandLine(tool, args), TypeError, `${tool} ${JSON.stringify(args)}`);
  }
});

test("a missing executable is LeanRDFNotFoundError", async () => {
  const d = mkdtempSync(join(tmpdir(), "leanrdf-"));
  try {
    await assert.rejects(leanrdf.validate({ data: "a.ttl", shapes: "b.ttl" }, { binDir: d }), leanrdf.LeanRDFNotFoundError);
  } finally {
    rmSync(d, { recursive: true });
  }
});

// @tg: verifies:: [[openspec:distribution#Language wrappers#Every tool runs on the examples]] {level: e2e}
test("check: proven, rejected, inconsistent", { skip }, async () => {
  const cc = "certificate-check";
  const base = { data: ex(cc, "university.nt"), query: ex(cc, "query-kurt-person.nt") };
  const v = await leanrdf.check({ ...base, cert: ex(cc, "kurt-person.json") });
  verdictIs(v, "proven", 0);
  assert.ok(v.theorem);
  verdictIs(await leanrdf.check({ ...base, cert: ex(cc, "kurt-person-tampered.json") }), "rejected", 2);
  verdictIs(await leanrdf.check({ data: ex("inconsistency", "cats.nt"), cert: ex("inconsistency", "cats-clash.json"), regime: "owl" }),
    "inconsistent", 4);
});

// @tg: verifies:: [[openspec:distribution#Wrapper verdicts#Only input errors raise]] {level: e2e}
test("an input error rejects with LeanRDFInputError", { skip }, async () => {
  const cc = "certificate-check";
  await assert.rejects(
    leanrdf.check({ data: "missing.nt", query: ex(cc, "query-kurt-person.nt"), cert: ex(cc, "kurt-person.json") }),
    (e) => e instanceof leanrdf.LeanRDFInputError && e.verdict.verdict === "input-error" && e.verdict.exit === 3);
});

test("memory certificates and impact", { skip }, async () => {
  const mem = "certified-memory";
  verdictIs(await leanrdf.check({ statements: ex(mem, "store.jsonl"), view: "asof:5", query: ex(mem, "query-ada-person.nt"),
    cert: ex(mem, "ada-person.json") }), "proven", 0);
  const v = await leanrdf.impact({ statements: ex(mem, "store.jsonl"), from: "asof:5", to: "now",
    certificates: ["ada-person.json", "dist-665.json", "claim-665.json"].map((n) => ex(mem, n)) });
  assert.equal(v.exit, 0);
  assert.equal(v.verdict, null);
  assert.deepEqual(v.raw.certificates.map((c) => c.status), ["holds", "impacted", "holds"]);
});

test("countermodels and entailment decisions", { skip }, async () => {
  const cc = "certificate-check", cm = "countermodels";
  verdictIs(await leanrdf.checkCountermodel({ data: ex(cm, "pets.nt"), query: ex(cm, "query-tom-dog.nt"),
    countermodel: ex(cm, "tom-dog.json") }), "refuted", 5);
  verdictIs(await leanrdf.checkCountermodel({ data: ex(cm, "pets.nt"), query: ex(cm, "query-tom-dog.nt"),
    countermodel: ex(cm, "tom-dog-forged.json") }), "rejected", 2);
  verdictIs(await leanrdf.entail({ data: ex(cc, "university.nt"), query: ex(cc, "query-kurt-person.nt") }), "proven", 0);
  verdictIs(await leanrdf.entail({ data: ex(cm, "pets.nt"), query: ex(cm, "query-tom-dog.nt"), regime: "rdfs" }), "refuted", 5);
  // unknown resolves, and is not refuted
  verdictIs(await leanrdf.entail({ data: ex(cc, "university.nt"), query: ex(cc, "query-kurt-person.nt"), max_triples: 1 }),
    "unknown", 1);
});

test("SHACL and SPARQL", { skip }, async () => {
  const se = "shacl-employees";
  const bad = await leanrdf.validate({ data: ex(se, "invalid.ttl"), shapes: ex(se, "shapes.ttl") });
  verdictIs(bad, "rejected", 1);
  assert.ok(bad.raw.results.length > 0);
  const ok = await leanrdf.validate({ data: ex(se, "valid.ttl"), shapes: ex(se, "shapes.ttl") });
  verdictIs(ok, "proven", 0);
  assert.equal(ok.theorem, "validateSchema_conforms");
  const q = "PREFIX lib: <http://example.org/library#> SELECT ?n WHERE { ?m a lib:Member ; lib:name ?n } ORDER BY ?n";
  const r = await leanrdf.query({ location: ex("sparql-library", "library.ttl"), query: q });
  verdictIs(r, "proven", 0);
  assert.deepEqual(r.raw.results.results.bindings.map((b) => b.n.value), ["Ana", "Ben"]);
});

// @tg: verifies:: [[openspec:sparql-entailment#Regime command line#The MCP tool and the wrappers take a regime]] {level: e2e}
test("query under a regime", { skip }, async () => {
  const se = "sparql-entailment", dr = "domain-rules";
  const q = "PREFIX ex: <http://example.org/campus#> SELECT ?x WHERE { ?x a ex:Person MINUS { ?x a ex:Staff } }";
  const r = await leanrdf.query({ location: ex(se, "campus.ttl"), query: q, regime: "rdfs" });
  verdictIs(r, "proven", 0);
  assert.deepEqual([r.theorem, r.raw.regime, r.raw.complete], ["regimeRows_answer", "rdfs", true]);
  assert.deepEqual(r.raw.results.results.bindings.map((b) => b.x.value), ["http://example.org/campus#emmy"]);
  const u = await leanrdf.query({ location: ex(dr, "data.nt"), regime: "rdfs", axioms: ex(dr, "rules.n3"),
    query: "PREFIX ex: <http://example.org/> SELECT ?x WHERE { ?x ex:mayRead ?d }" });
  verdictIs(u, "proven", 0);
  assert.deepEqual([u.raw.complete, u.raw.axioms.count], [false, 2]);
});

test("gate and policy decisions", { skip }, async () => {
  const wg = "write-gate", pg = "policy-guard";
  const store = { store: ex(wg, "memory.jsonl"), shapes: ex(wg, "shapes.ttl"), tx: 9, first_eid: 40 };
  verdictIs(await leanrdf.gate({ ...store, add: ex(wg, "ada-add.nt"), manifest: ex(wg, "ada-manifest.json") }), "proven", 0);
  verdictIs(await leanrdf.gate({ ...store, add: ex(wg, "tom-add.nt"), clash: [ex(wg, "tom-clash.json")] }), "inconsistent", 4);
  const req = { policies: ex(pg, "policies.ttl"), data: ex(pg, "data.nt"), agent: "ex:ada", action: "ex:read",
    target: "ex:payroll", purpose: "ex:review" };
  const deny = await leanrdf.policyDecide({ ...req, deny: ex(pg, "payroll-deny.json") });
  verdictIs(deny, "refuted", 5);
  assert.equal(deny.raw.decision, "deny");
  assert.equal(deny.theorem, "decide_deny_sound");
  verdictIs(await leanrdf.policyDecide(req), "unknown", 1);
});

// @tg: verifies:: [[openspec:domain-rules#Domain rules option#The wrappers take axioms]] {level: e2e}
test("decisions under domain rules", { skip }, async () => {
  const dr = "domain-rules", axioms = ex(dr, "rules.n3");
  const q = { data: ex(dr, "data.nt"), query: ex(dr, "alice-reads.nt") };
  const e = await leanrdf.entail({ ...q, axioms });
  verdictIs(e, "proven", 0);
  assert.equal(e.theorem, "checkQuery_sound_under");
  assert.deepEqual(e.raw.axioms.rules, ["nda-holder", "nda-holder-reads-design-docs"]);
  verdictIs(await leanrdf.check({ ...q, cert: ex(dr, "alice-reads.json"), axioms }), "proven", 0);
  verdictIs(await leanrdf.check({ ...q, cert: ex(dr, "alice-reads.json") }), "rejected", 2);
  const permit = await leanrdf.policyDecide({ policies: ex(dr, "policies.ttl"), data: ex(dr, "data.nt"),
    agent: "ex:alice", action: "ex:read", target: "ex:spec42", purpose: "ex:review",
    permit: ex(dr, "alice-permit.json"), absence: ex(dr, "alice-absence.json"), axioms });
  verdictIs(permit, "proven", 0);
  assert.equal(permit.theorem, "decide_permit_sound_under");
});

// @tg: verifies:: [[openspec:distribution#Wrapper explanations#The wrappers explain]] {level: e2e}
test("explanations and minimal certificates", { skip }, async () => {
  const xp = "explanations", dr = "domain-rules";
  const q = { data: ex(xp, "chain.nt"), query: ex(xp, "query-ada-agent.nt") };
  const v = await leanrdf.explain({ ...q, cert: ex(xp, "ada-agent.json") });
  verdictIs(v, "proven", 0);
  assert.deepEqual([v.raw.explanation.steps.length, v.raw.explanation.goals[0].step], [9, 8]);
  const r = await leanrdf.explain({ data: ex(dr, "data.nt"), query: ex(dr, "alice-reads.nt"),
    cert: ex(dr, "alice-reads.json"), axioms: ex(dr, "rules.n3") });
  assert.deepEqual(r.raw.explanation.assumptions, ["nda-holder", "nda-holder-reads-design-docs"]);
  const t = await leanrdf.explain({ ...q, cert: ex(xp, "ada-agent-tampered.json") });
  verdictIs(t, "rejected", 2);
  assert.equal(t.raw.explanation, null);
  const c = await leanrdf.explain({ data: ex(dr, "data.nt"), query: ex(dr, "dave-reads.nt"),
    countermodel: ex(dr, "dave-reads.json"), axioms: ex(dr, "rules.n3") });
  verdictIs(c, "refuted", 5);
  assert.equal(c.raw.explanation.falseInModel.length, 1);
  const m = await leanrdf.check({ ...q, cert: ex(xp, "ada-agent-padded.json"), minimize: true });
  assert.deepEqual(m.raw.minimized, { before: 12, after: 9 });
});

test("relative paths are read from cwd", { skip }, async () => {
  verdictIs(await leanrdf.check({ data: "university.nt", query: "query-kurt-person.nt", cert: "kurt-person.json" },
    { cwd: join(EX, "certificate-check") }), "proven", 0);
});
