/**
 * Thin TypeScript client over LeanRDF's `--json` command lines.
 *
 * Each function runs one LeanRDF executable with `--json` and resolves to its JSON verdict.
 * Arguments map to flags exactly as the MCP server `leanrdf-mcp` maps them
 * (`mcp/LeanRDFMcp/Tools.lean`): same names, same flags, same order, `--json` last.
 *
 * Verdicts: `proven` (exit 0), `unknown` (1), `rejected` (2, and 1 for SHACL and gate shape
 * rejections), `input-error` (3), `inconsistent` (4), `refuted` (5). `unknown` never means
 * `refuted`: it is not a no. Only `input-error` rejects the promise (`LeanRDFInputError`); every
 * other verdict resolves.
 *
 * The executables are found in the directory named by `LEANRDF_BIN`, or else on `PATH`. Relative
 * paths are relative to `cwd`. No runtime dependencies; the verdicts and theorems are the command
 * lines', not this client's.
 */
import { execFile } from "node:child_process";
import { accessSync, constants, statSync } from "node:fs";
import { delimiter, join, resolve } from "node:path";

export type VerdictName = "proven" | "unknown" | "rejected" | "input-error" | "inconsistent" | "refuted";

/** The JSON verdict of a command line. */
export interface Verdict {
  /** `null` for `impact`, whose statuses are in `raw.certificates`. `unknown` never means `refuted`. */
  verdict: VerdictName | null;
  /** The process exit code. */
  exit: number;
  /** The theorem the verdict stands for (the first of `theorems` when several are listed). */
  theorem: string | null;
  theorems: string[];
  /** The whole JSON object the command line printed. */
  raw: Record<string, unknown>;
}

/** The executable could not be run, or did not print a JSON object. */
export class LeanRDFError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "LeanRDFError";
  }
}

/** No LeanRDF executable in `LEANRDF_BIN` (or `binDir`) or on `PATH`. */
export class LeanRDFNotFoundError extends LeanRDFError {
  constructor(message: string) {
    super(message);
    this.name = "LeanRDFNotFoundError";
  }
}

/** Exit code 3, `input-error`: a usage, input, parse or process error. No verdict. */
export class LeanRDFInputError extends LeanRDFError {
  readonly verdict: Verdict;
  constructor(verdict: Verdict) {
    super(typeof verdict.raw.reason === "string" ? verdict.raw.reason : "input error");
    this.name = "LeanRDFInputError";
    this.verdict = verdict;
  }
}

/** Where and how to run the executables. */
export interface RunOptions {
  /** The directory of the executables; default `$LEANRDF_BIN`, then `PATH`. */
  binDir?: string;
  /** The working directory, against which relative paths are read. */
  cwd?: string;
  /** Milliseconds before the process is killed. */
  timeout?: number;
}

export type Kind = "path" | "text" | "nat" | "int" | "repeated" | "joined" | "flag" | readonly string[];
export interface Param {
  key: string;
  flag: string | null;
  kind: Kind;
  required?: boolean;
}
export interface Tool {
  exe: string;
  command: string[];
  params: Param[];
}

const RULES5 = ["simple", "rdf", "rdfs", "owl", "el"] as const;
const RULES3 = ["simple", "rdf", "rdfs"] as const;
const p = (key: string, flag: string | null, kind: Kind, required = false): Param => ({ key, flag, kind, required });

/** The tools, as `leanrdf-mcp` lists them: executable, subcommand and parameters in order. */
export const TOOLS: Readonly<Record<string, Tool>> = {
  check: { exe: "leanrdf-check", command: [], params: [
    p("data", "--data", "path"), p("statements", "--statements", "path"), p("view", "--view", "text"),
    p("valid_at", "--valid-at", "int"), p("query", "--query", "path"), p("cert", "--cert", "path", true),
    p("regime", "--rules", RULES5), p("datatypes", "--datatypes", "joined"), p("axioms", "--axioms", "path"),
    p("minimize", "--minimize", "flag"), p("out", "--out", "path")] },
  check_countermodel: { exe: "leanrdf-check", command: [], params: [
    p("data", "--data", "path", true), p("query", "--query", "path", true),
    p("countermodel", "--countermodel", "path", true), p("regime", "--rules", RULES3),
    p("datatypes", "--datatypes", "joined"), p("axioms", "--axioms", "path")] },
  impact: { exe: "leanrdf-check", command: ["impact"], params: [
    p("statements", "--statements", "path", true), p("from", "--from", "text", true), p("to", "--to", "text", true),
    p("regime", "--rules", RULES5), p("certificates", null, "repeated", true)] },
  entail: { exe: "leanrdf-decide", command: [], params: [
    p("data", "--data", "path", true), p("query", "--query", "path", true), p("regime", "--rules", RULES3),
    p("evidence", "--evidence", "path"), p("max_triples", "--max-triples", "nat"),
    p("max_assignments", "--max-assignments", "nat"), p("axioms", "--axioms", "path")] },
  validate: { exe: "leanrdf-shacl", command: ["validate"], params: [
    p("data", "--data", "path", true), p("shapes", "--shapes", "path", true)] },
  query: { exe: "leanrdf-sparql", command: ["query"], params: [
    p("location", "--location", "path", true), p("query", "--query", "text", true),
    p("regime", "--regime", RULES3), p("axioms", "--axioms", "path")] },
  gate: { exe: "leanrdf-gate", command: ["admit"], params: [
    p("store", "--store", "path", true), p("add", "--add", "path", true), p("remove", "--remove", "path"),
    p("shapes", "--shapes", "path", true), p("manifest", "--manifest", "path"), p("tx", "--tx", "nat", true),
    p("first_eid", "--first-eid", "nat", true), p("policy", "--policy", ["default", "require-model"]),
    p("clash", "--clash", "repeated"), p("clash_rules", "--clash-rules", ["rdfs", "owl", "el"]),
    p("model", "--model", "path")] },
  policy_decide: { exe: "leanrdf-policy", command: ["decide"], params: [
    p("policies", "--policies", "path", true), p("data", "--data", "path", true), p("agent", "--agent", "text", true),
    p("action", "--action", "text", true), p("target", "--target", "text", true),
    p("purpose", "--purpose", "text", true), p("permit", "--permit", "path"), p("absence", "--absence", "path"),
    p("deny", "--deny", "path"), p("clash", "--clash", "path"), p("prefixes", "--prefix", "repeated"),
    p("axioms", "--axioms", "path")] },
  explain: { exe: "leanrdf-check", command: ["--explain"], params: [
    p("data", "--data", "path", true), p("query", "--query", "path"), p("cert", "--cert", "path"),
    p("countermodel", "--countermodel", "path"), p("regime", "--rules", RULES5),
    p("datatypes", "--datatypes", "joined"), p("axioms", "--axioms", "path")] },
};

function strings(key: string, v: unknown): string[] {
  if (!Array.isArray(v) || !v.every((x) => typeof x === "string")) {
    throw new TypeError(`argument ${key}: expected an array of strings`);
  }
  return v as string[];
}

/**
 * The executable and arguments of a call, as `leanrdf-mcp`'s `Tool.args` builds them. `undefined`
 * and `null` values are left out. An unknown tool or argument, a missing required argument or a
 * value of the wrong type throws a `TypeError` before anything runs.
 */
// @tg: implements:: [[openspec:distribution#Language wrappers]]
export function commandLine(tool: string, args: Record<string, unknown>): string[] {
  const t = Object.prototype.hasOwnProperty.call(TOOLS, tool) ? TOOLS[tool] : undefined;
  if (!t) throw new TypeError(`unknown tool ${tool}`);
  for (const k of Object.keys(args)) {
    if (!t.params.some((q) => q.key === k)) throw new TypeError(`unknown argument ${k} for ${tool}`);
  }
  const out = [t.exe, ...t.command];
  for (const q of t.params) {
    const v = args[q.key];
    if (v === undefined || v === null) {
      if (q.required) throw new TypeError(`missing argument ${q.key} for ${tool}`);
      continue;
    }
    const fl = q.flag ? [q.flag] : [];
    if (q.kind === "path" || q.kind === "text") {
      if (typeof v !== "string") throw new TypeError(`argument ${q.key}: expected a string`);
      out.push(...fl, v);
    } else if (q.kind === "nat" || q.kind === "int") {
      if (typeof v !== "number" || !Number.isInteger(v) || (q.kind === "nat" && v < 0)) {
        throw new TypeError(`argument ${q.key}: expected ${q.kind === "nat" ? "a natural number" : "an integer"}`);
      }
      out.push(...fl, String(v));
    } else if (q.kind === "flag") {
      if (typeof v !== "boolean") throw new TypeError(`argument ${q.key}: expected a Boolean`);
      if (v) out.push(...fl);
    } else if (q.kind === "repeated") {
      const ss = strings(q.key, v);
      if (q.required && ss.length === 0) throw new TypeError(`argument ${q.key}: expected at least one value`);
      for (const s of ss) out.push(...fl, s);
    } else if (q.kind === "joined") {
      const ss = strings(q.key, v);
      if (ss.length === 0) throw new TypeError(`argument ${q.key}: expected at least one value`);
      out.push(...fl, ss.join(","));
    } else {
      if (typeof v !== "string" || !q.kind.includes(v)) {
        throw new TypeError(`argument ${q.key}: expected one of ${q.kind.join(", ")}`);
      }
      out.push(...fl, v);
    }
  }
  out.push("--json");
  return out;
}

function executable(path: string): boolean {
  try {
    accessSync(path, constants.X_OK);
    return statSync(path).isFile();
  } catch {
    return false;
  }
}

/** The path of a LeanRDF executable: in `binDir`, else in `$LEANRDF_BIN`, else on `PATH`. */
export function findExecutable(name: string, binDir?: string): string {
  const dir = binDir ?? process.env.LEANRDF_BIN;
  if (dir) {
    const f = resolve(dir, name);
    if (executable(f)) return f;
    throw new LeanRDFNotFoundError(`${name} not found in ${dir}`);
  }
  for (const d of (process.env.PATH ?? "").split(delimiter)) {
    if (d && executable(join(d, name))) return resolve(d, name);
  }
  throw new LeanRDFNotFoundError(`${name} not found on PATH; set LEANRDF_BIN to the bin/ of a LeanRDF release`);
}

/**
 * Run a tool of `TOOLS` with its arguments. Resolves to the verdict for every exit code but 3,
 * which rejects with `LeanRDFInputError`. `unknown` never means `refuted`.
 */
// @tg: implements:: [[openspec:distribution#Wrapper verdicts]]
export function call(tool: string, args: Record<string, unknown>, options: RunOptions = {}): Promise<Verdict> {
  let argv: string[];
  let file: string;
  try {
    argv = commandLine(tool, args);
    file = findExecutable(argv[0], options.binDir);
  } catch (e) {
    return Promise.reject(e);
  }
  return new Promise((resolvePromise, reject) => {
    execFile(file, argv.slice(1), { cwd: options.cwd, timeout: options.timeout, maxBuffer: 1 << 30, encoding: "utf8" },
      (error, stdout, stderr) => {
        const code = error === null ? 0 : typeof error.code === "number" ? error.code : null;
        let raw: unknown;
        try {
          raw = JSON.parse(stdout);
        } catch {
          raw = undefined;
        }
        if (code === null || typeof raw !== "object" || raw === null || Array.isArray(raw)) {
          reject(new LeanRDFError(`${tool}: ${error?.message ?? "exit 0"}; no JSON object on standard output: ${stdout.trim() || stderr.trim()}`));
          return;
        }
        const obj = raw as Record<string, unknown>;
        const theorems = typeof obj.theorem === "string" ? [obj.theorem]
          : Array.isArray(obj.theorems) ? obj.theorems.filter((x): x is string => typeof x === "string") : [];
        const verdict: Verdict = {
          verdict: typeof obj.verdict === "string" ? (obj.verdict as VerdictName) : null,
          exit: code,
          theorem: theorems[0] ?? null,
          theorems,
          raw: obj,
        };
        if (code === 3) reject(new LeanRDFInputError(verdict));
        else resolvePromise(verdict);
      });
  });
}

/** Arguments of `check`. */
export interface CheckArgs {
  cert: string;
  data?: string;
  statements?: string;
  view?: string;
  valid_at?: number;
  query?: string;
  regime?: (typeof RULES5)[number];
  datatypes?: string[];
  /** Domain rules (an N3 rules file), trusted input: the verdict is about the data with them. */
  axioms?: string;
  /** Minimize an accepted certificate and check it again; `raw.minimized` gives the sizes. */
  minimize?: boolean;
  /** With `minimize`: where to write the minimized certificate. */
  out?: string;
}

/**
 * Check a certificate with `leanrdf-check`, which never searches. `proven` (0): entailed, by
 * `theorem`; `inconsistent` (4): an accepted clash certificate; `rejected` (2): not accepted,
 * which proves nothing either way. `unknown` never means `refuted`. Rejects on exit 3 only.
 */
export const check = (args: CheckArgs, options?: RunOptions) => call("check", { ...args }, options);

/** Arguments of `explain`: a certificate, or a countermodel. */
export interface ExplainArgs {
  data: string;
  query?: string;
  cert?: string;
  countermodel?: string;
  regime?: (typeof RULES5)[number];
  datatypes?: string[];
  /** Domain rules (an N3 rules file), trusted input; the steps that use them are `domain-rule`. */
  axioms?: string;
}

/**
 * Check a certificate (or a countermodel) and explain the verdict (`leanrdf-check --explain`).
 * For an accepted certificate, `raw.explanation` is read off it, minimized: `steps` (each a node
 * the verified checker accepted: conclusion, rule, `kind` fact, rule or domain-rule, premises),
 * `goals` and `assumptions`. For a countermodel, `raw.explanation.falseInModel`. A rejected
 * certificate gives `null`: it explains nothing. Rejects on exit 3 only.
 */
export const explain = (args: ExplainArgs, options?: RunOptions) => call("explain", { ...args }, options);

/** Arguments of `check_countermodel`. */
export interface CountermodelArgs {
  data: string;
  query: string;
  countermodel: string;
  regime?: (typeof RULES3)[number];
  datatypes?: string[];
  /** Domain rules (an N3 rules file), trusted input: the verdict is about the data with them. */
  axioms?: string;
}

/**
 * Check a countermodel with `leanrdf-check --countermodel`. `refuted` (5): NOT entailed;
 * `rejected` (2): not accepted, which proves nothing. `unknown` never means `refuted`.
 */
export const checkCountermodel = (args: CountermodelArgs, options?: RunOptions) =>
  call("check_countermodel", { ...args }, options);

/** Arguments of `impact`. */
export interface ImpactArgs {
  statements: string;
  from: string;
  to: string;
  certificates: string[];
  regime?: (typeof RULES5)[number];
}

/**
 * Which memory certificates a change of view impacts (`leanrdf-check impact`). `verdict` is
 * `null`; `raw.certificates` has each status: `holds`, `impacted`, `unknown` (not strict, nothing
 * claimed; `unknown` never means `refuted`) or `rejected`. `exit` is 2 when one is rejected.
 */
export const impact = (args: ImpactArgs, options?: RunOptions) => call("impact", { ...args }, options);

/** Arguments of `entail`. */
export interface EntailArgs {
  data: string;
  query: string;
  regime?: (typeof RULES3)[number];
  evidence?: string;
  max_triples?: number;
  max_assignments?: number;
  /** Domain rules (an N3 rules file), trusted input: the verdict is about the data with them. */
  axioms?: string;
}

/**
 * Decide simple, RDF or RDFS entailment with `leanrdf-decide`: `proven` (0), `refuted` (5),
 * `inconsistent` (4), each with checked evidence, or `unknown` (1): a limit was hit or the input
 * is outside the complete fragment. `unknown` never means `refuted`: it is not a no.
 */
export const entail = (args: EntailArgs, options?: RunOptions) => call("entail", { ...args }, options);

/** Arguments of `validate`. */
export interface ValidateArgs {
  data: string;
  shapes: string;
}

/**
 * Validate against SHACL Core shapes (`leanrdf-shacl validate`). `proven` (0): conforms;
 * `rejected` (1): `raw.results` are real violations, `raw.undetermined` neither proven to conform
 * nor to violate. `unknown` never means `refuted`.
 */
export const validate = (args: ValidateArgs, options?: RunOptions) => call("validate", { ...args }, options);

/** Arguments of `query`. */
export interface QueryArgs {
  location: string;
  query: string;
  regime?: (typeof RULES3)[number];
  axioms?: string;
}

/**
 * Run a SPARQL 1.1 query with the proven evaluator (`leanrdf-sparql query`). `proven` (0) with
 * `raw.results` or `raw.graph`. Without `regime`, no entailment: a missing row is not a
 * refutation, as `unknown` never means `refuted`. With `regime` (`simple`, `rdf`, `rdfs`) and
 * optionally `axioms`, the query runs over the certified closure (`regimeRows_answer`);
 * `raw.complete` true means absence-sensitive operators are correct for the regime
 * (`bgp_complete`), false that the answer is relative to the closure.
 */
export const query = (args: QueryArgs, options?: RunOptions) => call("query", { ...args }, options);

/** Arguments of `gate`. */
export interface GateArgs {
  store: string;
  add: string;
  shapes: string;
  tx: number;
  first_eid: number;
  remove?: string;
  manifest?: string;
  policy?: "default" | "require-model";
  clash?: string[];
  clash_rules?: "rdfs" | "owl" | "el";
  model?: string;
}

/**
 * Decide whether to admit a write (`leanrdf-gate admit`); nothing is written. `proven` (0)
 * admitted; `rejected` (1 or 2); `inconsistent` (4). `consistency: unknown` means no model was
 * checked; `unknown` never means `refuted`.
 */
export const gate = (args: GateArgs, options?: RunOptions) => call("gate", { ...args }, options);

/** Arguments of `policy_decide`. */
export interface PolicyDecideArgs {
  policies: string;
  data: string;
  agent: string;
  action: string;
  target: string;
  purpose: string;
  permit?: string;
  absence?: string;
  deny?: string;
  clash?: string;
  prefixes?: string[];
  /** Domain rules (an N3 rules file), trusted input: the verdict is about the data with them. */
  axioms?: string;
}

/**
 * Decide an agent's tool call (`leanrdf-policy decide`). `raw.decision`: `permit` (verdict
 * `proven`, 0), `deny` (`refuted`, 5) or `not-decided` (`unknown`, 1: refuse the call, but it is
 * neither a permit nor a deny; `unknown` never means `refuted`); `inconsistent` (4), `rejected` (2).
 */
export const policyDecide = (args: PolicyDecideArgs, options?: RunOptions) =>
  call("policy_decide", { ...args }, options);
