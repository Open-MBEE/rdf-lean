"""Thin Python wrapper over LeanRDF's ``--json`` command lines.

Each function runs one LeanRDF executable with ``--json`` and returns its JSON verdict as a
:class:`Verdict`. Arguments map to flags exactly as the MCP server ``leanrdf-mcp`` maps them
(``mcp/LeanRDFMcp/Tools.lean``): same names, same flags, same order, ``--json`` last.

Verdicts come from one vocabulary: ``proven`` (exit 0), ``unknown`` (1), ``rejected`` (2, and 1
for SHACL and gate shape rejections), ``input-error`` (3), ``inconsistent`` (4), ``refuted`` (5).
``unknown`` never means ``refuted``: it is not a no. Only ``input-error`` raises
(:class:`LeanRDFInputError`); every other verdict is returned, never raised.

The executables are found in the directory named by the ``LEANRDF_BIN`` environment variable,
or else on ``PATH``. Paths are passed to the executable as given, so relative paths are relative
to ``cwd`` (the current directory by default). Pure standard library; nothing here decides
anything: the verdicts and theorems are the command lines'.
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
from dataclasses import dataclass, field
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple, Union

__all__ = [
    "Verdict", "LeanRDFError", "LeanRDFInputError", "LeanRDFNotFoundError",
    "check", "check_countermodel", "impact", "entail", "validate", "query", "gate",
    "policy_decide", "explain", "call", "command_line", "find_executable", "TOOLS",
]
__version__ = "0.13.0"

PathLike = Union[str, "os.PathLike[str]"]


@dataclass(frozen=True)
class Verdict:
    """The JSON verdict of a command line.

    ``verdict`` is ``proven``, ``unknown``, ``rejected``, ``inconsistent`` or ``refuted``
    (``None`` for ``impact``, whose per-certificate statuses are in ``raw["certificates"]``).
    ``unknown`` never means ``refuted``. ``exit`` is the process exit code, ``theorem`` the
    theorem the verdict stands for (the first of ``theorems`` when the output lists several),
    and ``raw`` the whole JSON object.
    """

    verdict: Optional[str]
    exit: int
    theorem: Optional[str]
    raw: Dict[str, Any] = field(repr=False)
    theorems: Tuple[str, ...] = ()


class LeanRDFError(Exception):
    """The executable could not be run, or did not print a JSON object."""


class LeanRDFNotFoundError(LeanRDFError, FileNotFoundError):
    """No LeanRDF executable in ``LEANRDF_BIN`` or on ``PATH``."""


class LeanRDFInputError(LeanRDFError):
    """Exit code 3, ``input-error``: a usage, input, parse or process error. No verdict."""

    def __init__(self, verdict: Verdict):
        reason = verdict.raw.get("reason", "input error")
        super().__init__(str(reason))
        self.verdict = verdict


# A parameter: (key, flag or None for positional, kind, required). Kinds as in leanrdf-mcp:
# path, text, enum, nat, int, repeated (one flag per value), joined (comma-joined), flag (a
# Boolean: the flag alone when true).
_P = Tuple[str, Optional[str], str, bool]
_RULES5 = ("simple", "rdf", "rdfs", "owl", "el")
_RULES3 = ("simple", "rdf", "rdfs")

#: tool name -> (executable, subcommand, parameters, enum values by key)
TOOLS: Dict[str, Tuple[str, Tuple[str, ...], Tuple[_P, ...], Dict[str, Tuple[str, ...]]]] = {
    "check": ("leanrdf-check", (), (
        ("data", "--data", "path", False), ("statements", "--statements", "path", False),
        ("view", "--view", "text", False), ("valid_at", "--valid-at", "int", False),
        ("query", "--query", "path", False), ("cert", "--cert", "path", True),
        ("regime", "--rules", "enum", False), ("datatypes", "--datatypes", "joined", False),
        ("axioms", "--axioms", "path", False), ("minimize", "--minimize", "flag", False),
        ("out", "--out", "path", False)),
        {"regime": _RULES5}),
    "check_countermodel": ("leanrdf-check", (), (
        ("data", "--data", "path", True), ("query", "--query", "path", True),
        ("countermodel", "--countermodel", "path", True), ("regime", "--rules", "enum", False),
        ("datatypes", "--datatypes", "joined", False), ("axioms", "--axioms", "path", False)),
        {"regime": _RULES3}),
    "impact": ("leanrdf-check", ("impact",), (
        ("statements", "--statements", "path", True), ("from", "--from", "text", True),
        ("to", "--to", "text", True), ("regime", "--rules", "enum", False),
        ("certificates", None, "repeated", True)),
        {"regime": _RULES5}),
    "entail": ("leanrdf-decide", (), (
        ("data", "--data", "path", True), ("query", "--query", "path", True),
        ("regime", "--rules", "enum", False), ("evidence", "--evidence", "path", False),
        ("max_triples", "--max-triples", "nat", False),
        ("max_assignments", "--max-assignments", "nat", False),
        ("axioms", "--axioms", "path", False)),
        {"regime": _RULES3}),
    "validate": ("leanrdf-shacl", ("validate",), (
        ("data", "--data", "path", True), ("shapes", "--shapes", "path", True)), {}),
    "query": ("leanrdf-sparql", ("query",), (
        ("location", "--location", "path", True), ("query", "--query", "text", True),
        ("regime", "--regime", "enum", False), ("axioms", "--axioms", "path", False)),
        {"regime": _RULES3}),
    "gate": ("leanrdf-gate", ("admit",), (
        ("store", "--store", "path", True), ("add", "--add", "path", True),
        ("remove", "--remove", "path", False), ("shapes", "--shapes", "path", True),
        ("manifest", "--manifest", "path", False), ("tx", "--tx", "nat", True),
        ("first_eid", "--first-eid", "nat", True), ("policy", "--policy", "enum", False),
        ("clash", "--clash", "repeated", False), ("clash_rules", "--clash-rules", "enum", False),
        ("model", "--model", "path", False)),
        {"policy": ("default", "require-model"), "clash_rules": ("rdfs", "owl", "el")}),
    "policy_decide": ("leanrdf-policy", ("decide",), (
        ("policies", "--policies", "path", True), ("data", "--data", "path", True),
        ("agent", "--agent", "text", True), ("action", "--action", "text", True),
        ("target", "--target", "text", True), ("purpose", "--purpose", "text", True),
        ("permit", "--permit", "path", False), ("absence", "--absence", "path", False),
        ("deny", "--deny", "path", False), ("clash", "--clash", "path", False),
        ("prefixes", "--prefix", "repeated", False), ("axioms", "--axioms", "path", False)),
        {}),
    "explain": ("leanrdf-check", ("--explain",), (
        ("data", "--data", "path", True), ("query", "--query", "path", False),
        ("cert", "--cert", "path", False), ("countermodel", "--countermodel", "path", False),
        ("regime", "--rules", "enum", False), ("datatypes", "--datatypes", "joined", False),
        ("axioms", "--axioms", "path", False)),
        {"regime": _RULES5}),
}


def _str(key: str, v: Any, path: bool) -> str:
    if path and isinstance(v, os.PathLike):
        return os.fspath(v)
    if not isinstance(v, str):
        raise TypeError(f"argument {key}: expected a string")
    return v


def _strings(key: str, v: Any) -> List[str]:
    if isinstance(v, (str, bytes)) or not isinstance(v, Sequence):
        raise TypeError(f"argument {key}: expected a list of strings")
    return [_str(key, x, True) for x in v]


# @tg: implements:: [[openspec:distribution#Language wrappers]]
def command_line(tool: str, arguments: Mapping[str, Any]) -> List[str]:
    """The executable and arguments of a call, as ``leanrdf-mcp``'s ``Tool.args`` builds them:
    the subcommand, each given parameter in the tool's order, then ``--json``. ``None`` values
    are left out. An unknown tool or argument, a missing required argument or a value of the
    wrong type raises :class:`TypeError` (or :class:`ValueError` for an enum), before anything runs."""
    if tool not in TOOLS:
        raise TypeError(f"unknown tool {tool}")
    exe, command, params, enums = TOOLS[tool]
    keys = {p[0] for p in params}
    for k in arguments:
        if k not in keys:
            raise TypeError(f"unknown argument {k} for {tool}")
    out = [exe, *command]
    for key, flag, kind, required in params:
        v = arguments.get(key)
        if v is None:
            if required:
                raise TypeError(f"missing argument {key} for {tool}")
            continue
        fl = [flag] if flag else []
        if kind in ("path", "text"):
            out += fl + [_str(key, v, kind == "path")]
        elif kind == "enum":
            s = _str(key, v, False)
            if s not in enums[key]:
                raise ValueError(f"argument {key}: expected one of {', '.join(enums[key])}, not {s}")
            out += fl + [s]
        elif kind in ("nat", "int"):
            if isinstance(v, bool) or not isinstance(v, int) or (kind == "nat" and v < 0):
                raise TypeError(f"argument {key}: expected {'a natural number' if kind == 'nat' else 'an integer'}")
            out += fl + [str(v)]
        elif kind == "flag":
            if not isinstance(v, bool):
                raise TypeError(f"argument {key}: expected a Boolean")
            out += fl if v else []
        elif kind == "repeated":
            ss = _strings(key, v)
            if required and not ss:
                raise TypeError(f"argument {key}: expected at least one value")
            for s in ss:
                out += fl + [s]
        else:  # joined
            ss = _strings(key, v)
            if not ss:
                raise TypeError(f"argument {key}: expected at least one value")
            out += fl + [",".join(ss)]
    return out + ["--json"]


def find_executable(name: str, bin_dir: Optional[PathLike] = None) -> str:
    """The path of a LeanRDF executable: in ``bin_dir``, else in ``$LEANRDF_BIN``, else on PATH."""
    d = bin_dir if bin_dir is not None else os.environ.get("LEANRDF_BIN")
    if d:
        p = os.path.join(os.fspath(d), name)
        if os.path.isfile(p) and os.access(p, os.X_OK):
            return os.path.abspath(p)
        raise LeanRDFNotFoundError(f"{name} not found in {os.fspath(d)}")
    p = shutil.which(name)
    if p is None:
        raise LeanRDFNotFoundError(f"{name} not found on PATH; set LEANRDF_BIN to the bin/ of a LeanRDF release")
    return os.path.abspath(p)


# @tg: implements:: [[openspec:distribution#Wrapper verdicts]]
def call(tool: str, *, bin_dir: Optional[PathLike] = None, cwd: Optional[PathLike] = None,
         timeout: Optional[float] = None, **arguments: Any) -> Verdict:
    """Run ``tool`` (a name of :data:`TOOLS`) with ``arguments`` and return its verdict.
    Raises :class:`LeanRDFInputError` for exit 3 only; ``unknown``, ``rejected``,
    ``inconsistent`` and ``refuted`` are returned. ``unknown`` never means ``refuted``."""
    argv = command_line(tool, arguments)
    argv[0] = find_executable(argv[0], bin_dir)
    proc = subprocess.run(argv, capture_output=True, text=True, cwd=cwd, timeout=timeout)
    try:
        raw = json.loads(proc.stdout)
    except ValueError:
        raw = None
    if not isinstance(raw, dict):
        raise LeanRDFError(f"{tool}: exit {proc.returncode}, no JSON object on standard output: "
                           f"{proc.stdout.strip() or proc.stderr.strip()}")
    theorems: Tuple[str, ...] = ()
    if isinstance(raw.get("theorem"), str):
        theorems = (raw["theorem"],)
    elif isinstance(raw.get("theorems"), list):
        theorems = tuple(t for t in raw["theorems"] if isinstance(t, str))
    v = raw.get("verdict")
    verdict = Verdict(verdict=v if isinstance(v, str) else None, exit=proc.returncode,
                      theorem=theorems[0] if theorems else None, raw=raw, theorems=theorems)
    if proc.returncode == 3:
        raise LeanRDFInputError(verdict)
    return verdict


def check(*, cert: PathLike, data: Optional[PathLike] = None, statements: Optional[PathLike] = None,
          view: Optional[str] = None, valid_at: Optional[int] = None, query: Optional[PathLike] = None,
          regime: Optional[str] = None, datatypes: Optional[Sequence[str]] = None,
          axioms: Optional[PathLike] = None, minimize: Optional[bool] = None,
          out: Optional[PathLike] = None, **opts: Any) -> Verdict:
    """Check a certificate with ``leanrdf-check``, which never searches.

    ``proven`` (0): the data entails the query under ``regime`` (simple, rdf, rdfs, owl, el), by
    ``theorem``. ``inconsistent`` (4): a clash certificate was accepted, the data has no model.
    ``rejected`` (2): the certificate was not accepted, which proves nothing either way.
    With ``statements`` (and ``view``, ``valid_at``) in place of ``data``, a memory certificate.
    ``axioms``: an N3 file of domain rules, trusted input; the verdict is then about the data with
    them (``g ∪ R ⊨ q``), and ``raw["axioms"]`` lists them.
    ``minimize``: keep the nodes the query depends on and check the result again;
    ``raw["minimized"]`` gives the sizes before and after, and ``out`` writes it.
    ``unknown`` never means ``refuted``. Raises :class:`LeanRDFInputError` on exit 3 only."""
    return call("check", cert=cert, data=data, statements=statements, view=view, valid_at=valid_at,
                query=query, regime=regime, datatypes=datatypes, axioms=axioms, minimize=minimize,
                out=out, **opts)


def check_countermodel(*, data: PathLike, query: PathLike, countermodel: PathLike,
                       regime: Optional[str] = None, datatypes: Optional[Sequence[str]] = None,
                       axioms: Optional[PathLike] = None, **opts: Any) -> Verdict:
    """Check a countermodel with ``leanrdf-check --countermodel``.

    ``refuted`` (5): the data does NOT entail the query (simple, rdf or rdfs). ``rejected`` (2):
    the countermodel was not accepted, which proves nothing. ``unknown`` never means ``refuted``.
    Raises :class:`LeanRDFInputError` on exit 3 only."""
    return call("check_countermodel", data=data, query=query, countermodel=countermodel,
                regime=regime, datatypes=datatypes, axioms=axioms, **opts)


def explain(*, data: PathLike, query: Optional[PathLike] = None, cert: Optional[PathLike] = None,
            countermodel: Optional[PathLike] = None, regime: Optional[str] = None,
            datatypes: Optional[Sequence[str]] = None, axioms: Optional[PathLike] = None,
            **opts: Any) -> Verdict:
    """Check a certificate (or a countermodel) and explain the verdict (``leanrdf-check --explain``).

    For an accepted certificate, ``raw["explanation"]`` is read off the certificate, minimized:
    ``steps`` (each a node the verified checker accepted, with its conclusion, rule, ``kind``
    fact, rule or domain-rule, and premises), ``goals`` (each query triple and its step) and
    ``assumptions`` (the domain rules used, trusted input). For an accepted countermodel,
    ``raw["explanation"]["falseInModel"]`` lists the ground query triples it makes false. A
    rejected certificate gives ``None``: it explains nothing. Raises on exit 3 only."""
    return call("explain", data=data, query=query, cert=cert, countermodel=countermodel,
                regime=regime, datatypes=datatypes, axioms=axioms, **opts)


def impact(*, statements: PathLike, from_: str, to: str, certificates: Sequence[PathLike],
           regime: Optional[str] = None, **opts: Any) -> Verdict:
    """Which memory certificates a change of view impacts (``leanrdf-check impact``).

    ``raw["certificates"]`` gives each certificate's status: ``holds``, ``impacted`` (with the
    eids), ``unknown`` (not strict: nothing is claimed either way; ``unknown`` never means
    ``refuted``) or ``rejected``. ``verdict`` is ``None``; ``exit`` is 2 when a certificate is
    rejected, else 0. ``from_`` is the MCP argument ``from``. Raises on exit 3 only."""
    return call("impact", statements=statements, to=to, certificates=certificates, regime=regime,
                **{"from": from_}, **opts)


def entail(*, data: PathLike, query: PathLike, regime: Optional[str] = None,
           evidence: Optional[PathLike] = None, max_triples: Optional[int] = None,
           max_assignments: Optional[int] = None, axioms: Optional[PathLike] = None,
           **opts: Any) -> Verdict:
    """Decide simple, RDF or RDFS entailment with ``leanrdf-decide``.

    ``proven`` (0) with an accepted certificate, ``refuted`` (5) with an accepted countermodel,
    ``inconsistent`` (4), or ``unknown`` (1): a limit was hit or the input is outside the
    complete fragment. ``unknown`` never means ``refuted``: it is not a no. ``evidence`` writes
    the certificate or countermodel to that path. ``axioms``: domain rules (N3, trusted input)
    the decision is relative to. Raises :class:`LeanRDFInputError` on exit 3 only."""
    return call("entail", data=data, query=query, regime=regime, evidence=evidence,
                max_triples=max_triples, max_assignments=max_assignments, axioms=axioms, **opts)


def validate(*, data: PathLike, shapes: PathLike, **opts: Any) -> Verdict:
    """Validate data against SHACL Core shapes with ``leanrdf-shacl validate``.

    ``proven`` (0): the data conforms. ``rejected`` (1): each of ``raw["results"]`` is a real
    violation; ``raw["undetermined"]`` lists focus nodes neither proven to conform nor to violate.
    ``unknown`` never means ``refuted``. Raises :class:`LeanRDFInputError` on exit 3 only."""
    return call("validate", data=data, shapes=shapes, **opts)


def query(*, location: PathLike, query: str, regime: Optional[str] = None,
          axioms: Optional[PathLike] = None, **opts: Any) -> Verdict:
    """Run a SPARQL 1.1 query with ``leanrdf-sparql query`` (the proven evaluator).

    ``proven`` (0): the rows are the algebra's answer (``executeRows_answer``); ``raw["results"]``
    (SELECT, ASK) or ``raw["graph"]`` (CONSTRUCT, DESCRIBE). Without ``regime``, no entailment: a
    missing row is not a refutation, as ``unknown`` never means ``refuted``. With ``regime``
    (``simple``, ``rdf``, ``rdfs``) and optionally ``axioms`` (domain rules), the query runs over the
    certified closure (``regimeRows_answer``); ``raw["complete"]`` true means absence-sensitive
    operators are correct for the regime (``bgp_complete``), false that the answer is relative to
    the closure. Raises on exit 3 only."""
    return call("query", location=location, query=query, regime=regime, axioms=axioms, **opts)


def gate(*, store: PathLike, add: PathLike, shapes: PathLike, tx: int, first_eid: int,
         remove: Optional[PathLike] = None, manifest: Optional[PathLike] = None,
         policy: Optional[str] = None, clash: Optional[Sequence[PathLike]] = None,
         clash_rules: Optional[str] = None, model: Optional[PathLike] = None, **opts: Any) -> Verdict:
    """Decide whether to admit a write with ``leanrdf-gate admit``; nothing is written.

    ``proven`` (0): admitted, the new records in ``raw``. ``rejected`` (1 shapes or missing
    model, 2 rejected certificate or model). ``inconsistent`` (4): a clash on the post-state.
    ``consistency: unknown`` means no model was checked; ``unknown`` never means ``refuted``.
    Raises :class:`LeanRDFInputError` on exit 3 only."""
    return call("gate", store=store, add=add, remove=remove, shapes=shapes, manifest=manifest,
                tx=tx, first_eid=first_eid, policy=policy, clash=clash, clash_rules=clash_rules,
                model=model, **opts)


def policy_decide(*, policies: PathLike, data: PathLike, agent: str, action: str, target: str,
                  purpose: str, permit: Optional[PathLike] = None, absence: Optional[PathLike] = None,
                  deny: Optional[PathLike] = None, clash: Optional[PathLike] = None,
                  prefixes: Optional[Sequence[str]] = None, axioms: Optional[PathLike] = None,
                  **opts: Any) -> Verdict:
    """Decide an agent's tool call against a policy base with ``leanrdf-policy decide``.

    ``raw["decision"]``: ``permit`` (verdict ``proven``, 0), ``deny`` (``refuted``, 5) or
    ``not-decided`` (``unknown``, 1: refuse the call, but it is neither a permit nor a deny;
    ``unknown`` never means ``refuted``); ``inconsistent`` (4); ``rejected`` (2) evidence.
    ``axioms``: domain rules (N3, trusted input) the decision is relative to.
    Raises :class:`LeanRDFInputError` on exit 3 only."""
    return call("policy_decide", policies=policies, data=data, agent=agent, action=action,
                target=target, purpose=purpose, permit=permit, absence=absence, deny=deny,
                clash=clash, prefixes=prefixes, axioms=axioms, **opts)
