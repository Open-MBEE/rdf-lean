"""Tests of the leanrdf wrapper.

The argument mapping is tested without executables, against the expectations of the MCP
server's own test (mcp/McpTestsMain.lean, argumentMapping). The calls run the executables on
the files of examples/: through LEANRDF_BIN (they fail if one is missing there), else PATH;
without LEANRDF_BIN they are skipped when the executables are not on PATH.
Run: LEANRDF_BIN=dist/leanrdf-VERSION-OS-ARCH/bin python3 -m unittest discover -s wrappers/python/tests
"""
import os
import shutil
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
import leanrdf  # noqa: E402

EX = Path(__file__).resolve().parents[3] / "examples"


def ex(group, name):
    return str(EX / group / name)


def have_binaries():
    # With LEANRDF_BIN set, the calls run (and fail if an executable is missing there);
    # without it, they are skipped unless every executable is on PATH.
    if os.environ.get("LEANRDF_BIN"):
        return True
    return all(shutil.which(t[0]) for t in leanrdf.TOOLS.values())


class ArgumentMapping(unittest.TestCase):
    # @tg: verifies:: [[openspec:distribution#Language wrappers#Arguments map as in the MCP server]] {level: unit}
    def test_gate(self):
        self.assertEqual(
            leanrdf.command_line("gate", {"store": "m.jsonl", "add": "a.nt", "shapes": "s.ttl", "tx": 9,
                                          "first_eid": 40, "clash": ["a.json", "b.json"]}),
            ["leanrdf-gate", "admit", "--store", "m.jsonl", "--add", "a.nt", "--shapes", "s.ttl",
             "--tx", "9", "--first-eid", "40", "--clash", "a.json", "--clash", "b.json", "--json"])

    def test_check(self):
        self.assertEqual(
            leanrdf.command_line("check", {"data": "d.nt", "cert": "c.json", "regime": "owl",
                                           "datatypes": ["xsd:integer", "xsd:decimal"]}),
            ["leanrdf-check", "--data", "d.nt", "--cert", "c.json", "--rules", "owl",
             "--datatypes", "xsd:integer,xsd:decimal", "--json"])

    def test_impact(self):
        self.assertEqual(
            leanrdf.command_line("impact", {"statements": "s.jsonl", "from": "asof:5", "to": "now",
                                            "certificates": ["x.json", "y.json"]}),
            ["leanrdf-check", "impact", "--statements", "s.jsonl", "--from", "asof:5", "--to", "now",
             "x.json", "y.json", "--json"])

    def test_policy(self):
        self.assertEqual(
            leanrdf.command_line("policy_decide", {
                "policies": "p.ttl", "data": "d.nt", "agent": "ex:a", "action": "ex:x", "target": "ex:t",
                "purpose": "ex:u", "prefixes": ["hr=http://example.org/hr#"]}),
            ["leanrdf-policy", "decide", "--policies", "p.ttl", "--data", "d.nt", "--agent", "ex:a",
             "--action", "ex:x", "--target", "ex:t", "--purpose", "ex:u",
             "--prefix", "hr=http://example.org/hr#", "--json"])

    # @tg: verifies:: [[openspec:sparql-entailment#Regime command line#The MCP tool and the wrappers take a regime]] {level: unit}
    # @tg: verifies:: [[openspec:distribution#Language wrappers#The wrappers pass a query regime]] {level: unit}
    def test_regime(self):
        self.assertEqual(
            leanrdf.command_line("query", {"location": "d.ttl", "query": "ASK {}", "regime": "rdfs",
                                           "axioms": "r.n3"}),
            ["leanrdf-sparql", "query", "--location", "d.ttl", "--query", "ASK {}", "--regime", "rdfs",
             "--axioms", "r.n3", "--json"])

    # @tg: verifies:: [[openspec:domain-rules#Domain rules option#The wrappers take axioms]] {level: unit}
    def test_axioms(self):
        self.assertEqual(
            leanrdf.command_line("entail", {"data": "d.nt", "query": "q.nt", "axioms": "r.n3"}),
            ["leanrdf-decide", "--data", "d.nt", "--query", "q.nt", "--axioms", "r.n3", "--json"])

    # @tg: verifies:: [[openspec:distribution#Wrapper explanations#The wrappers explain]] {level: unit}
    def test_explain_and_minimize(self):
        self.assertEqual(
            leanrdf.command_line("explain", {"data": "d.nt", "cert": "c.json"}),
            ["leanrdf-check", "--explain", "--data", "d.nt", "--cert", "c.json", "--json"])
        self.assertEqual(
            leanrdf.command_line("check", {"data": "d.nt", "cert": "c.json", "minimize": True, "out": "m.json"}),
            ["leanrdf-check", "--data", "d.nt", "--cert", "c.json", "--minimize", "--out", "m.json", "--json"])
        self.assertEqual(
            leanrdf.command_line("check", {"data": "d.nt", "cert": "c.json", "minimize": False}),
            ["leanrdf-check", "--data", "d.nt", "--cert", "c.json", "--json"])
        with self.assertRaises(TypeError):
            leanrdf.command_line("check", {"data": "d.nt", "cert": "c.json", "minimize": "yes"})

    def test_paths(self):
        self.assertEqual(leanrdf.command_line("validate", {"data": Path("a.ttl"), "shapes": "b.ttl"}),
                         ["leanrdf-shacl", "validate", "--data", "a.ttl", "--shapes", "b.ttl", "--json"])

    def test_bad_arguments(self):
        for tool, args in [
            ("classify", {"data": "x.nt"}),
            ("check", {"data": "u.nt"}),
            ("validate", {"data": "a.ttl", "shapes": "b.ttl", "strict": True}),
            ("gate", {"store": "m", "add": "a", "shapes": "s", "tx": "nine", "first_eid": 1}),
            ("gate", {"store": "m", "add": "a", "shapes": "s", "tx": -1, "first_eid": 1}),
        ]:
            with self.assertRaises(TypeError, msg=f"{tool} {args}"):
                leanrdf.command_line(tool, args)
        with self.assertRaises(ValueError):
            leanrdf.command_line("entail", {"data": "d.nt", "query": "q.nt", "regime": "owl"})

    def test_missing_binary(self):
        with tempfile.TemporaryDirectory() as d, self.assertRaises(leanrdf.LeanRDFNotFoundError):
            leanrdf.validate(data="a.ttl", shapes="b.ttl", bin_dir=d)


# @tg: verifies:: [[openspec:distribution#Language wrappers#Every tool runs on the examples]] {level: e2e}
# @tg: verifies:: [[openspec:distribution#Language wrappers#Tests skip without executables]] {level: unit}
@unittest.skipUnless(have_binaries(), "LeanRDF executables not found (set LEANRDF_BIN)")
class Calls(unittest.TestCase):
    def assertVerdict(self, v, verdict, code):
        self.assertIsInstance(v, leanrdf.Verdict)
        self.assertEqual((v.verdict, v.exit), (verdict, code), v.raw)
        self.assertEqual(v.raw.get("exit"), code)

    def test_check(self):
        cc = "certificate-check"
        v = leanrdf.check(data=ex(cc, "university.nt"), query=ex(cc, "query-kurt-person.nt"),
                          cert=ex(cc, "kurt-person.json"))
        self.assertVerdict(v, "proven", 0)
        self.assertTrue(v.theorem)
        v = leanrdf.check(data=ex(cc, "university.nt"), query=ex(cc, "query-kurt-person.nt"),
                          cert=ex(cc, "kurt-person-tampered.json"))
        self.assertVerdict(v, "rejected", 2)
        v = leanrdf.check(data=ex("inconsistency", "cats.nt"), cert=ex("inconsistency", "cats-clash.json"),
                          regime="owl")
        self.assertVerdict(v, "inconsistent", 4)

    def test_memory_and_impact(self):
        mem = "certified-memory"
        v = leanrdf.check(statements=ex(mem, "store.jsonl"), view="asof:5", query=ex(mem, "query-ada-person.nt"),
                          cert=ex(mem, "ada-person.json"))
        self.assertVerdict(v, "proven", 0)
        v = leanrdf.impact(statements=ex(mem, "store.jsonl"), from_="asof:5", to="now",
                           certificates=[ex(mem, n) for n in ("ada-person.json", "dist-665.json", "claim-665.json")])
        self.assertEqual(v.exit, 0)
        self.assertIsNone(v.verdict)
        self.assertEqual([c["status"] for c in v.raw["certificates"]], ["holds", "impacted", "holds"])

    # @tg: verifies:: [[openspec:distribution#Wrapper verdicts#Only input errors raise]] {level: e2e}
    def test_input_error_raises(self):
        cc = "certificate-check"
        with self.assertRaises(leanrdf.LeanRDFInputError) as e:
            leanrdf.check(data="missing.nt", query=ex(cc, "query-kurt-person.nt"), cert=ex(cc, "kurt-person.json"))
        self.assertEqual(e.exception.verdict.verdict, "input-error")
        self.assertEqual(e.exception.verdict.exit, 3)

    def test_countermodel(self):
        cm = "countermodels"
        v = leanrdf.check_countermodel(data=ex(cm, "pets.nt"), query=ex(cm, "query-tom-dog.nt"),
                                       countermodel=ex(cm, "tom-dog.json"))
        self.assertVerdict(v, "refuted", 5)
        v = leanrdf.check_countermodel(data=ex(cm, "pets.nt"), query=ex(cm, "query-tom-dog.nt"),
                                       countermodel=ex(cm, "tom-dog-forged.json"))
        self.assertVerdict(v, "rejected", 2)

    def test_entail(self):
        cc, cm = "certificate-check", "countermodels"
        self.assertVerdict(leanrdf.entail(data=ex(cc, "university.nt"), query=ex(cc, "query-kurt-person.nt")),
                           "proven", 0)
        self.assertVerdict(leanrdf.entail(data=ex(cm, "pets.nt"), query=ex(cm, "query-tom-dog.nt"), regime="rdfs"),
                           "refuted", 5)
        # unknown is returned, not raised, and is not refuted
        v = leanrdf.entail(data=ex(cc, "university.nt"), query=ex(cc, "query-kurt-person.nt"), max_triples=1)
        self.assertVerdict(v, "unknown", 1)

    def test_entail_evidence_is_checked(self):
        cc = "certificate-check"
        with tempfile.TemporaryDirectory() as d:
            out = os.path.join(d, "cert.json")
            self.assertVerdict(leanrdf.entail(data=ex(cc, "university.nt"), query=ex(cc, "query-kurt-person.nt"),
                                              evidence=out), "proven", 0)
            self.assertVerdict(leanrdf.check(data=ex(cc, "university.nt"), query=ex(cc, "query-kurt-person.nt"),
                                             cert=out), "proven", 0)

    def test_validate(self):
        se = "shacl-employees"
        v = leanrdf.validate(data=ex(se, "invalid.ttl"), shapes=ex(se, "shapes.ttl"))
        self.assertVerdict(v, "rejected", 1)
        self.assertTrue(v.raw["results"])
        v = leanrdf.validate(data=ex(se, "valid.ttl"), shapes=ex(se, "shapes.ttl"))
        self.assertVerdict(v, "proven", 0)
        self.assertEqual(v.theorem, "validateSchema_conforms")

    def test_query(self):
        q = "PREFIX lib: <http://example.org/library#> SELECT ?n WHERE { ?m a lib:Member ; lib:name ?n } ORDER BY ?n"
        v = leanrdf.query(location=ex("sparql-library", "library.ttl"), query=q)
        self.assertVerdict(v, "proven", 0)
        self.assertEqual([b["n"]["value"] for b in v.raw["results"]["results"]["bindings"]], ["Ana", "Ben"])

    # @tg: verifies:: [[openspec:sparql-entailment#Regime command line#The MCP tool and the wrappers take a regime]] {level: e2e}
    def test_query_regime(self):
        se, dr = "sparql-entailment", "domain-rules"
        q = "PREFIX ex: <http://example.org/campus#> SELECT ?x WHERE { ?x a ex:Person MINUS { ?x a ex:Staff } }"
        v = leanrdf.query(location=ex(se, "campus.ttl"), query=q, regime="rdfs")
        self.assertVerdict(v, "proven", 0)
        self.assertEqual((v.theorem, v.raw["regime"], v.raw["complete"]), ("regimeRows_answer", "rdfs", True))
        self.assertEqual([b["x"]["value"] for b in v.raw["results"]["results"]["bindings"]],
                         ["http://example.org/campus#emmy"])
        v = leanrdf.query(location=ex(dr, "data.nt"), regime="rdfs", axioms=ex(dr, "rules.n3"),
                          query="PREFIX ex: <http://example.org/> SELECT ?x WHERE { ?x ex:mayRead ?d }")
        self.assertVerdict(v, "proven", 0)
        self.assertEqual((v.raw["complete"], v.raw["axioms"]["count"]), (False, 2))

    def test_gate(self):
        wg = "write-gate"
        v = leanrdf.gate(store=ex(wg, "memory.jsonl"), add=ex(wg, "ada-add.nt"), shapes=ex(wg, "shapes.ttl"),
                         manifest=ex(wg, "ada-manifest.json"), tx=9, first_eid=40)
        self.assertVerdict(v, "proven", 0)
        v = leanrdf.gate(store=ex(wg, "memory.jsonl"), add=ex(wg, "tom-add.nt"), shapes=ex(wg, "shapes.ttl"),
                         clash=[ex(wg, "tom-clash.json")], tx=9, first_eid=40)
        self.assertVerdict(v, "inconsistent", 4)

    def test_policy(self):
        pg = "policy-guard"
        v = leanrdf.policy_decide(policies=ex(pg, "policies.ttl"), data=ex(pg, "data.nt"), agent="ex:ada",
                                  action="ex:read", target="ex:payroll", purpose="ex:review",
                                  deny=ex(pg, "payroll-deny.json"))
        self.assertVerdict(v, "refuted", 5)
        self.assertEqual((v.raw["decision"], v.theorem), ("deny", "decide_deny_sound"))
        v = leanrdf.policy_decide(policies=ex(pg, "policies.ttl"), data=ex(pg, "data.nt"), agent="ex:ada",
                                  action="ex:read", target="ex:payroll", purpose="ex:review")
        self.assertVerdict(v, "unknown", 1)

    # @tg: verifies:: [[openspec:domain-rules#Domain rules option#The wrappers take axioms]] {level: e2e}
    def test_axioms(self):
        dr = "domain-rules"
        rules = ex(dr, "rules.n3")
        v = leanrdf.entail(data=ex(dr, "data.nt"), query=ex(dr, "alice-reads.nt"), axioms=rules)
        self.assertVerdict(v, "proven", 0)
        self.assertEqual(v.theorem, "checkQuery_sound_under")
        self.assertEqual(v.raw["axioms"]["rules"], ["nda-holder", "nda-holder-reads-design-docs"])
        v = leanrdf.check(data=ex(dr, "data.nt"), query=ex(dr, "alice-reads.nt"),
                          cert=ex(dr, "alice-reads.json"), axioms=rules)
        self.assertVerdict(v, "proven", 0)
        v = leanrdf.check(data=ex(dr, "data.nt"), query=ex(dr, "alice-reads.nt"),
                          cert=ex(dr, "alice-reads.json"))
        self.assertVerdict(v, "rejected", 2)
        v = leanrdf.policy_decide(policies=ex(dr, "policies.ttl"), data=ex(dr, "data.nt"), agent="ex:alice",
                                  action="ex:read", target="ex:spec42", purpose="ex:review",
                                  permit=ex(dr, "alice-permit.json"), absence=ex(dr, "alice-absence.json"),
                                  axioms=rules)
        self.assertVerdict(v, "proven", 0)
        self.assertEqual((v.raw["decision"], v.theorem), ("permit", "decide_permit_sound_under"))

    # @tg: verifies:: [[openspec:distribution#Wrapper explanations#The wrappers explain]] {level: e2e}
    def test_explain(self):
        xp, dr = "explanations", "domain-rules"
        v = leanrdf.explain(data=ex(xp, "chain.nt"), query=ex(xp, "query-ada-agent.nt"),
                            cert=ex(xp, "ada-agent.json"))
        self.assertEqual((v.verdict, v.exit, v.theorem), ("proven", 0, "checkQuery_sound"))
        e = v.raw["explanation"]
        self.assertEqual((len(e["steps"]), e["goals"][0]["step"]), (9, 8))
        self.assertTrue(all(s["kind"] in ("fact", "rule") for s in e["steps"]))
        v = leanrdf.explain(data=ex(dr, "data.nt"), query=ex(dr, "alice-reads.nt"),
                            cert=ex(dr, "alice-reads.json"), axioms=ex(dr, "rules.n3"))
        self.assertEqual(v.raw["explanation"]["assumptions"], ["nda-holder", "nda-holder-reads-design-docs"])
        v = leanrdf.explain(data=ex(xp, "chain.nt"), query=ex(xp, "query-ada-agent.nt"),
                            cert=ex(xp, "ada-agent-tampered.json"))
        self.assertEqual((v.verdict, v.exit, v.raw["explanation"]), ("rejected", 2, None))
        v = leanrdf.explain(data=ex(dr, "data.nt"), query=ex(dr, "dave-reads.nt"),
                            countermodel=ex(dr, "dave-reads.json"), axioms=ex(dr, "rules.n3"))
        self.assertEqual((v.verdict, len(v.raw["explanation"]["falseInModel"])), ("refuted", 1))
        v = leanrdf.check(data=ex(xp, "chain.nt"), query=ex(xp, "query-ada-agent.nt"),
                          cert=ex(xp, "ada-agent-padded.json"), minimize=True)
        self.assertEqual(v.raw["minimized"], {"before": 12, "after": 9})

    def test_relative_paths_use_cwd(self):
        cc = EX / "certificate-check"
        v = leanrdf.check(data="university.nt", query="query-kurt-person.nt", cert="kurt-person.json", cwd=cc)
        self.assertVerdict(v, "proven", 0)


if __name__ == "__main__":
    unittest.main()
