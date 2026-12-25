#!/usr/bin/env python3
"""Offline replay tests for trusted MHB-ATC staging intent validation."""
from __future__ import annotations

import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from mhb_atc_stage import MARKER, SUMMARY_MARKER, commit_summary, parse_intent
from mhb_atc_admit import machine_record
from mhb_atc_immutable import contract

A = "a" * 40
B = "b" * 40


class StageIntentTests(unittest.TestCase):
    def test_issue_and_pr_lead_with_the_engineering_change(self):
        branch = "hamster/staged/impl-audit/arith-n1b-boundary-order-regressions"
        title = "Add regression tests for U32 arithmetic boundaries and operand identity"
        task = "Test operand ordering and intermediate overflow in U32 arithmetic"
        description = ("Distinct bindings with equal values must keep their identities. "
                       "The verifier must reject an intermediate overflow even if the final value fits.")
        message = f"{title}\n\n{description}\n\nIssue-title: {task}\nRefs: #2075"
        summary = commit_summary(message, ["test/RunnableMain.hs"])
        issue = parse_intent(branch, A, A, summary=summary)
        self.assertEqual(issue["title"], task)
        self.assertTrue(issue["body"].startswith(SUMMARY_MARKER + "\n" + description))
        record = machine_record(issue)
        self.assertEqual(record, issue)
        pr = contract(2097, "impl-audit", branch, A, "abiggerhammer/phil", summary=record["summary"])
        self.assertEqual(pr["title"], title)
        self.assertTrue(pr["body"].startswith(description))
        self.assertIn("#2075, #2097", pr["body"])
        for item in (issue, pr):
            intro, metadata = item["body"].split("<details>")
            self.assertNotIn(branch, intro)
            self.assertIn("<summary>Integration metadata</summary>", metadata)
            self.assertIn(branch, metadata)
            self.assertIn(A, metadata)
            self.assertTrue(metadata.endswith("</details>\n"))

    def test_subject_only_has_a_useful_fallback_without_blocking_staging(self):
        subject = "Cover closed U32 SSA boundary order and intermediate refusals"
        summary = commit_summary(subject, ["test/RunnableMain.hs"])
        self.assertEqual(summary["title"], subject)
        self.assertEqual(summary["issue_title"], subject)
        self.assertIn("test/RunnableMain.hs", summary["description"])
        self.assertEqual(commit_summary("test(parser): Reject incomplete input", [])["title"],
                         "Reject incomplete input")
        summary = commit_summary("Test parser\n\nExplain the\nchange.\n\nPrivate notes.", [])
        self.assertEqual(summary["description"], "Explain the change.")

    def test_untrusted_prose_cannot_add_commands_or_escape_metadata(self):
        for raw in ("@person", "Fixes #23", "<details>", "[skip ci]", "~~~json",
                    "https://example.com", "A"*601, "Text\u202ehidden", "Text\x00", "$(exit)"):
            message = f"{raw}\n\n{raw}\n\nIssue-title: {raw}\nRefs: #42 closes #43"
            summary = commit_summary(message, ["proof/Example.v", raw])
            with self.subTest(raw=raw):
                self.assertEqual(summary["title"], "Update proof/Example.v")
                self.assertIsNone(summary["related"])
                self.assertNotIn(raw, summary["description"])
                with self.assertRaises(ValueError):
                    parse_intent("hamster/staged/lane/test", A, A, summary=dict(summary, title=raw))

    def test_staging_versions_must_match_their_markers_and_layout(self):
        summary = commit_summary("Test parser", ["test/Parser.hs"])
        issue = parse_intent("hamster/staged/lane/test", A, A, summary=summary)
        for old, new in ((SUMMARY_MARKER, MARKER), ('"version": 2', '"version": 1'),
                         ("</details>", ""), ("test/Parser.hs", "test/Other.hs")):
            with self.subTest(old=old), self.assertRaises(ValueError):
                machine_record(dict(issue, body=issue["body"].replace(old, new, 1)))

    def test_authorized_exact_head_candidate(self):
        branch = "hamster/staged/mhb-atc/candidate-one"
        r = parse_intent(branch, A, A)
        self.assertEqual(r["lane"], "mhb-atc")
        self.assertEqual(r["head_sha"], A)
        self.assertEqual(r["title"], "ATC candidate: " + branch)
        self.assertTrue(r["body"].startswith(MARKER))
        self.assertIn('"head_sha": "' + A + '"', r["body"])
        self.assertIn("not an admitted PR", r["body"])

    def test_nested_staged_branches(self):
        r = parse_intent("hamster/staged/stdlib/regex/parser-v2", B, B)
        self.assertEqual(r["lane"], "stdlib")

    def test_head_sha_must_be_current(self):
        with self.assertRaisesRegex(ValueError, "stale candidate"):
            parse_intent("hamster/staged/mhb-atc/a", A, B)

    def test_invalid_shas_fail_closed(self):
        for sha in ("", "a" * 39, "A" * 40, "x" * 40, A + "x"):
            with self.subTest(sha=sha):
                with self.assertRaisesRegex(ValueError, "invalid exact SHA"):
                    parse_intent("hamster/staged/mhb-atc/a", sha, A)

    def test_unsafe_branches_fail_closed(self):
        for branch in (
            "hamster/impl-audit/legacy", "hamster/staged/",
            "hamster/staged/mhb-atc",
            "hamster/staged/BadLane/foo", "hamster/staged/mhb-atc/../evil",
            "hamster/staged/mhb-atc/x.lock", "hamster/staged/mhb-atc/x y",
            "hamster/staged/mhb-atc//empty", "hamster/staged/mhb-atc/foo@{bar}",
            "hamster/staged/mhb-atc/foo\nbar",
            "hamster/staged/mhb-atc/" + ("x" * 250),
        ):
            with self.subTest(branch=branch):
                with self.assertRaises(ValueError):
                    parse_intent(branch, A, A)

    def test_deterministic_machine_record(self):
        r1 = parse_intent("hamster/staged/surface/parser", A, A)
        r2 = parse_intent("hamster/staged/surface/parser", A, A)
        self.assertEqual(r1, r2)
        machine = r1["body"].split("~~~json\n", 1)[1].split("\n~~~", 1)[0]
        self.assertEqual(json.loads(machine), {
            "version": 1, "lane": "surface",
            "branch": "hamster/staged/surface/parser", "head_sha": A,
        })


if __name__ == "__main__":
    unittest.main()
