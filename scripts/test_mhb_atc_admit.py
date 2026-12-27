#!/usr/bin/env python3
"""Offline replay of default and overflow MHB-ATC admission decisions."""
from __future__ import annotations

import unittest
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from mhb_atc_stage import parse_intent
from mhb_atc_admit import (plan as production_plan, STAGED_LABEL, ACTIVE_LABEL,
                              filter_reconciliation_issues)
from mhb_atc_stage import MARKER

EMPTY_VERIFIED_INVENTORY = {
    "decision": "inventory-validated", "admission_clear": True,
    "active_refs": [], "closed_history": [], "total_refs": 0,
}


def plan(issues, prs, inventory=None):
    return production_plan(issues, prs, EMPTY_VERIFIED_INVENTORY
                           if inventory is None else inventory)


A, B = ("a" * 40, "b" * 40)


def label(name):
    return {"name": name}


def issue(n=101, branch="hamster/staged/mhb-atc/example",
          sha=A, created="2026-11-06T08:00:00Z", state="atc: staged"):
    data = parse_intent(branch, sha, sha)
    return {"state": "open", "number": n, "title": data["title"],
            "body": data["body"], "created_at": created,
            "user": {"login": "github-actions[bot]"},
            "labels": [label(state), label("lane: " + data["lane"])]}


def pr(n=555, branch="hamster/staged/mhb-atc/live"):
    return {"state": "open", "number": n, "head": {"ref": branch}, "labels": []}


class AdmissionTests(unittest.TestCase):
    def test_oldest_candidate_first(self):
        older = issue()
        newer = issue(102, "hamster/staged/stdlib/parser", B,
                      "2026-11-06T08:01:00Z")
        self.assertEqual(plan([newer, older], [])["candidate_issue"], 101)

    def test_ties_break_by_issue_number(self):
        a = issue(107)
        b = issue(102, "hamster/staged/stdlib/parser", B)
        self.assertEqual(plan([a, b], [])["candidate_issue"], 102)

    def test_active_stage_pr_blocks_slot(self):
        result = plan([issue()], [pr()])
        self.assertEqual(result["decision"], "hold")
        self.assertEqual(result["open_staged_prs"], [555])

    def test_admitted_pr_blocks_even_if_not_staged_namespace(self):
        live = pr(branch="some/other/branch")
        live["labels"].append(label(ACTIVE_LABEL))
        self.assertEqual(plan([issue()], [live])["decision"], "hold")

    def test_unlabelled_immutable_admitted_pr_blocks_slot(self):
        # A crashed publisher may leave an open PR before labels are written.
        live = pr(branch="hamster/admitted/atc-101-mhb-atc-" + A)
        self.assertEqual(plan([issue()], [live])["decision"], "hold")
        self.assertEqual(plan([issue()], [live])["open_staged_prs"], [555])

    def test_admitted_pr_seen_in_issues_api_is_not_a_candidate_issue(self):
        live = pr()
        live["labels"] = [label(ACTIVE_LABEL)]
        as_issue = {"state": "open", "number": 555,
                    "pull_request": {"url": "https://api.github.com/pr/555"},
                    "labels": [label(ACTIVE_LABEL)]}
        result = plan([as_issue, issue()], [live])
        self.assertEqual(result["decision"], "hold")
        self.assertEqual(result["open_staged_prs"], [555])

    def test_interrupted_admission_reserves_capacity_without_pr(self):
        result = plan([issue(state="atc: admitting")], [])
        self.assertEqual(result["decision"], "hold")
        self.assertEqual(result["unreconciled_issue_ids"], [101])

    def test_admitting_pr_in_issues_api_is_rejected(self):
        as_issue = {"state": "open", "number": 555,
                    "pull_request": {"url": "https://api.github.com/pr/555"},
                    "labels": [label("atc: admitting")]}
        with self.assertRaises(ValueError):
            plan([as_issue], [])

    def test_admitted_issue_without_pr_fails_closed(self):
        result = plan([issue(state=ACTIVE_LABEL)], [])
        self.assertEqual(result["decision"], "hold")
        self.assertEqual(result["unreconciled_issue_ids"], [101])

    def test_empty_queue_holds(self):
        self.assertEqual(plan([], [])["reason"], "no staged candidates")

    def test_mislabelled_and_unsafe_records_fail_closed(self):
        bads = []
        x = issue(); x["user"] = {"login": "untrusted"}; bads.append(x)
        x = issue(); x["labels"] = [label(STAGED_LABEL), label("lane: bogus")]; bads.append(x)
        x = issue(); x["title"] = "mismatched"; bads.append(x)
        x = issue(); x["body"] = "<invalid>"; bads.append(x)
        x = issue(); x["labels"].append(label(ACTIVE_LABEL)); bads.append(x)
        x = issue(); x["pull_request"] = {"url": "fake"}; bads.append(x)
        for bad in bads:
            with self.subTest(number=bad.get("number"), record=bad):
                with self.assertRaises(ValueError):
                    plan([bad], [])

    def test_duplicate_branch_records_fail_closed(self):
        with self.assertRaisesRegex(ValueError, "duplicate staged branch"):
            plan([issue(101), issue(103)], [])

    def test_second_candidate_waits_until_first_is_closed_and_released(self):
        first = issue(101, "hamster/staged/mhb-atc/one", A)
        first["labels"] = [label("atc: admitted"), label("lane: mhb-atc")]
        second = issue(102, "hamster/staged/stdlib/two", B,
                       "2026-11-05T00:01:00Z")
        live = pr(n=555, branch="hamster/staged/mhb-atc/one")
        self.assertEqual(plan([first, second], [live])["decision"], "hold")
        # Once a reconciler closes the first candidate after its PR closes,
        # only the second eligible issue remains in the open queue.
        decision = plan([second], [])
        self.assertEqual(decision["decision"], "would-admit")
        self.assertEqual(decision["candidate_issue"], 102)

    def test_incomplete_api_snapshots_fail_closed(self):
        for issues, prs in ((None, []), ([], None), ({}, []), ([], {})):
            with self.subTest(issues=issues, prs=prs):
                with self.assertRaises(ValueError):
                    plan(issues, prs)

    def test_invalid_open_prs_fail_closed(self):
        for bad in ({"state": "open", "head": None},
                    {"state": "closed", "head": {"ref": "foo"}, "labels": []}):
            with self.subTest(pr=bad):
                with self.assertRaises(ValueError):
                    plan([issue()], [bad])

    def test_unknown_unresolved_protected_ref_holds_without_open_pr(self):
        evidence = {"decision": "inventory-validated",
                    "admission_clear": False,
                    "active_refs": [{"issue": 1701, "pr": 1702}]}
        self.assertEqual(plan([issue()], [], evidence)["decision"], "hold")

    def test_missing_protected_inventory_is_never_admission(self):
        for evidence in (None, {}, {"decision": "hold"},
                         {"decision": "inventory-validated",
                          "active_refs": [], "admission_clear": "yes"}):
            with self.subTest(evidence=evidence), self.assertRaises(ValueError):
                production_plan([issue()], [], evidence)

    def test_lost_final_lifecycle_label_fails_closed(self):
        x = issue()
        x["labels"] = [label("lane: mhb-atc")]
        with self.assertRaisesRegex(ValueError, "lost all lifecycle"):
            plan([x], [])

    def test_partially_applied_add_first_blocks_instead_of_disappearing(self):
        x = issue()
        x["labels"].append(label("atc: admitting"))
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            plan([x], [])

    def test_r2_untrusted_unlabelled_title_is_not_damaged_reservation(self):
        outsider = {
            "number": 1999, "state": "open",
            "title": "ATC candidate: please investigate",
            "body": "An ordinary issue", "labels": [],
            "user": {"login": "ordinary-outsider", "id": 12345, "type": "User"},
        }
        selected = plan([outsider, issue()], [])
        self.assertEqual(selected["decision"], "would-admit")
        self.assertEqual(selected["candidate_issue"], 101)
        # The reconciling workflow uses this exact shared classifier.
        self.assertEqual(filter_reconciliation_issues([outsider, issue()]),
                         [issue()])

    def test_r2_untrusted_unlabelled_marker_quote_is_not_candidate(self):
        outsider = {
            "number": 1999, "state": "open",
            "title": "Question about the staging marker",
            "body": MARKER + "\nThis is quoted documentation.",
            "labels": [], "user": {"login": "ordinary-outsider"},
        }
        self.assertEqual(plan([outsider, issue()], [])["candidate_issue"], 101)
        self.assertEqual(filter_reconciliation_issues([outsider, issue()]),
                         [issue()])

    def test_r2_actual_trusted_lost_label_still_blocks_both_planners(self):
        trusted = issue()
        trusted["labels"] = [{"name": "lane: mhb-atc"}]
        with self.assertRaisesRegex(ValueError, "lost all lifecycle"):
            plan([trusted], [])
        self.assertEqual(filter_reconciliation_issues([trusted]), [trusted])

    def test_r2_untrusted_labelled_candidate_still_fails_closed(self):
        outsider = {
            "number": 1999, "state": "open",
            "title": "ordinary issue", "body": "not an ATC candidate",
            "labels": [label("atc: staged")],
            "user": {"login": "ordinary-outsider"},
        }
        self.assertEqual(filter_reconciliation_issues([outsider]), [outsider])
        with self.assertRaisesRegex(ValueError, "not created by trusted"):
            plan([outsider], [])

    def test_r2_reconciler_uses_the_same_trusted_classifier(self):
        workflow = (Path(__file__).resolve().parents[1] /
                    ".github/workflows/mhb-atc-reconcile.yml").read_text(encoding="utf-8")
        self.assertIn("python3 scripts/mhb_atc_admit.py --filter-candidates", workflow)
        self.assertIn("--issues /tmp/atc-all-open-issues.json > /tmp/atc-issues.json",
                      workflow)
        self.assertNotIn("map(select((has(\"pull_request\") | not) and", workflow)

    def test_r2_duplicate_lifecycle_labels_are_not_filtered(self):
        damaged = issue()
        damaged["labels"].append(label("atc: admitting"))
        self.assertEqual(filter_reconciliation_issues([damaged]), [damaged])
        with self.assertRaisesRegex(ValueError, "ambiguous"):
            plan([damaged], [])

    def test_only_staged_issues_are_candidates(self):
        arbitrary = {"state": "open", "number": 2, "labels": [],
                     "title": "ordinary issue"}
        self.assertEqual(plan([arbitrary, issue()], [])["candidate_issue"], 101)


class OverflowTests(unittest.TestCase):
    def setUp(self):
        import base64
        import subprocess
        import tempfile
        from unittest.mock import patch
        import mhb_atc_overflow as o
        self.o = o
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.directory = Path(self.tmp.name)
        self.key = str(self.directory / "fixture")
        subprocess.check_call(["openssl", "genpkey", "-algorithm", "ED25519", "-out", self.key])
        pub = subprocess.check_output(["openssl", "pkey", "-in", self.key, "-pubout", "-outform", "DER"])
        self.original = o.PUBLIC
        pin = patch.object(o, "PUBLIC", base64.b64encode(pub).decode())
        pin.start()
        self.addCleanup(pin.stop)
        self.lane, self.other = "rocq-refinement", "impl-audit"
        self.ref = "hamster/admitted/atc-3001-rocq-refinement-" + A
        self.a = issue(3001, "hamster/staged/rocq-refinement/work", A, state=ACTIVE_LABEL)
        self.b = issue(3003, "hamster/staged/impl-audit/r18-3002-work", B)
        self.a["user"]["id"] = self.b["user"]["id"] = 41898282
        self.pr = pr(3002, self.ref)
        self.base = "c"*40
        self.pr.update(base=dict(ref="main", sha=self.base), draft=False, user={"id": 357316289},
                       labels=[label(ACTIVE_LABEL), label("lane: " + self.lane)])
        self.pr["head"]["sha"] = A
        self.inv = dict(EMPTY_VERIFIED_INVENTORY, admission_clear=False, total_refs=1,
                        active_refs=[dict(issue=3001, pr=3002, pr_state="open", ref=self.ref)],
                        closed_history=[])
        self.now = 1800000000
        self.doc = dict(domain=o.DOMAIN+"stop", at=self.now-300, pr=3002, head=A,
                        lane=self.lane, next=self.other, kind="REFUSAL")
        self.msg = self.sign()
        self.left = [dict(filename="proof/A.v", status="added")]
        self.right = [dict(filename="test/B.hs", status="modified")]

    def sign(self, **kw):
        import subprocess
        raw = self.o.wire(dict(self.doc, **kw))
        msg = self.directory / "payload"
        msg.write_bytes(raw)
        sig = subprocess.check_output(["openssl", "pkeyutl", "-sign", "-rawin", "-inkey",
                                       self.key, "-in", str(msg)])
        return "Add test coverage\n\nPhil-R18: " + self.o.encode(raw) + "." + self.o.encode(sig)

    def get(self, path):
        if path == "git/commits/" + B:
            return dict(sha=B, message=self.msg)
        if path == "git/ref/heads/main":
            return {"object": dict(sha=self.base)}
        for sha, rows in ((A, self.left), (B, self.right)):
            if path == f"compare/{self.base}...{sha}":
                return dict(base_commit=dict(sha=self.base), merge_base_commit=dict(sha=self.base),
                            status="ahead", behind_by=0, total_commits=1, files=rows, commits=[dict(sha=sha)])
        self.fail("unexpected provider read")

    def decide(self, **kw):
        args = dict(issues=[self.b, self.a], prs=[self.pr], inventory=self.inv,
                    overflow_read=self.get, now=lambda: self.now)
        return production_plan(**dict(args, **kw))

    def test_exact_refusal_and_attended_variants(self):
        for kind in ("REFUSAL", "INFRA", "GREEN"):
            self.msg = self.sign(kind=kind)
            result = self.decide()
            self.assertEqual(result["decision"], "would-admit")
            self.assertEqual(result["candidate_issue"], 3003)
            self.assertEqual(result["capacity"], 2)
            self.assertEqual(result["overflow"]["primary"], 3002)
            self.assertEqual(self.decide(), result)

    def test_no_read_port_or_plain_candidate(self):
        self.assertEqual(self.decide(overflow_read=None)["decision"], "hold")
        self.assertEqual(self.decide(issues=[self.a, issue()])["decision"], "hold")

    def test_no_orphan_fallback(self):
        self.assertEqual(plan([self.b], [])["decision"], "hold")

    def test_orphan_does_not_consume_free_ordinary_slot(self):
        result = plan([self.b, issue()], [])
        self.assertEqual((result["capacity"], result["candidate_issue"]), (1, 101))

    def test_wrong_signer_and_edit(self):
        from unittest.mock import patch
        with patch.object(self.o, "PUBLIC", self.original):
            self.assertEqual(self.decide()["decision"], "hold")
        self.msg = self.msg[:-6]+";;;;;;"
        self.assertEqual(self.decide()["decision"], "hold")

    def test_wrong_report(self):
        for values in (dict(at=self.now+1), dict(at=self.now-10700), dict(at=self.now-10801),
                       dict(head=B), dict(pr=3001), dict(kind="HOLD"), dict(next="p8-representation"),
                       dict(domain=self.o.DOMAIN+"notice"), dict(auth="yes"), dict(lane=self.other)):
            with self.subTest(values):
                self.msg = self.sign(**values)
                self.assertEqual(self.decide()["decision"], "hold")

    def test_no_third_or_duplicate_or_interrupted_publication(self):
        self.assertEqual(self.decide(prs=[self.pr, pr()])["decision"], "hold")
        self.assertEqual(self.decide(issues=[self.a,self.b,issue()])["decision"], "hold")
        self.assertEqual(self.decide(issues=[self.a,self.b,issue(state="atc: admitting")])["decision"], "hold")
        self.inv["active_refs"].append(dict(self.inv["active_refs"][0]))
        self.assertEqual(self.decide()["decision"], "hold")

    def test_replay_after_overflow_closed(self):
        self.inv.update(total_refs=2, closed_history=[dict(pr=3004, issue=3003)])
        self.assertEqual(self.decide()["decision"], "hold")

    def test_disagreeing_controller_facts(self):
        self.pr["draft"] = True
        self.assertEqual(self.decide()["decision"], "hold")
        self.pr["draft"] = False
        self.inv["active_refs"][0]["pr_state"] = "closed"
        self.assertEqual(self.decide()["decision"], "hold")
        self.inv["active_refs"][0]["pr_state"] = "open"
        self.a["labels"][0] = label("atc: admitting")
        self.assertEqual(self.decide()["decision"], "hold")

    def test_base_moved(self):
        self.pr["base"]["sha"] = "d"*40
        self.assertEqual(self.decide()["decision"], "hold")

    def test_path_rename_prefix_and_cap(self):
        for files in ([dict(filename="proof/A.v", status="removed")],
                      [dict(filename="proof", status="added")],
                      [dict(filename="else", previous_filename="PROOF/a.v", status="renamed")],
                      self.right*300, []):
            self.right = files
            self.assertEqual(self.decide()["decision"], "hold")

    def test_missing_or_ambiguous_trailer(self):
        for text in (self.msg+"\n\n"+self.msg, self.msg+"\nmore", "ordinary"):
            self.msg = text
            self.assertEqual(self.decide()["decision"], "hold")

    def test_provider_failure(self):
        def fail(_):
            raise OSError("timeout")
        self.assertEqual(self.decide(overflow_read=fail)["decision"], "hold")


if __name__ == "__main__":
    unittest.main()
