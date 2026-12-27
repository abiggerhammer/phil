#!/usr/bin/env python3
"""MHB ATC. One ordinary slot and one conditional overflow slot.

Only the trusted workflow supplies a read port for overflow checks. The trusted GitHub Actions
caller must revalidate the live branch head immediately before creating a PR.
"""
from __future__ import annotations

import argparse
import datetime as dt
import json
import re
import sys

from mhb_atc_stage import SUMMARY_MARKER, has_marker, parse_intent
from mhb_atc_immutable import ADMITTED_PREFIX

MARKER_FENCE = re.compile(r"~~~json\n(\{.*?\})\n~~~", re.DOTALL)
SHA = re.compile(r"[a-f0-9]{40}\Z")
ACTIVE_LABEL = "atc: admitted"
STAGED_LABEL = "atc: staged"
ADMITTING_LABEL = "atc: admitting"
TRUSTED_CREATOR = "github-actions[bot]"


def names(obj: dict) -> set[str]:
    labels = obj.get("labels", [])
    if not isinstance(labels, list):
        raise ValueError("malformed labels")
    output = set()
    for label in labels:
        if not isinstance(label, dict) or not isinstance(label.get("name"), str):
            raise ValueError("malformed label record")
        output.add(label["name"])
    return output


def is_atc_candidate_issue(issue: dict) -> bool:
    """Shared classification for admission and reconciliation.

    Lifecycle-labelled issues are always inspected, including untrusted ones:
    a claimed controller state must never silently become an admission.
    Unlabelled lookalikes are considered damaged reservations ONLY when their
    original GitHub creator is the trusted staging bot. Text alone is not
    evidence of a reservation; ordinary outsiders may quote either marker.
    Protected-ref inventory independently resolves its original issues.
    """
    if not isinstance(issue, dict) or issue.get("state") != "open":
        raise ValueError("unexpected issue in open-issue snapshot")
    labels = names(issue)
    if {STAGED_LABEL, ADMITTING_LABEL, ACTIVE_LABEL} & labels:
        return True
    if "pull_request" in issue:
        return False
    title, body = issue.get("title"), issue.get("body")
    looks_like_candidate = (
        (isinstance(title, str) and title.startswith("ATC candidate: ")) or
        has_marker(body)
    )
    creator = issue.get("user")
    return (looks_like_candidate and isinstance(creator, dict)
            and creator.get("login") == TRUSTED_CREATOR)


def filter_reconciliation_issues(issues: list) -> list[dict]:
    """Full open-issue snapshot -> controller-relevant issue records only."""
    if not isinstance(issues, list):
        raise ValueError("incomplete open issue snapshot")
    return [i for i in issues
            if is_atc_candidate_issue(i) and "pull_request" not in i]


def machine_record(issue: dict) -> dict:
    body = issue.get("body", "")
    if not has_marker(body):
        raise ValueError("candidate missing trusted staging marker")
    found = MARKER_FENCE.search(body)
    if not found:
        raise ValueError("candidate missing machine record")
    record = json.loads(found.group(1))
    v2 = body.startswith(SUMMARY_MARKER + "\n")
    keys = {"version", "lane", "branch", "head_sha"}
    if v2:
        keys.add("summary")
    if not isinstance(record, dict) or set(record) != keys:
        raise ValueError("candidate machine record has unexpected schema")
    if type(record["version"]) is not int or record["version"] != (2 if v2 else 1):
        raise ValueError("unsupported candidate record version")
    parsed = parse_intent(record["branch"], record["head_sha"], record["head_sha"],
                          summary=record.get("summary"))
    if v2 and body.rstrip("\n") != parsed["body"].rstrip("\n"):
        raise ValueError("candidate description mismatch")
    if parsed["lane"] != record["lane"]:
        raise ValueError("candidate record lane mismatch")
    return parsed


def branch_history(issues: list) -> dict[str, list]:
    """Keep the original name veto and index trusted records by branch.

    Two unrelated changes may legitimately have the same editorial title.
    A retitle must never make a previously registered branch reusable.
    """
    history = {}
    for row in issues:
        title = row["title"]
        branches = set()
        if title.startswith("ATC candidate: "):
            branches.add(title.removeprefix("ATC candidate: "))
        if (isinstance(row.get("user"), dict) and row["user"].get("login") == TRUSTED_CREATOR
                and has_marker(row.get("body"))):
            branches.add(machine_record(row)["branch"])
        for branch in branches:
            history.setdefault(branch, []).append(row)
    return history


def plan(issues: list, prs: list, inventory: dict, *, overflow_read=None, now=None) -> dict:
    """A single, fully reconciled primary may permit one distinct overflow."""
    if not isinstance(issues, list) or not isinstance(prs, list):
        raise ValueError("incomplete API snapshot")
    if (not isinstance(inventory, dict) or
        inventory.get("decision") != "inventory-validated" or
        type(inventory.get("admission_clear")) is not bool or
        not isinstance(inventory.get("active_refs"), list)):
        raise ValueError("complete authenticated protected-ref inventory required")
    active_prs: list[int] = []
    active_branches: set[str] = set()
    for pr in prs:
        if not isinstance(pr, dict) or pr.get("state") != "open":
            raise ValueError("unexpected PR in open-PR snapshot")
        head = pr.get("head")
        if not isinstance(head, dict) or not isinstance(head.get("ref"), str):
            raise ValueError("PR missing head ref")
        branch = head["ref"]
        label_names = names(pr)
        if (branch.startswith("hamster/staged/") or
            branch.startswith(ADMITTED_PREFIX) or ACTIVE_LABEL in label_names):
            number = pr.get("number")
            if type(number) is not int or number < 1:
                raise ValueError("invalid active PR number")
            active_prs.append(number)
            active_branches.add(branch)

    candidates = []
    admitted_issues: list[int] = []
    seen_branches: set[str] = set()
    for issue in issues:
        if not isinstance(issue, dict) or issue.get("state") != "open":
            raise ValueError("unexpected issue in open-issue snapshot")
        if not is_atc_candidate_issue(issue):
            continue
        labels = names(issue)
        if not ({STAGED_LABEL, ADMITTING_LABEL, ACTIVE_LABEL} & labels):
            # Only a genuine trusted-stage bot issue can get here without a
            # lifecycle label. An untrusted title/body lookalike was ignored.
            raise ValueError("ATC candidate lost all lifecycle labels")
        if "pull_request" in issue:
            # PRs also appear in the GitHub Issues API. Admitted PRs are
            # deliberately labelled and already counted from the PR listing.
            if STAGED_LABEL in labels or ADMITTING_LABEL in labels:
                raise ValueError("a PR cannot be a staged or admitting candidate issue")
            continue
        if issue.get("user", {}).get("login") != TRUSTED_CREATOR:
            raise ValueError("ATC candidate not created by trusted stage bot")
        number = issue.get("number")
        if type(number) is not int or number < 1:
            raise ValueError("invalid candidate issue number")
        if len({STAGED_LABEL, ADMITTING_LABEL, ACTIVE_LABEL} & labels) != 1:
            raise ValueError("ambiguous candidate state labels")
        record = machine_record(issue)
        branch = record["branch"]
        if branch in seen_branches:
            raise ValueError("duplicate staged branch records")
        seen_branches.add(branch)
        if issue.get("title") != record["title"]:
            raise ValueError("candidate title mismatch")
        lane_labels = {label for label in labels if label.startswith("lane: ")}
        if lane_labels != {"lane: " + record["lane"]}:
            raise ValueError("candidate lane labels inconsistent")
        if ACTIVE_LABEL in labels or ADMITTING_LABEL in labels:
            admitted_issues.append(number)
            continue
        created = issue.get("created_at")
        if not isinstance(created, str):
            raise ValueError("candidate missing enqueue timestamp")
        at = dt.datetime.fromisoformat(created.replace("Z", "+00:00"))
        if at.tzinfo is None:
            raise ValueError("candidate has naive enqueue timestamp")
        candidates.append((at.astimezone(dt.timezone.utc), number, record))

    # An admitting/admitted issue may be awaiting recovery. Fail closed
    # rather than declaring the slot free simply because the PR disappeared.
    extra = {}
    if (overflow_read is not None and len(candidates) == 1
            and len(active_prs) == len(admitted_issues) == len(inventory["active_refs"]) == 1):
        import subprocess
        import mhb_atc_overflow as overflow
        _, number, other = candidates[0]
        if other["branch"].split("/")[3].startswith("r18-"):
            a = next(i for i in issues if i["number"] == admitted_issues[0])
            b = next(i for i in issues if i["number"] == number)
            primary = next(i for i in prs if i["number"] == active_prs[0])
            if (inventory["active_refs"][0]["issue"] == a["number"]
                    and ACTIVE_LABEL in names(a) and all(i["user"].get("id") == 41898282 for i in (a, b))):
                try:
                    extra["overflow"] = overflow.check(machine_record(a), primary, other, number,
                                                        inventory, overflow_read, now or overflow.clock)
                except (ValueError, KeyError, TypeError, OSError, AttributeError,
                        IndexError, subprocess.SubprocessError):
                    return {"decision": "hold", "reason": "overflow evidence failed validation"}
    if not extra and (active_prs or admitted_issues or inventory['active_refs']):
        return {"decision": "hold", "reason": "active or unreconciled admissions",
                "open_staged_prs": sorted(active_prs),
                "unreconciled_issue_ids": sorted(admitted_issues),
                "protected_active_refs": inventory["active_refs"]}
    # An overflow candidate can never silently take the ordinary path.
    if not extra and candidates:
        candidates = [c for c in candidates if not c[2]["branch"].split("/")[3].startswith("r18-")]
        if not candidates:
            return {"decision": "hold", "reason": "unmatched overflow requires reconciliation"}
    if not candidates:
        return {"decision": "hold", "reason": "no staged candidates"}
    _, number, record = min(candidates, key=lambda v: (v[0], v[1]))
    return {"decision": "would-admit", "candidate_issue": number,
            "lane": record["lane"], "branch": record["branch"],
            "head_sha": record["head_sha"], "capacity": 2 if extra else 1, **extra,
            "summary": record.get("summary"),
            "warning": "revalidate branch head and PR state before writing; no merge authority"}


def main() -> int:
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--issues", required=True, help="JSON array of all open issues")
    p.add_argument("--prs", help="JSON array of all open PRs")
    p.add_argument("--inventory",
                   help="complete checked protected-ref issue/PR inventory")
    p.add_argument("--filter-candidates", action="store_true",
                   help="print trusted controller issue subset for reconciliation")
    p.add_argument("--history-branch", help="find previous registrations of one staged branch")
    args = p.parse_args()
    with open(args.issues, encoding="utf-8") as f:
        issues = json.load(f)
    if args.history_branch:
        matches = branch_history(issues).get(args.history_branch, [])
        print(json.dumps([{"number": row["number"], "state": row["state"]}
                          for row in matches if "pull_request" not in row]))
        return 0
    if args.filter_candidates:
        if args.prs or args.inventory:
            raise ValueError("candidate filtering cannot accept admission inputs")
        print(json.dumps(filter_reconciliation_issues(issues), sort_keys=True))
        return 0
    if not args.prs or not args.inventory:
        raise ValueError("admission requires PR and protected-ref inventories")
    with open(args.prs, encoding="utf-8") as f:
        prs = json.load(f)
    with open(args.inventory, encoding="utf-8") as f:
        inventory = json.load(f)
    import mhb_atc_overflow
    print(json.dumps(plan(issues, prs, inventory, overflow_read=mhb_atc_overflow.read), sort_keys=True))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, TypeError, AttributeError, KeyError) as exc:
        print(f"MHB-ATC admission denied: {exc}", file=sys.stderr)
        sys.exit(2)
