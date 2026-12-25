#!/usr/bin/env python3
"""Render candidate issues on trusted main without executing staged code."""
from __future__ import annotations

import argparse
import json
import re
import sys

from mhb_amr_admission import DETAILS, introduction, plain_text

SHA = re.compile(r"[0-9a-f]{40}\Z")
LANE = re.compile(r"[a-z][a-z0-9-]*\Z")
SEGMENT = re.compile(r"[a-zA-Z0-9][a-zA-Z0-9._-]*\Z")
PREFIX = "hamster/staged/"
MARKER = "<!-- MHB-ATC-STAGED-V1 -->"
SUMMARY_MARKER = "<!-- MHB-ATC-STAGED-V2 -->"


def has_marker(body) -> bool:
    return isinstance(body, str) and body.startswith((MARKER + "\n", SUMMARY_MARKER + "\n"))


def commit_summary(message: str, paths: list[str]) -> dict:
    """Use the verified head's subject and first paragraph. Prose is optional."""
    lines = message[:8192].splitlines()
    subject = lines[0].strip() if lines else ""
    # Keep the action in a conventional "test(parser): Reject ..." subject.
    subject = re.sub(r"^[A-Za-z0-9._-]+(?:\([A-Za-z0-9._-]+\))?!?: +", "", subject)
    # Keep useful file names even for subject-only commits. Never interpolate
    # arbitrary paths into Markdown, including in the fallback.
    safe = [p for p in paths if plain_text(p, 100)]
    focus = next((p for p in safe if p.endswith((".v", ".hs"))), safe[0] if safe else "")
    if not plain_text(subject, 100):
        subject = "Update " + focus if focus and len(focus) <= 93 else "Update Phil sources"
    issue_title = subject
    related = None
    prose = []
    for line in lines[1:]:
        line = line.strip()
        if line.startswith("Issue-title: "):
            title = line.removeprefix("Issue-title: ")
            if plain_text(title, 100):
                issue_title = title
        elif match := re.fullmatch(r"Refs: #([1-9][0-9]{0,9})", line):
            related = int(match[1])
        else:
            prose.append(line)
    paragraph = " ".join("\n".join(prose).strip().split("\n\n", 1)[0].split())
    if not plain_text(paragraph, 600):
        if safe:
            extra = len(paths) - len(safe[:3])
            paragraph = "This change touches " + ", ".join(safe[:3])
            if extra:
                paragraph += f" and {extra} other file" + ("s" if extra != 1 else "")
            paragraph += "."
        else:
            paragraph = subject.rstrip(".") + "."
    return {"title": subject, "issue_title": issue_title,
            "description": paragraph, "related": related}


def parse_intent(branch: str, head_sha: str, live_sha: str, *, summary=None) -> dict:
    """Reject malformed/mismatched identities before producing an issue record."""
    if not isinstance(branch, str) or not branch.startswith(PREFIX) or len(branch) > 240:
        raise ValueError("branch must be within hamster/staged/")
    parts = branch.removeprefix(PREFIX).split("/")
    if len(parts) < 2 or len(parts) > 10:
        raise ValueError("branch must identify a lane and one or more name segments")
    if not LANE.fullmatch(parts[0]):
        raise ValueError("invalid lane identifier")
    if any(not SEGMENT.fullmatch(p) or p in (".", "..")
           or p.endswith(".lock") for p in parts[1:]):
        raise ValueError("invalid or unsafe branch path segment")
    if not (isinstance(head_sha, str) and isinstance(live_sha, str)
            and SHA.fullmatch(head_sha) and SHA.fullmatch(live_sha)):
        raise ValueError("invalid exact SHA")
    if head_sha != live_sha:
        raise ValueError("stale candidate head: requested revision is not live")
    lane = parts[0]
    title = "ATC candidate: " + branch
    machine = {
        "version": 1,
        "lane": lane,
        "branch": branch,
        "head_sha": head_sha,
    }
    if summary is not None:
        intro = introduction(summary)
        machine.update(version=2, summary=summary)
        body = (f"{SUMMARY_MARKER}\n{intro}\n\n{DETAILS}\n\n"
                "~~~json\n" + json.dumps(machine, sort_keys=True, indent=2)
                + "\n~~~\n\n</details>\n")
        return {"title": summary["issue_title"], "body": body, "lane": lane,
                "branch": branch, "head_sha": head_sha, "summary": summary}
    body = (
        f"{MARKER}\n"
        "This is a **staged candidate**, not an admitted PR or merge approval.\n"
        "The issue creation time is the durable enqueue time; updates keep it.\n"
        "The branch SHA must be checked again immediately before admission.\n\n"
        "Machine record (do not edit without the ATC controller):\n"
        + "~~~json\n" + json.dumps(machine, sort_keys=True, indent=2) + "\n~~~\n"
    )
    return {"title": title, "body": body, "lane": lane,
            "branch": branch, "head_sha": head_sha}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--branch", required=True)
    parser.add_argument("--head-sha", required=True)
    parser.add_argument("--live-sha", required=True)
    parser.add_argument("--commit-json", help="GitHub REST commit at the verified head")
    args = parser.parse_args()
    summary = None
    if args.commit_json:
        with open(args.commit_json, encoding="utf-8") as f:
            commit = json.load(f)
        if commit["sha"] != args.head_sha:
            raise ValueError("commit message does not belong to staged head")
        summary = commit_summary(commit["commit"]["message"],
                                 [row["filename"] for row in commit.get("files", [])])
    print(json.dumps(parse_intent(args.branch, args.head_sha, args.live_sha,
                                  summary=summary), sort_keys=True))
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except ValueError as exc:
        print(f"MHB-ATC staging denied: {exc}", file=sys.stderr)
        sys.exit(2)
