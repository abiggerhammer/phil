"""Verify short-lived native stop reports on trusted main. No provider writes."""
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import time

# DER SubjectPublicKeyInfo. Enroll on trusted main only. No candidate key lookup.
PUBLIC = "MCowBQYDK2VwAyEAtVIxPJTvI5XX30Qgne7kgY74o/48Wfb4IvOiVdzyESE="
REPO = "abiggerhammer/phil"
DOMAIN = "phil.atc.r18/1341890518/main/"
LANES = ("p8-representation", "rocq-refinement", "impl-audit")
TTL = 10800
MARK = "Phil-R18: "
OID = re.compile("[0-9a-f]{40}")


def need(condition, reason):
    if not condition:
        raise ValueError(reason)


def wire(data):
    return json.dumps(data, sort_keys=True, separators=(",", ":"), allow_nan=False).encode("ascii")


def encode(raw):
    return base64.urlsafe_b64encode(raw).decode().rstrip("=")


def decode(s):
    need(re.fullmatch("[a-zA-Z0-9_-]+", s), "encoding")
    raw = base64.urlsafe_b64decode(s + "=" * (-len(s) % 4))
    need(encode(raw) == s, "noncanonical")
    return raw


def verify(token, purpose, now):
    need(type(token) is str and 0 < len(token) <= 1800, "report size")
    data, sig = map(decode, token.split("."))
    key = base64.b64decode(PUBLIC, validate=True)
    need(len(sig) == 64 and len(key) == 44 and
         key[:12] == bytes.fromhex("302a300506032b6570032100"), "report identity")
    with tempfile.TemporaryDirectory() as tmp:
        for name, val in (("msg", data), ("sig", sig), ("pub", key)):
            Path(tmp, name).write_bytes(val)
        result = subprocess.run(["/usr/bin/openssl", "pkeyutl", "-verify", "-rawin",
                                 "-pubin", "-keyform", "DER", "-inkey", "pub",
                                 "-in", "msg", "-sigfile", "sig"], cwd=tmp, timeout=5,
                                env={"PATH": "/usr/bin:/bin"}, capture_output=True)
        need(result.returncode == 0, "unverified report")
    doc = json.loads(data)
    need(type(doc) is dict and data == wire(doc) and doc["domain"] == DOMAIN + purpose
         and type(doc["at"]) is int and 0 <= now - doc["at"] < TTL, "stale or foreign")
    return doc


def ticket(token, now):
    d = verify(token, "stop", now)
    need(set(d) == {"domain", "at", "pr", "head", "lane", "next", "kind"}
         and type(d["pr"]) is int and 2138 < d["pr"] < 10**10
         and OID.fullmatch(d["head"]) and d["lane"] in LANES
         and d["next"] in LANES and d["next"] != d["lane"]
         and d["kind"] in ("REFUSAL", "INFRA", "GREEN"), "stop shape")
    return d


def read(endpoint):
    need(os.environ.get("GH_REPO") == REPO and os.environ.get("MODE") == "admit-one"
         and os.environ.get("IMMUTABLE_ENABLED") == "true", "controller disabled")
    env = {"PATH": os.environ["PATH"], "GH_TOKEN": os.environ["GH_TOKEN"],
           "GH_PROMPT_DISABLED": "1", "HOME": os.environ["HOME"]}
    raw = subprocess.check_output(["gh", "api", "repos/" + REPO + "/" + endpoint],
                                  timeout=25, env=env)
    need(len(raw) < 16 * 1024 * 1024, "read bound")
    return json.loads(raw)


def paths(get, base, head):
    # The REST comparison can truncate at 300 files. Refuse even exactly 300.
    diff = get(f"compare/{base}...{head}")
    files = diff["files"]
    need(diff["base_commit"]["sha"] == diff["merge_base_commit"]["sha"] == base
         and diff["status"] == "ahead" and diff["behind_by"] == 0
         and type(files) is list and 0 < len(files) < 300
         and 0 < diff["total_commits"] == len(diff["commits"]) <= 100
         and diff["commits"][-1]["sha"] == head, "comparison")
    names = set()
    for f in files:
        status = f["status"]
        need(status in ("added", "removed", "modified", "renamed"), "change type")
        for path in [f["filename"]] + ([f["previous_filename"]] if status == "renamed" else []):
            need(path and path.isascii() and path.isprintable() and "\\" not in path
                 and not {"", ".", ".."}.intersection(path.split("/")), "path")
            names.add(path.casefold())
    return names


def check(primary, pr, secondary, number, inventory, get, now):
    """Only one overflow per primary, even when the overflow was closed unmerged."""
    active, history = inventory["active_refs"], inventory["closed_history"]
    lane, head, n = primary["lane"], primary["head_sha"], pr["number"]
    other, sha = secondary["lane"], secondary["head_sha"]
    ref = active[0]
    need(len(active) == 1 and inventory["admission_clear"] is False
         and inventory["total_refs"] == len(history) + 1
         and all(type(x["pr"]) is int and 0 < x["pr"] < n for x in history)
         and ref["pr"] == n < number and ref["pr_state"] == pr["state"] == "open"
         and ref["ref"] == pr["head"]["ref"] == f"hamster/admitted/atc-{ref['issue']}-{lane}-{head}"
         and pr["head"]["sha"] == head and pr["base"]["ref"] == "main"
         and not primary["branch"].split("/")[3].startswith("r18-")
         and {z["name"] for z in pr["labels"] if z["name"].startswith("lane:")} == {"lane: " + lane}
         and pr["draft"] is False and pr["user"]["id"] == 357316289
         and {z["name"] for z in pr["labels"]} >= {"atc: admitted", "lane: " + lane}
         and lane in LANES and other in LANES and lane != other
         and len(secondary["branch"].split("/")[-1]) <= 64
         and re.fullmatch(f"hamster/staged/{other}/r18-{n}-[a-z0-9][a-z0-9-]*", secondary["branch"])
         and head != sha, "primary or capacity")
    commit = get("git/commits/" + sha)
    lines = commit["message"].rstrip("\n").splitlines()
    need(commit["sha"] == sha and len(lines) >= 3 and not lines[-2]
         and lines[-1].startswith(MARK) and sum(x.startswith(MARK) for x in lines) == 1,
         "missing unique final trailer")
    token = lines[-1][len(MARK):]
    d = ticket(token, now())
    need((d["pr"], d["lane"], d["head"], d["next"]) == (n, lane, head, other),
         "wrong stop")
    base = get("git/ref/heads/main")["object"]["sha"]
    need(OID.fullmatch(base) and base == pr["base"]["sha"], "base moved")
    left, right = paths(get, base, head), paths(get, base, sha)
    need(not any(a == b or a.startswith(b + "/") or b.startswith(a + "/")
                 for a in left for b in right), "overlap")
    need(get("git/ref/heads/main")["object"]["sha"] == base
         and 0 <= now() - d["at"] < TTL - 120, "expiry or drift")
    return dict(primary=n, original_head=head, base=base, expires=d["at"] + TTL,
                report=hashlib.sha256(token.encode()).hexdigest())


def clock():
    return int(time.time())
