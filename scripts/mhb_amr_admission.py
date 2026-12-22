"""Pure admission binding shared by the trusted-main bridge and AMR.

The caller supplies fresh authenticated GitHub observations. This parser is
not an authorization issuer and does not infer a candidate from CI success.
"""
import hashlib
import json
import re

REPO = "abiggerhammer/phil"
REPO_ID = 1341890518
PUBLISHER_APP = 5782193
PUBLISHER_ACTOR = 357316289
WORKER_APP = 5836223
WORKER_ACTOR = 358829247
OWNER_ACTOR = 105089
MERGER_APP = 6330108
MERGER_ACTOR = 371947286
LANE = r"[a-z0-9][a-z0-9-]{0,39}"
SHA = r"[0-9a-f]{40}"
CANDIDATE = r"[a-z0-9][a-z0-9-]{0,63}"
ADMITTED = re.compile(r"hamster/admitted/atc-([1-9][0-9]{0,18})-("+LANE+r")-("+SHA+r")\Z")

def require(ok, code):
    if not ok:
        raise ValueError(code)

def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()

def admission_body(issue, lane, staged, admitted, head):
    return "\n".join([
        "MHB-ATC admitted immutable exact-head candidate; this PR is **not** merge clearance.",
        "", f"- Candidate issue: #{issue}", f"- Lane: {lane}",
        f"- Staged branch: {staged}", f"- Admitted branch: {admitted}",
        f"- Exact registered head: {head}", f"- Base repository: {REPO}",
        "- Base branch: main", "- Publisher: dedicated MHB-ATC GitHub App",
        "", "Required CI checks and independent merge clearance remain mandatory.", "",
    ])

def parse_source(source, lane, head):
    m = ADMITTED.fullmatch(source.removeprefix("refs/heads/")) if isinstance(source, str) else None
    return int(m[1]) if m and m[2] == lane and m[3] == head else None

def legacy_match(rows, number, lane, head, source):
    return [row for row in rows if tuple(row[:4]) == (number, lane, head, source)]

def binding(pr, lane, head, legacy=(), *, closed=False):
    """The full REST PR object, not a workflow payload or user assertion."""
    try:
        require(re.fullmatch(LANE, lane) and re.fullmatch(SHA, head), "ATC_REQUEST_SHAPE")
        require(all(type(pr[k]) is int and pr[k] > 0 for k in ("number","id")), "ATC_PR_ID")
        require(isinstance(pr["node_id"], str) and pr["node_id"].startswith("PR_"), "ATC_PR_NODE")
        require(pr["state"] == ("closed" if closed else "open"), "ATC_PR_STATE")
        if not closed:
            require(pr["merged"] is False and pr["draft"] is False and pr["auto_merge"] is None, "ATC_PR_NOT_READY")
        require(pr["head"]["sha"] == head and pr["base"]["ref"] == "main", "ATC_HEAD_BASE")
        for side in ("head", "base"):
            require(pr[side]["repo"]["id"] == REPO_ID and pr[side]["repo"]["full_name"] == REPO, "ATC_REPO")
        raw_labels = [x["name"] for x in pr["labels"]]
        require(len(raw_labels) == len(set(raw_labels)) and [x for x in raw_labels if x.startswith("lane:")] == ["lane: "+lane], "ATC_LANE_LABEL")
        source = "refs/heads/"+pr["head"]["ref"]
        legacy_rows = legacy_match(legacy, pr["number"], lane, head, source)
        author = pr["user"]
        if legacy_rows:
            require(not closed and len(legacy_rows) == 1 and legacy_rows[0][4] == pr["id"], "ATC_LEGACY_ID")
            require(author["id"] == OWNER_ACTOR and author["login"] == "abiggerhammer" and author["type"] == "User" and pr.get("performed_via_github_app") is None, "ATC_LEGACY_CREATOR")
            record = {"kind":"owner-exact-legacy","issue":None,"staged":None,"creator":OWNER_ACTOR}
        else:
            issue = parse_source(source, lane, head)
            require(issue is not None, "ATC_ADMITTED_SOURCE")
            require(author["id"] == PUBLISHER_ACTOR and author["login"] == "phil-atc-publisher[bot]" and author["type"] == "Bot", "ATC_PUBLISHER_CREATOR")
            via = pr.get("performed_via_github_app")
            require(via is None or via["id"] == PUBLISHER_APP, "ATC_PUBLISHER_APP")
            require("atc: admitted" in raw_labels and not ({"atc: staged","atc: admitting"} & set(raw_labels)), "ATC_ADMISSION_LABEL")
            require(pr["title"] == f"MHB-ATC immutable admission: {lane} / {issue}", "ATC_ADMISSION_TITLE")
            body = pr["body"].rstrip("\n")
            m = re.search(r"(?m)^- Staged branch: (hamster/staged/"+re.escape(lane)+r"/"+CANDIDATE+r")$", body)
            require(m is not None, "ATC_STAGED_SOURCE")
            staged = m[1]
            require(body == admission_body(issue,lane,staged,pr["head"]["ref"],head).rstrip("\n"), "ATC_ADMISSION_BODY")
            record = {"kind":"atc-admitted","issue":issue,"staged":"refs/heads/"+staged,"creator":PUBLISHER_ACTOR}
        record.update(repo=REPO_ID,number=pr["number"],pr_id=pr["id"],node=pr["node_id"],source=source,lane=lane,head=head)
        return record
    except (KeyError, TypeError, AttributeError, IndexError):
        raise ValueError("ATC_PR_SHAPE") from None

def pin(record):
    return hashlib.sha256(canonical(record)).hexdigest()
