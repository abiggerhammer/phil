#!/usr/bin/env python3
"""G2 source-only guard: no PR candidate execution with release secrets or Actions-write.

A deliberately restrictive audit of the current workflow inventory, NOT a
GitHub settings/permissions attestation or a simulation of Actions execution.
No credential, live PR, release or App token is used by these tests.
"""
from __future__ import annotations

import copy
from hashlib import sha256
import json
from pathlib import Path
import re
import shutil
import tempfile
import unittest

import yaml

from test_mhb_atc_staged_push_ci import StrictWorkflowLoader, parse_workflow_events

ROOT = Path(__file__).resolve().parents[1]
WORKFLOWS = ROOT / ".github" / "workflows"

INT011_DARWIN = "phase1-int011-darwin-distribution-release.yml"
INT011_GITHUB = "phase1-int011-github-release.yml"
STEVE = "phase1-steve-github-release.yml"
RELEASES = {INT011_DARWIN, INT011_GITHUB, STEVE}
INT011_ORIGINAL = {
    INT011_DARWIN: "a9936e8b6271a2ded09fa3ea37cb5167abc865e435b7c749a8d1d1743eb08424",
    INT011_GITHUB: "cbba3b397dce60edc36b2df5dfdf3f70cbbd6d16906ed3a7501aea2d7d568be3",
}
INT011_NAMESPACES = {
    INT011_DARWIN: "int011-darwin-hold-validation",
    INT011_GITHUB: "int011-github-hold-validation",
}
LEGACY_CONCURRENCY = {
    "group": "${{ github.workflow }}-${{ github.event.pull_request.number || github.ref }}",
    "cancel-in-progress": "true",
}
INT007 = {
    "phase1-int007-runtime-build-discovery.yml",
    "phase1-int007-assurance-input-discovery.yml",
    "phase1-int007-complete-freeze-discovery.yml",
    "phase1-int007-ping-verification-discovery.yml",
    "phase1-int007-verification-discovery-macos.yml",
    "phase1-int007-assurance-closure-discovery.yml",
    "phase1-int-007-handoff-manifest.yml",
}
SIGNING_JOBS = {"darwin-build-submit", "darwin-poll-assess"}
TRUSTED_SIGNING_IF = (
    "github.ref == 'refs/heads/main' && "
    "(github.event_name == 'push' || "
    "(github.event_name == 'workflow_dispatch' && github.actor == 'abiggerhammer'))"
)
PUBLISH_IF = "github.event_name == 'push' && github.ref == 'refs/heads/main'"


def deny(condition, why):
    if not condition:
        raise ValueError(why)


def normalize_expr(value):
    deny(isinstance(value, str), "missing or nonliteral trust condition")
    return " ".join(value.split())


def write_scopes(perms):
    if perms is None or perms == "read-all":
        return set()
    deny(isinstance(perms, dict), "unknown permissions form in PR workflow")
    return {key for key, val in perms.items() if val == "write"}


def check_reconcile(path, doc, events, jobs):
    if path.name != "mhb-atc-reconcile.yml":
        return False
    deny(isinstance(events.get("pull_request"), dict) and
         events["pull_request"].get("types") == ["closed"],
         "reconciler must only react to a closed PR")
    deny(write_scopes(doc.get("permissions")) == {"issues", "pull-requests"},
         "reconciler permissions changed")
    deny(set(jobs) == {"reconcile"}, "unexpected privileged reconciler job")
    job = jobs["reconcile"]
    guard = normalize_expr(job.get("if"))
    deny("github.event_name != 'pull_request'" in guard and
         "startsWith(github.event.pull_request.head.ref, 'hamster/admitted/')" in guard and
         "github.event.pull_request.head.repo.full_name == github.repository" in guard,
         "reconciler must select exact admitted head")
    checkout = [
        x for x in job.get("steps", [])
        if isinstance(x, dict) and str(x.get("uses", "")).startswith("actions/checkout@")
    ]
    deny(len(checkout) == 1 and
         checkout[0].get("with") == {"ref": "main", "persist-credentials": "false"},
         "reconciler must execute only trusted main without cached credentials")
    return True


def check_int011_hold(name, doc, events):
    """Check the exact HOLD overlay, then recover the pinned YAML semantics."""
    deny(set(events) == {"pull_request", "push"}, f"{name}: extra or missing events")
    group = INT011_NAMESPACES[name] + (
        "-${{ github.event_name == 'pull_request' && "
        "format('pr-{0}', github.event.pull_request.number) || "
        "format('run-{0}-{1}', github.run_id, github.run_attempt) }}"
    )
    deny(doc.get("concurrency") == {
        "group": group, "cancel-in-progress": "${{ github.event_name == 'pull_request' }}",
    }, f"{name}: validation concurrency changed")
    original = copy.deepcopy(doc)
    original["concurrency"] = LEGACY_CONCURRENCY
    jobs = original.get("jobs")
    expected = set(SIGNING_JOBS)
    if name == INT011_GITHUB:
        expected |= {"linux-package", "release-bundle", "publish"}
    deny(isinstance(jobs, dict) and set(jobs) == expected and
         all(isinstance(j, dict) for j in jobs.values()), f"{name}: job inventory changed")
    for job in SIGNING_JOBS:
        value = jobs[job].get("if")
        deny(normalize_expr(value) == "false && " + TRUSTED_SIGNING_IF,
             f"{name}: {job} missing exact HOLD and retained trust predicate")
        jobs[job]["if"] = value.removeprefix("false && ")
    if name == INT011_GITHUB:
        original["on"]["workflow_dispatch"] = ""
        deny(jobs["release-bundle"].pop("if", None) == "${{ false }}",
             f"{name}: bundle missing own HOLD")
        deny(jobs["publish"].get("if") == "false && " + PUBLISH_IF,
             f"{name}: publisher missing exact HOLD and retained trust predicate")
        jobs["publish"]["if"] = PUBLISH_IF
    # The digest pins every other parsed field (including multiline shell bodies),
    # not just the presence of keywords or an allowlist of potentially new jobs.
    raw = json.dumps(original, sort_keys=True, separators=(",", ":")).encode()
    deny(sha256(raw).hexdigest() == INT011_ORIGINAL[name],
         f"{name}: non-HOLD workflow semantics changed")


def check_pr_privileges(path: Path) -> None:
    try:
        doc = yaml.load(path.read_text(encoding="utf-8"), Loader=StrictWorkflowLoader)
    except yaml.YAMLError as exc:
        raise ValueError(f"{path.name}: malformed workflow YAML") from exc
    deny(isinstance(doc, dict), f"{path.name}: missing workflow mapping")
    events = parse_workflow_events(path.read_text(encoding="utf-8"))
    if path.name in INT011_ORIGINAL:
        check_int011_hold(path.name, doc, events)
    if "pull_request" not in events:
        return
    jobs = doc.get("jobs")
    deny(isinstance(jobs, dict) and jobs, f"{path.name}: malformed jobs")
    root_writes = write_scopes(doc.get("permissions"))
    is_reconcile = check_reconcile(path, doc, events, jobs)
    if not is_reconcile:
        deny(not root_writes,
             f"{path.name}: candidate PR workflows cannot have root write permissions")

    root_env = json.dumps(doc.get("env", {}))
    deny("secrets." not in root_env and "secrets[" not in root_env,
         f"{path.name}: no PR-wide secret environment")

    for jobname, job in jobs.items():
        deny(isinstance(job, dict), f"{path.name}: malformed job {jobname}")
        writes = write_scopes(job.get("permissions"))
        is_publish = path.name in RELEASES and jobname == "publish"
        hold_prefix = "false && " if path.name in INT011_ORIGINAL else ""
        if is_publish:
            deny(writes == {"contents"} and
                 normalize_expr(job.get("if")) == hold_prefix + PUBLISH_IF,
                 f"{path.name}: publishing must require push on trusted main")
        else:
            deny(not writes,
                 f"{path.name}: job {jobname} grants write to candidate PR code")

        env = job.get("environment")
        is_signer = path.name in RELEASES and jobname in SIGNING_JOBS
        if is_signer:
            deny(env == "macos-release" and
                 normalize_expr(job.get("if")) == hold_prefix + TRUSTED_SIGNING_IF,
                 f"{path.name}: signer must be skipped on all PR events")
        else:
            deny(not env,
                 f"{path.name}: unreviewed PR job environment {jobname}")

        secret_refs = re.findall(r"secrets(?:\.|\[)([A-Za-z0-9_]+)", json.dumps(job))
        if secret_refs:
            if is_signer:
                deny(all(name.startswith("APPLE_") for name in secret_refs),
                     f"{path.name}: unreviewed signing secret")
            elif is_publish or (path.name == "fsem-claim-guard.yml" and
                                jobname == "exact-claim-before-pr"):
                deny(set(secret_refs) == {"GITHUB_TOKEN"},
                     f"{path.name}: unexpected token or signing secret")
            else:
                raise ValueError(f"{path.name}: unreviewed PR job secret {jobname}")


def audit_pr_workflow_inventory(root: Path) -> int:
    paths = sorted(root.glob("*.yml")) + sorted(root.glob("*.yaml"))
    deny(len(paths) >= 500, "workflow inventory is incomplete")
    deny(set(INT011_ORIGINAL) <= {path.name for path in paths}, "missing INT-011 validation workflow")
    for path in paths:
        check_pr_privileges(path)
    return len(paths)


class PrivilegedPrIsolationTests(unittest.TestCase):
    def test_all_workflows_keep_pr_privileged_code_separate(self):
        self.assertGreater(audit_pr_workflow_inventory(WORKFLOWS), 500)

    def test_int007_pr_jobs_use_native_concurrency_not_actions_write(self):
        for name in sorted(INT007):
            with self.subTest(workflow=name):
                doc = yaml.load((WORKFLOWS / name).read_text(), Loader=StrictWorkflowLoader)
                self.assertEqual(doc.get("permissions"), {"contents": "read"})
                self.assertEqual(doc["concurrency"]["cancel-in-progress"], "true")
                self.assertNotIn("cancelWorkflowRun",
                                 (WORKFLOWS / name).read_text())
                self.assertIn("pull_request", parse_workflow_events(
                    (WORKFLOWS / name).read_text()))

    def test_release_signing_requires_trusted_main_event(self):
        # INT-011 has its own exact overlay check in the inventory audit.
        source = (WORKFLOWS / STEVE).read_text(encoding="utf-8")
        doc = yaml.load(source, Loader=StrictWorkflowLoader)
        self.assertEqual(doc["permissions"], {"contents": "read"})
        self.assertIn("pull_request", parse_workflow_events(source))
        jobs = doc["jobs"]
        for signed in SIGNING_JOBS:
            self.assertEqual(jobs[signed]["environment"], "macos-release")
            self.assertEqual(normalize_expr(jobs[signed]["if"]), TRUSTED_SIGNING_IF)
        self.assertEqual(jobs["darwin-poll-assess"]["needs"], ["darwin-build-submit"])
        self.assertEqual(normalize_expr(jobs["publish"]["if"]), PUBLISH_IF)
        self.assertEqual(jobs["publish"]["permissions"], {"contents": "write"})
        # Linux packaging remains runnable with read-only PR code.
        self.assertNotIn("if", jobs["linux-package"])
        self.assertNotIn("environment", jobs["linux-package"])

    def test_int011_ordinary_validation_admission(self):
        docs = {}
        for name in sorted(INT011_ORIGINAL):
            path = WORKFLOWS / name
            source = path.read_text(encoding="utf-8")
            doc = yaml.load(source, Loader=StrictWorkflowLoader)
            events = parse_workflow_events(source)
            check_int011_hold(name, doc, events)
            docs[name] = (doc, events)
            self.assertIn(f".github/workflows/{name}", events["pull_request"]["paths"])
            self.assertIn(f".github/workflows/{name}", events["push"]["paths"])
            self.assertEqual(events["push"]["branches"], ["main"])
        for event, ref, actor, expected in (
            ("pull_request", "refs/pull/42/merge", "contributor", (1, 6)),
            ("push", "refs/heads/main", "abiggerhammer", (1, 6)),
            ("workflow_dispatch", "refs/heads/main", "abiggerhammer", (0, 0)),
            ("workflow_dispatch", "refs/heads/main", "contributor", (0, 0)),
            ("workflow_dispatch", "refs/heads/topic", "abiggerhammer", (0, 0)),
            ("push", "refs/heads/topic", "abiggerhammer", (0, 0)),
            ("push", "refs/tags/phil-v0.1.0-phase1", "abiggerhammer", (0, 0)),
            ("workflow_call", "refs/heads/main", "abiggerhammer", (0, 0)),
            ("pull_request_target", "refs/heads/main", "contributor", (0, 0)),
            ("workflow_run", "refs/heads/main", "abiggerhammer", (0, 0)),
        ):
            with self.subTest(event=event, ref=ref, actor=actor):
                eligible = held = 0
                for doc, events in docs.values():
                    if event not in events or (event == "push" and ref != "refs/heads/main"):
                        continue
                    for job in doc["jobs"].values():
                        guard = job.get("if")
                        if guard is None:
                            eligible += 1
                        else:
                            self.assertTrue(guard == "${{ false }}" or guard.startswith("false && "))
                            held += 1
                self.assertEqual((eligible, held), expected)
        full = docs[INT011_GITHUB][0]
        linux = full["jobs"]["linux-package"]
        self.assertEqual(full["permissions"], {"contents": "read"})
        self.assertFalse({"if", "needs", "environment", "permissions", "continue-on-error"} & linux.keys())
        self.assertNotIn("secrets", json.dumps(linux))
        for step in linux["steps"]:
            self.assertNotIn("continue-on-error", step)
        commands = "\n".join(step.get("run", "") for step in linux["steps"])
        for required in ("set -euo pipefail", "build-phil-phase1-package.sh", "sha256sum -c", "tar -xzf", "./smoke-test.sh"):
            self.assertIn(required, commands)

    def test_int011_hold_and_preserved_safeguard_mutations(self):
        with tempfile.TemporaryDirectory() as td:
            for name in sorted(INT011_ORIGINAL):
                original = (WORKFLOWS / name).read_text(encoding="utf-8")
                path = Path(td) / name
                path.write_text(original, encoding="utf-8")
                check_pr_privileges(path)
                doc = yaml.load(original, Loader=StrictWorkflowLoader)
                # A fixture round-trip must pass before changing any one control.
                path.write_text(yaml.safe_dump(doc, sort_keys=False), encoding="utf-8")
                check_pr_privileges(path)
                mutations = []
                for job, spec in doc["jobs"].items():
                    if "if" in spec:
                        for guard in (None, "${{ always() }}", "${{ inputs.release }}"):
                            changed = copy.deepcopy(doc)
                            if guard is None:
                                changed["jobs"][job].pop("if")
                            else:
                                changed["jobs"][job]["if"] = guard
                            mutations.append((f"{job}: {guard}", changed))
                for event, config in (
                    ("workflow_dispatch", {"inputs": {"release": {"type": "boolean"}}}),
                    ("workflow_call", {}), ("workflow_run", {}),
                    ("pull_request_target", {}), ("repository_dispatch", {}),
                ):
                    changed = copy.deepcopy(doc)
                    changed["on"][event] = config
                    mutations.append((event, changed))
                changed = copy.deepcopy(doc)
                changed["on"]["push"]["tags"] = ["*"]
                mutations.append(("tag trigger", changed))
                changed = copy.deepcopy(doc)
                changed["concurrency"] = LEGACY_CONCURRENCY
                mutations.append(("legacy concurrency", changed))
                changed = copy.deepcopy(doc)
                alternate = copy.deepcopy(changed["jobs"]["darwin-build-submit"])
                alternate["if"] = TRUSTED_SIGNING_IF
                changed["jobs"]["alternate-signer"] = alternate
                mutations.append(("alternate privileged job", changed))
                changed = copy.deepcopy(doc)
                poll = changed["jobs"]["darwin-poll-assess"]
                step = next(s for s in poll["steps"] if s.get("uses", "").startswith("actions/download-artifact@"))
                step["with"]["run-id"] = "123"
                mutations.append(("cross-run submission", changed))
                if name == INT011_GITHUB:
                    for field, value in (("env", {"KEY": "${{ secrets.APPLE_TEAM_ID }}"}),
                                         ("environment", "macos-release"),
                                         ("permissions", {"contents": "write"}),
                                         ("continue-on-error", "true")):
                        changed = copy.deepcopy(doc)
                        changed["jobs"]["linux-package"][field] = value
                        mutations.append((f"Linux {field}", changed))
                    changed = copy.deepcopy(doc)
                    steps = changed["jobs"]["linux-package"]["steps"]
                    self.assertEqual(sum("./smoke-test.sh" in s.get("run", "") for s in steps), 1)
                    steps[:] = [s for s in steps if "./smoke-test.sh" not in s.get("run", "")]
                    mutations.append(("drop Linux consumer smoke", changed))
                    for label, fragment in (("immutable target", 'if [[ "$tag_sha" != "$GITHUB_SHA" ]]; then'),
                                            ("immutable asset set", 'test "$actual" = "$expected"'),
                                            ("canonical preserved bytes", '--verify-existing-dir')):
                        changed = copy.deepcopy(doc)
                        step = next(s for s in changed["jobs"]["publish"]["steps"] if fragment in s.get("run", ""))
                        step["run"] = step["run"].replace(fragment, ":", 1)
                        mutations.append((label, changed))
                self.assertEqual(len(mutations), 15 if name == INT011_DARWIN else 29)
                for label, changed in mutations:
                    with self.subTest(workflow=name, mutation=label):
                        path.write_text(yaml.safe_dump(changed, sort_keys=False), encoding="utf-8")
                        with self.assertRaises(ValueError):
                            check_pr_privileges(path)

    def test_g2_audit_is_run_on_all_future_workflow_edits(self):
        ci = (WORKFLOWS / "mhb-atc-tests.yml").read_text()
        self.assertEqual(ci.count("      - '.github/workflows/**'"), 2)
        self.assertIn("python3 scripts/test_mhb_atc_privileged_pr_ci.py", ci)

    def test_global_audit_rejects_regressed_privileged_pr_workflows(self):
        # Mutation harness invokes the SAME full-inventory entry point as CI.
        with tempfile.TemporaryDirectory() as td:
            copied = Path(td) / "workflows"
            shutil.copytree(WORKFLOWS, copied)
            self.assertGreater(audit_pr_workflow_inventory(copied), 500)

            source = copied / "phase1-steve-github-release.yml"
            original = source.read_text()
            # Remove the trusted-main gate from a signer.
            source.write_text(original.replace(
                "      github.ref == 'refs/heads/main' &&\n"
                "      (github.event_name == 'push' ||\n"
                "       (github.event_name == 'workflow_dispatch' && github.actor == 'abiggerhammer'))",
                "      github.event_name == 'pull_request'", 1))
            with self.assertRaises(ValueError):
                audit_pr_workflow_inventory(copied)
            source.write_text(original)

            # Steve retains its separate publish-only trusted-main rule.
            old = "    if: " + PUBLISH_IF
            self.assertIn(old, original)
            source.write_text(original.replace(old, "    if: github.event_name == 'pull_request'", 1))
            with self.assertRaisesRegex(ValueError, "publishing must require push on trusted main"):
                audit_pr_workflow_inventory(copied)
            source.write_text(original)

            int007 = copied / "phase1-int007-runtime-build-discovery.yml"
            original_int = int007.read_text()
            int007.write_text(original_int.replace(
                "permissions:\n  contents: read\n",
                "permissions:\n  contents: read\n  actions: write\n", 1))
            with self.assertRaises(ValueError):
                audit_pr_workflow_inventory(copied)
            int007.write_text(original_int)

            hostile = copied / "g2-unreviewed-secrets.yml"
            hostile.write_text(
                "name: hostile\non: [pull_request]\n"
                "jobs:\n  leak:\n    runs-on: ubuntu-latest\n"
                "    environment: macos-release\n"
                "    steps:\n      - run: echo unauthorized\n")
            with self.assertRaises(ValueError):
                audit_pr_workflow_inventory(copied)
            hostile.unlink()

            published = copied / "phase1-int011-github-release.yml"
            original_pub = published.read_text()
            published.write_text(original_pub.replace(
                "    if: false && github.event_name == 'push' && github.ref == 'refs/heads/main'",
                "    if: github.event_name == 'pull_request'", 1))
            with self.assertRaises(ValueError):
                audit_pr_workflow_inventory(copied)
            published.write_text(original_pub)


if __name__ == "__main__":
    unittest.main()
