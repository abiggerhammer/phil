"""Run the workflow's actual routing step against offline API and verifier doubles."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import textwrap
import unittest


WORKFLOW = Path(__file__).resolve().parents[2] / ".github/workflows/fsem-claim-guard.yml"
# This is the last step of the trusted job. Fail if that layout changes.
JOB = WORKFLOW.read_text().split("\n  exact-claim-before-pr:\n")[1]
PREFIX, SCRIPT = JOB.split("\n        run: |\n")
SCRIPT = textwrap.dedent(SCRIPT)
LANE = {"name": "lane: formal-semantics"}


class GuardTests(unittest.TestCase):
    def run_guard(self, *, number=42, branch="ci/example", event="pull_request",
                  reply=None, api_status=0, verify_status=0):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            gh = root / "gh"
            gh.write_text("""#!/bin/bash
set -eu
printf '%s\\n' "$@" > lookup
printf '%s' "$REPLY"
exit "$API_STATUS"
""")
            gh.chmod(0o700)
            (root / "scripts").mkdir()
            (root / "scripts/fsem_claim.py").write_text(
                "import os, pathlib, sys\n"
                "pathlib.Path('verify').write_text(' '.join(sys.argv[1:]))\n"
                "sys.exit(int(os.environ['VERIFY_STATUS']))\n")
            env = dict(PATH=tmp + os.pathsep + os.defpath, HOME=tmp,
                       GITHUB_REPOSITORY="fixture/repo", PR_BRANCH=branch,
                       PR_NUMBER=str(number), EVENT_NAME=event, API_STATUS=str(api_status),
                       VERIFY_STATUS=str(verify_status),
                       REPLY=reply if reply is not None else json.dumps(
                           {"number": number, "labels": [LANE]}))
            result = subprocess.run(["bash", "-c", SCRIPT], cwd=root, env=env,
                                    capture_output=True, text=True, timeout=10)
            queried = (root / "lookup").exists()
            self.assertEqual(queried, event == "pull_request" and
                             not branch.startswith("formal-semantics/"))
            if queried:
                self.assertEqual((root / "lookup").read_text().splitlines(),
                                 ["api", f"repos/fixture/repo/issues/{number}"])
            if (root / "verify").exists():
                self.assertEqual((root / "verify").read_text(), f"verify --pr {number}")
            return result.returncode, (root / "verify").exists()

    def test_prefix_and_label_require_exact_verification(self):
        self.assertEqual(self.run_guard(branch="formal-semantics/fsem01-x",
                                        api_status=3, verify_status=17), (17, True))
        self.assertEqual(self.run_guard(verify_status=18), (18, True))
        self.assertEqual(self.run_guard(), (0, True))

    def test_explicit_non_applicability(self):
        for labels in [[], [{"name": "lane: formal-semantics-extra"}]]:
            reply = json.dumps({"number": 42, "labels": labels})
            self.assertEqual(self.run_guard(reply=reply), (0, False))
        self.assertEqual(self.run_guard(event="push"), (0, False))
        for number in [1627, 1629]:
            self.assertEqual(self.run_guard(number=number), (0, False))
        self.assertEqual(self.run_guard(number=1628), (0, True))

    def test_failed_or_unusable_lookup_never_passes(self):
        clean = '{"number":42,"labels":[]}'
        for reply in ["", "bad JSON", "{}", clean + clean, '{"number":42}',
                      '{"number":41,"labels":[]}', '{"number":42,"labels":null}',
                      '{"number":42,"labels":{}}', '{"number":42,"labels":[{}]}',
                      '{"number":42,"labels":[{"name":""}]}',
                      json.dumps({"number": 42, "labels": [LANE, {"name": 1}]})]:
            with self.subTest(reply=reply):
                status, verified = self.run_guard(reply=reply)
                self.assertNotEqual(status, 0)
                self.assertFalse(verified)
        for reply in ["", clean]:
            self.assertEqual(self.run_guard(reply=reply, api_status=7), (7, False))


if __name__ == "__main__":
    unittest.main()
