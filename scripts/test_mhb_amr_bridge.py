"""Offline regression checks for the production bridge."""
import os,pathlib,sys,unittest
from unittest.mock import Mock,patch
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parent))
import mhb_amr_admission as a
import mhb_amr_bridge as b
from mhb_atc_immutable import contract
from mhb_atc_stage import commit_summary, parse_intent
from mhb_atc_admit import branch_history, plan
LANE="rocq-refinement";HEAD="a"*40;BASE="b"*40
STAGED="hamster/staged/"+LANE+"/example"
SOURCE="hamster/admitted/atc-42-"+LANE+"-"+HEAD
TARGET="refs/heads/hamster/merge/"+LANE+"/pr-7/"+HEAD
def pr(summary=None):
    c=contract(42,LANE,STAGED,HEAD,a.REPO,summary=summary)
    return dict(number=7,id=202,node_id="PR_kwDtest",state="open",merged=False,draft=False,auto_merge=None,
        head={"ref":SOURCE,"sha":HEAD,"repo":{"id":a.REPO_ID,"full_name":a.REPO}},
        base={"ref":"main","sha":BASE,"repo":{"id":a.REPO_ID,"full_name":a.REPO}},
        user={"id":a.PUBLISHER_ACTOR,"login":"phil-atc-publisher[bot]","type":"Bot"},
        labels=[{"name":"atc: admitted"},{"name":"lane: "+LANE}],title=c["title"],body=c["body"])
def issue(summary=None):
    receipt=parse_intent(STAGED,HEAD,HEAD,summary=summary)
    return dict(number=42,state="open",title=receipt["title"],body=receipt["body"],
        created_at="2026-12-25T02:10:00Z",updated_at="2026-12-25T02:12:00Z",
        user={"login":"github-actions[bot]"},labels=pr()["labels"])

class API:
    def __init__(self,summary=None):
        self.issue=issue(summary)
        self.pr=pr(summary)
    def get(self,path):
        return {b.repo_path()+"/issues/42":self.issue,b.repo_path()+"/pulls/7":self.pr}[path]
    def pages(self,path,**kwargs):return [self.pr]
class Bridge(unittest.TestCase):
    def test_existing_contract(self):
        self.assertEqual(a.binding(pr(),LANE,HEAD)["staged"],"refs/heads/"+STAGED)
    def test_forgery(self):
        with self.assertRaises(ValueError):a.binding(dict(pr(),body="fake"),LANE,HEAD)
    def test_scope(self):
        b.check_paths(b"proof/A.v\0",["proof"])
        for path in (b".github/workflows/test.yml",b"scripts/mhb_amr_bridge.py",b"proof/.gitattributes"):
            with self.assertRaises(ValueError):b.check_paths(path+b"\0",["proof","scripts",".github"])
    def test_create_and_dedup(self):
        p={"lanes":{LANE:{}}, "legacy_subjects":[]}
        with patch.object(b,"get_ref",return_value=HEAD),patch.object(b,"refs",return_value={}):
            self.assertEqual(b.choose_intent(API(),p,BASE)["target"],TARGET)
        with patch.object(b,"get_ref",return_value=HEAD),patch.object(b,"refs",return_value={TARGET:HEAD}):
            self.assertIsNone(b.choose_intent(API(),p,BASE))

    def test_summary_survives_queue_and_closed_history(self):
        title="Prove that U32 evaluation reports the first out-of-range operation"
        summary=commit_summary(title+"\n\nA later operation cannot repair an earlier overflow.",[])
        api=API(summary)
        staged=dict(api.issue,labels=[{"name":"atc: staged"},{"name":"lane: "+LANE}])
        selected=plan([staged],[],dict(decision="inventory-validated",admission_clear=True,active_refs=[]))
        self.assertEqual(selected["summary"],summary)
        self.assertEqual(api.issue["title"],title)
        self.assertEqual(api.pr["title"],title)
        with patch.object(b,"get_ref",return_value=HEAD),patch.object(b,"refs",return_value={}):
            decision=b.choose_intent(api,{"lanes":{LANE:{}},"legacy_subjects":[]},BASE)
        self.assertEqual(decision["target"],TARGET)
        api.issue["state"]=api.pr["state"]="closed"
        record=b.admitted_record(api,api.pr,LANE,HEAD,closed=True)
        self.assertEqual(record["staged"],"refs/heads/"+STAGED)
        self.assertEqual(decision["admission"],a.pin(record))

    def test_issue_and_pr_text_are_bound(self):
        summary=commit_summary("Prove operand order\n\nEqual values can have distinct sources.",[])
        for obj,key in (("issue","title"),("issue","body"),("pr","title"),("pr","body")):
            api=API(summary)
            row=getattr(api,obj)
            row[key]=row[key].replace("Equal","Other").replace("Prove","Change",1)
            with self.subTest(obj=obj,key=key),self.assertRaises(ValueError):
                b.admitted_record(api,api.pr,LANE,HEAD)
        for old,new in ((None,summary),(summary,None)):
            with self.assertRaises(ValueError):
                b.admitted_record(API(old),pr(new),LANE,HEAD)
        with self.assertRaises(ValueError):
            b.admitted_record(API(summary),pr(dict(summary,title="Prove something else")),LANE,HEAD)

    def test_history_uses_branch_even_for_identical_titles(self):
        summary=commit_summary("Prove operand order",["proof/A.v"])
        first=issue(summary)
        second=dict(first,number=43,body=parse_intent(STAGED+"-2",HEAD,HEAD,summary=summary)["body"])
        quoted=dict(first,user={"login":"visitor"})
        history=branch_history([first,second,quoted])
        self.assertEqual(history,{STAGED:[first],STAGED+"-2":[second]})
        first["title"]="Changed by hand"
        self.assertIn(STAGED,branch_history([first]))
        self.assertIn(STAGED,branch_history([issue()]))

    def test_publisher_reads_the_verified_commit_before_pushing(self):
        target="refs/heads/"+STAGED
        proposal=dict(kind="stage",target=target,head=HEAD,lane=LANE)
        message="Prove operand order\n\nEqual values can have distinct sources."
        api=Mock()
        def create(path,data):
            self.assertEqual(path,b.repo_path()+"/issues")
            self.assertEqual(data["title"],"Prove operand order")
            self.assertIn("Equal values",data["body"])
            return dict(issue(),title=data["title"],body=data["body"],
                        labels=[{"name":x} for x in data["labels"]]),""
        api.call.side_effect=create
        ack=f"To https://github.com/{a.REPO}.git\n*\t{HEAD}:{target}\t[new branch]\nDone\n"
        with patch.dict(os.environ,WORKER_SLUG="phil-atc-worker",WORKER_TOKEN="test"), \
             patch.object(b,"Api") as client,patch.object(b,"prepare_git",return_value=("repo",b"proof/A.v\0")), \
             patch.object(b,"plan_now",return_value=proposal),patch.object(b,"get_ref",return_value=HEAD), \
             patch.object(b,"git",side_effect=[message.encode(),ack.encode()]) as git,patch("builtins.print"):
            client.return_value.get.return_value=dict(total_count=1,repositories=[dict(id=a.REPO_ID,full_name=a.REPO)])
            b.publish(api,{},proposal)
        self.assertEqual(git.call_args_list[0].args[2:],("show","-s","--format=%B",HEAD))
        self.assertNotIn("AMR_TOKEN",git.call_args_list[0].args[0])
        api.call.assert_called_once()
if __name__=="__main__":unittest.main()
