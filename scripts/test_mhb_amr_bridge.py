"""Offline regression checks for the production bridge."""
import pathlib,sys,unittest
from unittest.mock import patch
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parent))
import mhb_amr_admission as a
import mhb_amr_bridge as b
from mhb_atc_immutable import contract
LANE="rocq-refinement";HEAD="a"*40;BASE="b"*40
STAGED="hamster/staged/"+LANE+"/example"
SOURCE="hamster/admitted/atc-42-"+LANE+"-"+HEAD
TARGET="refs/heads/hamster/merge/"+LANE+"/pr-7/"+HEAD
def pr():
    c=contract(42,LANE,STAGED,HEAD,a.REPO)
    return dict(number=7,id=202,node_id="PR_kwDtest",state="open",merged=False,draft=False,auto_merge=None,
        head={"ref":SOURCE,"sha":HEAD,"repo":{"id":a.REPO_ID,"full_name":a.REPO}},
        base={"ref":"main","sha":BASE,"repo":{"id":a.REPO_ID,"full_name":a.REPO}},
        user={"id":a.PUBLISHER_ACTOR,"login":"phil-atc-publisher[bot]","type":"Bot"},
        labels=[{"name":"atc: admitted"},{"name":"lane: "+LANE}],title=c["title"],body=c["body"])
class API:
    def get(self,path):return pr()
    def pages(self,path,**kwargs):return [pr()]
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
        with patch.object(b,"candidate_issue"),patch.object(b,"get_ref",return_value=HEAD),patch.object(b,"refs",return_value={}):
            self.assertEqual(b.choose_intent(API(),p,BASE)["target"],TARGET)
        with patch.object(b,"candidate_issue"),patch.object(b,"get_ref",return_value=HEAD),patch.object(b,"refs",return_value={TARGET:HEAD}):
            self.assertIsNone(b.choose_intent(API(),p,BASE))
if __name__=="__main__":unittest.main()
