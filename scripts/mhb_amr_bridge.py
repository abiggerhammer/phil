"""Trusted-main scheduled bridge. No merger credential, no candidate execution.

Run only inside the protected main environment. One immutable ref write per
invocation; a failed/ambiguous push or issue write is never retried here.
"""
from pathlib import Path
import json, os, re, subprocess, sys, tempfile, urllib.request, urllib.parse, urllib.error
sys.path.insert(0,str(Path(__file__).resolve().parent))
import mhb_amr_admission as a
import mhb_atc_worker_broker as w
from mhb_atc_reconcile import candidate as candidate_record
from mhb_atc_admit import branch_history, machine_record
from mhb_atc_stage import commit_summary, parse_intent

ROOT=Path(__file__).resolve().parents[1]
LANES={"proof-audit","rocq-refinement","impl-audit","p8-representation","p9-evidence"}
PLAN=Path(os.environ.get("RUNNER_TEMP","/tmp"))/"phil-amr-plan.json"

def must(ok,code):
    if not ok: raise ValueError(code)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,*args,**kwargs): return None

class Api:
    def __init__(self,token):
        must(isinstance(token,str) and bool(token),"API_CREDENTIAL")
        self.token=token
        self.opener=urllib.request.build_opener(NoRedirect)
    def call(self,path,data=None):
        must(path.startswith("/") and not path.startswith("//") and not any(x in path for x in ("\r","\n","#")),"API_PATH")
        req=urllib.request.Request("https://api.github.com"+path,
            headers={"Authorization":"Bearer "+self.token,"Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28","User-Agent":"phil-amr-bridge","Content-Type":"application/json"},
            data=None if data is None else a.canonical(data))
        try:
            with self.opener.open(req,timeout=15) as res:
                raw=res.read(16*1024*1024+1)
                must(len(raw)<=16*1024*1024,"API_BODY_BOUND")
                return json.loads(raw),res.headers.get("Link","")
        except urllib.error.HTTPError as error:
            status=error.code;error.close()
            raise ValueError(f"PROVIDER_{'POST' if data is not None else 'GET'}_HTTP_{status}") from None
    def get(self,path): return self.call(path)[0]
    def pages(self,path,limit=5000):
        must("per_page=" not in path and "page=" not in path,"API_PAGINATION_SCOPE")
        out=[]
        for i in range(1,101):
            rows,link=self.call(path+("&" if "?" in path else "?")+f"per_page=100&page={i}")
            must(type(rows) is list and len(rows)<=100,"API_PAGE_SHAPE")
            out.extend(rows);must(len(out)<=limit,"API_CENSUS_BOUND")
            if 'rel="next"' not in link:return out
        raise ValueError("API_PAGE_BOUND")

def repo_path(repo=a.REPO): return "/repos/"+repo
def get_ref(api,ref,repo=a.REPO):
    name=ref.removeprefix("refs/")
    row=api.get(repo_path(repo)+"/git/ref/"+name)
    must(row["ref"]==ref and row["object"]["type"]=="commit" and re.fullmatch(a.SHA,row["object"]["sha"]),"REF_IDENTITY")
    return row["object"]["sha"]
def refs(api,prefix,repo=a.REPO):
    rows=api.pages(repo_path(repo)+"/git/matching-refs/"+prefix.removeprefix("refs/"))
    must(all(r["ref"].startswith(prefix) and r["object"]["type"]=="commit" and re.fullmatch(a.SHA,r["object"]["sha"]) for r in rows),"REF_CENSUS")
    names=[r["ref"] for r in rows]
    must(len(set(names))==len(names),"REF_DUPLICATE")
    return {r["ref"]:r["object"]["sha"] for r in rows}

def config():
    p=json.loads((ROOT/".github/amr-production-bridge.json").read_text())
    must(set(p)=={"schema","enabled","lanes","legacy_subjects","ruleset_revisions"} and p["schema"]=="phil.amr.production-bridge/v1","BRIDGE_CONFIG")
    if p["enabled"] is False:return None
    must(p["enabled"] is True and type(p["lanes"]) is dict and bool(p["lanes"]) and set(p["lanes"])<=LANES,"BRIDGE_LANES")
    for lane,row in p["lanes"].items():
        must(set(row)=={"intake_enabled","source_repository","source_owner","source_repository_id","source_owner_id","allowed_paths"},"BRIDGE_LANE_CONFIG")
        must(type(row["allowed_paths"]) is list and bool(row["allowed_paths"]) and all(isinstance(x,str) and re.fullmatch(r"[A-Za-z0-9_.-]+(?:/[A-Za-z0-9_.-]+)*",x) and not any(z in (".","..") for z in x.split("/")) for x in row["allowed_paths"]),"BRIDGE_PATHS")
        must(type(row["intake_enabled"]) is bool,"BRIDGE_INTAKE_FLAG")
        if row["intake_enabled"]:source_binding(p,lane,"validation")
        else:must(all(row[k] is None for k in ("source_repository","source_owner","source_repository_id","source_owner_id")),"BRIDGE_DISABLED_INTAKE_CUSTODY")
    must(type(p["legacy_subjects"]) is list and len(p["legacy_subjects"])<=10 and all(type(x) is list and len(x)==5 and type(x[0]) is int and x[0]>0 and x[1] in p["lanes"] and re.fullmatch(a.SHA,x[2]) and x[3].startswith("refs/heads/hamster/"+x[1]+"/") and type(x[4]) is int and x[4]>0 for x in p["legacy_subjects"]) and len({x[0] for x in p["legacy_subjects"]})==len(p["legacy_subjects"]),"BRIDGE_LEGACY")
    return p

def source_binding(p,lane,slug):
    policy=json.loads((ROOT/".github/atc-worker-policy.json").read_text())
    # Reuse the exact W2 syntax and registered-fork validator. This adapter
    # supplies trusted-main registry data, not a purported dispatch actor.
    registry={"schema":"MHB-ATC-W2-LANES-V1","repository":a.REPO,
        "source_model":"public-github-fork","pilot_only":True,"allowed_dispatch_actors":["abiggerhammer"],
        "lanes":{lane:{"enabled":True,**{k:v for k,v in p["lanes"][lane].items() if k not in ("allowed_paths","intake_enabled")}}}}
    return w.resolve(policy,registry,repo=a.REPO,actor="abiggerhammer",lane=lane,candidate=slug)

def check_policy(api,p):
    lanes=list(p["lanes"])
    configured=p["ruleset_revisions"]
    must(type(configured) is list and len(configured)==4 and len({r["id"] for r in configured})==4,"BRIDGE_RULE_APPOINTMENT")
    expected={
        "ATC staged creator exclusion":([f"refs/heads/hamster/staged/{l}/*" for l in lanes],["creation"],True),
        "ATC immutable staged refs":([f"refs/heads/hamster/staged/{l}/*" for l in lanes],["update","deletion","non_fast_forward"],False),
        "AMR intent creator exclusion":([f"refs/heads/hamster/merge/{l}/pr-*/*" for l in lanes],["creation"],True),
        "AMR immutable intents":([f"refs/heads/hamster/merge/{l}/pr-*/*" for l in lanes],["update","deletion","non_fast_forward"],False)}
    must({x["name"] for x in configured}==set(expected),"BRIDGE_RULE_NAMES")
    for pin in configured:
        must(set(pin)=={"id","name","created_at","updated_at"} and type(pin["id"]) is int and pin["id"]>0 and all(isinstance(pin[t],str) and re.fullmatch(r"[0-9T:.-]+Z",pin[t]) for t in ("created_at","updated_at")),"BRIDGE_RULE_PIN")
        row=api.get(repo_path()+"/rulesets/"+str(pin["id"]))
        paths,rules,creator=expected[pin["name"]]
        must(all(row[k]==v for k,v in pin.items()) and row["source"]==a.REPO and row["source_type"]=="Repository" and row["target"]=="branch" and row["enforcement"]=="active","BRIDGE_RULE_DRIFT")
        must(sorted(row["conditions"]["ref_name"]["include"])==sorted(paths) and row["conditions"]["ref_name"]["exclude"]==[] and sorted(x["type"] for x in row["rules"])==sorted(rules),"BRIDGE_RULE_SCOPE")
        bypass=[{"actor_id":a.WORKER_APP,"actor_type":"Integration","bypass_mode":"always"}] if creator else []
        must("bypass_actors" not in row or row["bypass_actors"]==bypass,"BRIDGE_BYPASS_DRIFT")
    # Omitted bypass fields rely on the explicit owner-adopted revision pins;
    # activation requires unredacted readback and a freeze outside this code.

def candidate_issue(api,issue,*,closed=False):
    row=api.get(repo_path()+"/issues/"+str(issue))
    projection=candidate_record({**row,"state":"open"}) if closed else candidate_record(row)
    must(row["state"]==("closed" if closed else "open") and projection["state"]=="atc: admitted" and projection["issue"]==issue,"BRIDGE_CANDIDATE_RECEIPT")
    return projection

def admitted_record(api,pr,lane,head,legacy=(),*,closed=False):
    # Derive the expected text from the linked bot issue, never the PR itself.
    issue=a.parse_source(pr["head"]["ref"],lane,head)
    if issue is None:
        return a.binding(pr,lane,head,legacy,closed=closed)
    item=candidate_issue(api,issue,closed=closed)
    record=a.binding(pr,lane,head,legacy,closed=closed,summary=item["summary"])
    must(record["staged"]=="refs/heads/"+item["branch"] and item["head_sha"]==head and item["lane"]==lane,"BRIDGE_CANDIDATE_RECEIPT")
    return record

def check_paths(paths,approved):
    w.check_paths(paths)
    for raw in paths[:-1].split(b"\0"):
        path=raw.decode("utf-8")
        must(not any(x.lower() in (".gitattributes",".gitmodules") for x in path.split("/")) and not path.lower().startswith(("scripts/mhb_amr","scripts/test_mhb_amr","scripts/test_mhb_atc","scripts/release","scripts/fsem_claim.py","scripts/mhb_lint.py")) and any(path==b or path.startswith(b+"/") for b in approved),"BRIDGE_PATH_SCOPE")

def choose_intent(api,p,main):
    rows=api.pages(repo_path()+"/pulls?state=open&base=main")
    for row in sorted(rows,key=lambda x:x["number"]):
        source="refs/heads/"+row["head"]["ref"]
        labels=[x["name"] for x in row["labels"] if x["name"].startswith("lane: ")]
        if len(labels)!=1:continue
        lane=labels[0][6:]
        if lane not in p["lanes"]:continue
        sha=row["head"]["sha"]
        if a.parse_source(source,lane,sha) is None and not a.legacy_match(p["legacy_subjects"],row["number"],lane,sha,source):continue
        pr=api.get(repo_path()+"/pulls/"+str(row["number"]))
        if pr["draft"] or pr["base"]["sha"]!=main:continue
        record=admitted_record(api,pr,lane,sha,p["legacy_subjects"])
        if record["staged"]:
            must(get_ref(api,record["staged"])==sha,"BRIDGE_STAGED_DRIFT")
        must(get_ref(api,source)==sha,"BRIDGE_HEAD_DRIFT")
        target=f"refs/heads/hamster/merge/{lane}/pr-{pr['number']}/{sha}"
        existing=refs(api,target)
        if existing:
            must(existing=={target:sha},"BRIDGE_INTENT_CONFLICT")
            continue
        return {"kind":"intent","main":main,"lane":lane,"source_repo":a.REPO,"source_ref":source,"head":sha,"target":target,"admission":a.pin(record)}
    return None

def choose_stage(api,p,main):
    # Closed exact receipts are immutable history, not occupied slots.
    # An orphan, a live issue, or ambiguous history blocks only its lane.
    for lane in sorted(p["lanes"]):
        if not p["lanes"][lane]["intake_enabled"]:continue
        b=source_binding(p,lane,"validation");repo=b["source_repository"]
        proposals=refs(api,f"refs/heads/hamster/proposed/{lane}/",repo)
        if not proposals:continue
        stages=refs(api,f"refs/heads/hamster/staged/{lane}/")
        history=api.pages(repo_path()+"/issues?state=all",limit=5000)
        by_branch=branch_history(history)
        if any(x["state"]=="open" and "lane: "+lane in [z["name"] for z in x["labels"]] and ("atc: staged" in [z["name"] for z in x["labels"]] or "atc: admitting" in [z["name"] for z in x["labels"]] or "atc: admitted" in [z["name"] for z in x["labels"]]) for x in history):continue
        if stages:
            closed_prs=api.pages(repo_path()+"/pulls?state=closed&base=main",limit=5000)
            ok=True
            for stage,head in stages.items():
                branch=stage.removeprefix("refs/heads/")
                issues=[x for x in by_branch.get(branch,()) if "pull_request" not in x]
                if len(issues)!=1 or issues[0]["state"]!="closed":ok=False;break
                ident=issues[0]["number"]
                admitted=f"hamster/admitted/atc-{ident}-{lane}-{head}"
                matches=[x for x in closed_prs if x["head"]["ref"]==admitted]
                if len(matches)!=1:ok=False;break
                try:
                    record=admitted_record(api,api.get(repo_path()+"/pulls/"+str(matches[0]["number"])),lane,head,closed=True)
                    must(record["staged"]==stage and get_ref(api,record["source"])==head,"STAGE_HISTORY_DRIFT")
                except ValueError:ok=False;break
            if not ok:
                print(json.dumps({"state":"HOLD","lane":lane,"diagnosis":"STAGE_HISTORY_UNRESOLVED"}));continue
        options=[]
        for ref,head in proposals.items():
            slug=ref.split("/")[-1];b=source_binding(p,lane,slug)
            must(ref=="refs/heads/"+b["source_ref"],"PROPOSAL_REF")
            stage="refs/heads/"+b["staged_branch"]
            if stage in stages:continue
            if b["staged_branch"] in by_branch:continue
            options.append((b,ref,stage,head))
        if len(options)!=1:
            if options:print(json.dumps({"state":"HOLD","lane":lane,"diagnosis":"MULTIPLE_FRESH_PROPOSALS"}))
            continue
        b,ref,stage,head=options[0]
        source=api.get(repo_path(repo));source_ref=api.get(repo_path(repo)+"/git/ref/"+ref.removeprefix("refs/"))
        # W2 checks all new-candidate identities. Reconciled historical stage
        # refs were independently verified above, never deleted or reused.
        w.validate_plan(b,base_sha=main,head_sha=head,main_sha=main,source_repository=source,source_ref=source_ref,staged_refs=[],issues=history)
        must(source["parent"]["id"]==a.REPO_ID,"FORK_PARENT_ID")
        return {"kind":"stage","main":main,"lane":lane,"source_repo":repo,"source_ref":ref,"head":head,"target":stage}
    return None

def git(env, cwd, *args):
    operation=next((x for x in args if x in ("push","fetch","clone","rev-parse","rev-list","merge-base","diff")),"operation")
    diagnosis="GIT_"+operation.upper().replace("-","_")+("_UNRESOLVED" if operation=="push" else "_FAILED")
    try:
        q=subprocess.run(["/usr/bin/git","-c","core.hooksPath=/dev/null",*args],cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,timeout=120)
    except subprocess.TimeoutExpired:raise ValueError(diagnosis) from None
    must(q.returncode==0,diagnosis)
    return q.stdout

def git_env():
    return {"PATH":"/usr/bin:/bin","HOME":"/nonexistent","GIT_CONFIG_NOSYSTEM":"1","GIT_CONFIG_GLOBAL":"/dev/null","GIT_TERMINAL_PROMPT":"0","LC_ALL":"C","GIT_PROTOCOL_FROM_USER":"0"}

def prepare_git(plan,p,d):
    env=git_env()
    # Clone only trusted checkout; fetch proposed objects without credentials.
    git(env,d,"-c","protocol.file.allow=always","clone","--bare","--no-local",str(ROOT),"repo.git")
    cwd=d/"repo.git";main=plan["main"];head=plan["head"];source=plan["source_ref"]
    if plan["source_repo"]==a.REPO:
        ask=d/"read-ask";ask.write_text('#!/bin/sh\ncase "$1" in *Username*) printf "%s\\n" x-access-token;; *Password*) printf "%s\\n" "$AMR_READ_TOKEN";; *) exit 1;; esac\n');ask.chmod(0o700)
        read_env={**env,"GIT_ASKPASS":str(ask),"AMR_READ_TOKEN":os.environ["GH_TOKEN"]}
        git(read_env,cwd,"-c","protocol.https.allow=always","fetch","--no-tags","--no-recurse-submodules","https://github.com/"+a.REPO+".git","+"+source+":refs/amr/proposal")
    else:
        git(env,cwd,"-c","protocol.https.allow=always","fetch","--no-tags","--no-recurse-submodules","https://github.com/"+plan["source_repo"]+".git","+"+source+":refs/amr/proposal")
    must(git(env,cwd,"rev-parse","refs/amr/proposal^{commit}").decode().strip()==head,"GIT_PROPOSAL_SHA")
    must(git(env,cwd,"merge-base",main,head).decode().strip()==main,"BASE_REQUALIFICATION_REQUIRED")
    must(git(env,cwd,"rev-parse",main+":.github/workflows")==git(env,cwd,"rev-parse",head+":.github/workflows"),"WORKFLOW_TREE_DRIFT")
    must(not git(env,cwd,"rev-list","--merges",main+".."+head).strip() and 1<=int(git(env,cwd,"rev-list","--count",main+".."+head))<=100,"COMMIT_BOUND")
    paths=git(env,cwd,"diff","--no-renames","--name-only","-z",main,head)
    check_paths(paths,p["lanes"][plan["lane"]]["allowed_paths"])
    w.check_raw_modes(git(env,cwd,"diff","--raw","--no-renames","--abbrev=40","-z",main,head),paths)
    return cwd,paths

def plan_now(api,p):
    main=os.environ["MAIN_SHA"]
    must(re.fullmatch(a.SHA,main) and get_ref(api,"refs/heads/main")==main and subprocess.check_output(["git","rev-parse","HEAD"],cwd=ROOT,text=True).strip()==main,"BRIDGE_MAIN_DRIFT")
    check_policy(api,p)
    return choose_intent(api,p,main) or choose_stage(api,p,main)

def publish(api,p,plan):
    must(os.environ["WORKER_SLUG"]=="phil-atc-worker","WORKER_APP")
    token=os.environ["WORKER_TOKEN"]
    audience=Api(token).get("/installation/repositories")
    must(audience["total_count"]==1 and len(audience["repositories"])==1 and audience["repositories"][0]["id"]==a.REPO_ID and audience["repositories"][0]["full_name"]==a.REPO,"WORKER_TOKEN_AUDIENCE")
    with tempfile.TemporaryDirectory(prefix="amr-bridge-") as tmp:
        d=Path(tmp);cwd,paths=prepare_git(plan,p,d)
        target=plan["target"];head=plan["head"]
        if plan["kind"]=="stage":
            message=git(git_env(),cwd,"show","-s","--format=%B",head).decode("utf-8","replace")
            summary=commit_summary(message,paths[:-1].decode("utf-8").split("\0"))
            receipt=parse_intent(target.removeprefix("refs/heads/"),head,head,summary=summary)
        must(plan_now(api,p)==plan,"BRIDGE_PLAN_DRIFT")
        # No credentials on argv, in config, or in a remote URL.
        ask=d/"ask";ask.write_text('#!/bin/sh\ncase "$1" in *Username*) printf "%s\\n" x-access-token;; *Password*) printf "%s\\n" "$AMR_TOKEN";; *) exit 1;; esac\n');ask.chmod(0o700)
        env={**git_env(),"GIT_ASKPASS":str(ask),"AMR_TOKEN":token}
        out=git(env,cwd,"-c","protocol.https.allow=always","push","--porcelain","--force-with-lease="+target+":","https://github.com/"+a.REPO+".git",head+":"+target)
        must(out.decode().splitlines()==["To https://github.com/"+a.REPO+".git",f"*\t{head}:{target}\t[new branch]","Done"],"REF_CREATE_ACK_UNRESOLVED")
        must(get_ref(api,target)==head,"REF_CREATE_READBACK")
        if plan["kind"]=="stage":
            row=api.call(repo_path()+"/issues",{"title":receipt["title"],"body":receipt["body"],"labels":["atc: staged","lane: "+plan["lane"]]})[0]
            must(row["title"]==receipt["title"] and machine_record(row)==receipt and candidate_record(row)["state"]=="atc: staged","STAGE_ISSUE_ACK")
        print(json.dumps({"state":"PUBLISHED","kind":plan["kind"],"ref":target,"head":head,"merge_attempted":False}))

def main():
    try:
        p=config()
        if p is None:print('{"state":"DISABLED"}');return 0
        api=Api(os.environ["GH_TOKEN"])
        if sys.argv[1:]==["plan"]:
            plan=plan_now(api,p)
            if plan is None:print('{"state":"IDLE"}');return 0
            with tempfile.TemporaryDirectory(prefix="amr-plan-") as tmp:prepare_git(plan,p,Path(tmp))
            PLAN.write_bytes(a.canonical(plan))
            with open(os.environ["GITHUB_OUTPUT"],"a") as out:out.write("action=publish\n")
        elif sys.argv[1:]==["publish"]:
            plan=json.loads(PLAN.read_bytes());must(plan_now(api,p)==plan,"BRIDGE_PLAN_DRIFT");publish(api,p,plan)
        else:raise ValueError("BRIDGE_MODE")
        return 0
    except Exception as e:
        # Never print provider bodies, commands, credentials or arbitrary data.
        code=str(e) if type(e) is ValueError and re.fullmatch("[A-Z0-9_]{1,80}",str(e)) else type(e).__name__
        print(json.dumps({"state":"STOP_HOLD","phase":"PUBLISH" if sys.argv[1:]==["publish"] else "PLAN","diagnosis":code,"retry":False}));return 1
if __name__=="__main__":raise SystemExit(main())
