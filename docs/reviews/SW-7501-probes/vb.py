"""vb.py build|run VARIANTS NAMES [ROUNDS]: benchmark programs built with SELF_TOKEN=VARIANT (and SR_CONTEXT after a ':'); least instructions and cycles, against the first."""
import os,re,subprocess,sys,tomllib
W="/Users/agent/repos/mdr/stitchwort/.claude/worktrees/SW-7501"; IN="/Users/agent/repos/mdr/stitchwort/target/compare/inputs/"; S=os.getcwd()
t=tomllib.load(open(W+"/bench/compare/programs.toml","rb")); vs=sys.argv[2].split(","); names=[n for w in sys.argv[3].split(",") for n in ([k for k,e in t.items() if e.get("set","core")==w and k!="null"] or [w])]
def spec(n):
    if re.match(r"\d{4}-\d\d$",n): y,d=n.split("-"); return f"Aoc.Year{y}.Day{d}.main",W+"/aoc",f"{W}/aoc/inputs/{y}/day{d}.txt",[],None
    e=t[n]; s=e["stitchwort"]; a=s.startswith("Aoc"); base=n.split("-plain")[0].split("-mech")[0].split("-spec")[0]
    return s if a else W+"/"+s, W+"/aoc" if a else W, IN+base+".txt" if "source" in e else W+"/"+e["input"] if "input" in e else None, e.get("args",[]), f"{W}/bench/compare/{n}/expected.txt"
os.makedirs("vb",exist_ok=True)
if sys.argv[1]=="build":
    for n in names:
        for v in vs:
            tgt,cwd,*_=spec(n); a,_,c=v.partition(":"); env={**os.environ,"SELF_TOKEN":a,"STITCHWORT_JOBS":"2"}
            if c: env["SR_DEPTH" if c[0]=="d" else "SR_CONTEXT"]=c.lstrip("d")
            r=subprocess.run(["nice","-n","19",S+"/stitchwort","build","--native","--cache-dir",f"{S}/cache-{v}",tgt,"-o",f"{S}/vb/{n}@{v}"],cwd=cwd,env=env,capture_output=True,text=True)
            if r.returncode: print(n,v,"FAILED",r.stderr[-300:])
    print("BUILT")
else:
    import math; tot={v:[0,0] for v in vs}; rounds=int(sys.argv[4])
    for n in names:
        _,cwd,inp,args,exp=spec(n); best={v:[1<<62]*3 for v in vs}; outs={}
        for _ in range(rounds):
            for v in vs:
                r=subprocess.run(["/usr/bin/time","-l",f"{S}/vb/{n}@{v}",*args],stdin=open(inp) if inp else subprocess.DEVNULL,capture_output=True,text=True)
                outs[v]=r.stdout
                for i,w in enumerate(("instructions retired","cycles elapsed","peak memory footprint")): best[v][i]=min(best[v][i],int(re.search(r"(\d+)\s+"+w,r.stderr)[1]))
        ok=len(set(outs.values()))==1 and (exp is None or outs[vs[0]]==open(exp).read())
        a=best[vs[0]]; print(f"{n:22} {a[0]/1e9:6.2f}G {a[1]/1e9:6.3f}G "+"  ".join(f"{v}: {100*(best[v][0]/a[0]-1):+5.1f}% {100*(best[v][1]/a[1]-1):+5.1f}% mem {best[v][2]/1e6:.0f}/{a[2]/1e6:.0f}" for v in vs[1:]),"ok" if ok else "WRONG",flush=True)
        for v in vs:
            for i in(0,1): tot[v][i]+=math.log(best[v][i]/a[i])
    print("geomean "+"  ".join(f"{v}: {100*(math.exp(tot[v][0]/len(names))-1):+.2f}% ins {100*(math.exp(tot[v][1]/len(names))-1):+.2f}% cyc" for v in vs[1:]))
