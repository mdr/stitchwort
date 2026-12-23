"""count.py OUT [GROUP..]: runs programs on the machine with the probe and keeps its report in OUT/NAME.txt.
Groups: core wide plain days fmt. Days: the 71 with an input, by date, every 71/20th."""
import os, subprocess, sys, tomllib, glob, re, time
from concurrent.futures import ThreadPoolExecutor
W="/Users/agent/repos/mdr/stitchwort/.claude/worktrees/SW-7501"; IN="/Users/agent/repos/mdr/stitchwort/target/compare/inputs/"
exe="/private/tmp/claude-550/s/318779087158/scratchpad/lane-7501/sw-count"; out=sys.argv[1]; groups=sys.argv[2:]
t=tomllib.load(open(W+"/bench/compare/programs.toml","rb")); jobs=[]
def add(name,target,inp,args,cwd): jobs.append((name,target,inp,args,cwd))
for n,e in t.items():
    g=e.get("set","core")
    if n=="null" or n.startswith("spectral"): continue
    g="plain" if "-" in n and n.split("-")[-1] in("plain","mechanical","specialised") else g
    if g not in groups: continue
    inp=IN+n.split("-plain")[0].split("-mech")[0].split("-spec")[0]+".txt" if "source" in e else (W+"/"+e["input"] if "input" in e else None)
    s=e["stitchwort"]; aoc=s.startswith("Aoc")
    add(n,s if aoc else W+"/"+s,inp,e.get("args",[]),W+"/aoc" if aoc else W)
if "plain" in groups:
    P=W+"/docs/reviews/SW-7470-probes/"
    add("disk-plain",P+"disk-plain.sw",IN+"disk.txt",[],W); add("memory-game-plain",P+"memory-game-plain.sw",W+"/aoc/inputs/2020/day15.txt",["30000000"],W)
if "days" in groups:
    d=sorted(glob.glob(W+"/aoc/inputs/*/day*.txt"))
    for i in range(20):
        f=d[i*len(d)//20]; y,n=re.search(r"(\d+)/day(\d+)",f).groups(); add(f"{y}-{n}",f"Aoc.Year{y}.Day{n}.main",f,[],W+"/aoc")
if "fmt" in groups: add("fmt","Fmt.Twin.main",None,["--stage","text",W+"/crates/elab/src/std/List.sw"],W+"/tools/fmt")
def go(j):
    name,target,inp,args,cwd=j; t0=time.time()
    try:
        r=subprocess.run(["nice","-n","19",exe,"run","--machine",target]+(["--"]+args if args else []),cwd=cwd,stdin=open(inp) if inp else subprocess.DEVNULL,capture_output=True,text=True,timeout=400,env={**os.environ,"SMALL_RESULTS":"1","STITCHWORT_JOBS":"2"})
        open(f"{out}/{name}.txt","w").write(r.stderr); open(f"{out}/{name}.out","w").write(r.stdout); s=r.returncode
    except subprocess.TimeoutExpired: s="timeout"
    print(name,s,f"{time.time()-t0:.0f}s",flush=True)
keep=os.environ.get("ONLY"); jobs=[j for j in jobs if not keep or j[0] in keep.split(",")]
with ThreadPoolExecutor(3) as ex: list(ex.map(go,jobs))
