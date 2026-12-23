"""summ.py DIR: the share of cells and calls that are small results the immediate caller takes apart."""
import glob,re,sys,os
from collections import Counter
rows=[]; T=Counter()
for f in sorted(glob.glob(sys.argv[1]+"/*.txt")):
    t=open(f).read(); m=re.search(r"SR total cells (\d+) new (\d+) reused (\d+) runtime (\d+) calls (\d+)",t)
    if not m: print("no report",f); continue
    cells,new,re_,rt,calls=map(int,m.groups()); h,tl=map(int,re.search(r"SR hops (\d+) tailed (\d+)",t).groups())
    c=Counter(); ty=Counter()
    for l in t.splitlines():
        p=l.split("\t")
        if p[0]=="SR ret":
            n=int(p[1]); op=p[3].startswith("opened"); 
            if p[3] in("opened","opened, cell reused"):
                c["open"]+=n; c["known" if p[4].startswith("known") else "fv"]+=n; c["always" if "always" in p[4] else "x"]+=n
                if "reused" in p[3]: c["tok"]+=n
                ty[p[2]]+=n; T[p[2]]+=n
            elif p[3]=="opened by a function it is passed to": c["pass"]+=n
            else: c[p[3][:4]]+=n
        if p[0]=="SR prim" and p[3].startswith("opened"): c["prim"]+=int(p[1])
    rows.append((os.path.basename(f)[:-4],cells,calls,c,ty,h,tl))
print(f"{'program':22} cells(M) calls(M) | open%cells known always-made cell-reused passed-on kept | open%calls | hops% tail% | types")
for n,cells,calls,c,ty,h,tl in sorted(rows,key=lambda r:-r[3]["open"]/r[1]):
    q=lambda k:100*c[k]/cells
    print(f"{n:22} {cells/1e6:7.1f} {calls/1e6:7.1f} | {q('open'):5.1f} {q('known'):5.1f} {q('always'):5.1f} {q('tok'):5.1f} {q('pass'):5.1f} {q('kept'):5.1f} | {100*c['open']/calls:5.1f} | {100*h/cells:4.1f} {100*tl/cells:4.1f} | "+", ".join(f"{k} {100*v/cells:.0f}" for k,v in ty.most_common(3)))
print(T.most_common(12))
