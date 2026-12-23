"""run3.py EXE NAMES ROUNDS PER: least cycles and instructions a turn of each variant (first name is the baseline)."""
import re,subprocess,sys
exe,names,rounds,per=sys.argv[1],["none"]+sys.argv[2].split(),int(sys.argv[3]),float(sys.argv[4])
least={n:[1<<62]*2 for n in names}; out={}
for _ in range(rounds):
    for n in names:
        r=subprocess.run(["/usr/bin/time","-l",exe,n],capture_output=True,text=True,check=True); out[n]=r.stdout.strip()
        for i,w in enumerate(("cycles elapsed","instructions retired")): least[n][i]=min(least[n][i],int(re.search(r"(\d+)\s+"+w,r.stderr)[1]))
for n in names[1:]: print(f"{n:8} {(least[n][0]-least['none'][0])/per:7.1f} cyc {(least[n][1]-least['none'][1])/per:7.0f} ins  {out[n]}")
