import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from lib import exchange
port = int(open(sys.argv[1]).read()); ours = {r["case"]: r for r in json.load(open("cases/results.json"))}
for f in sorted(os.listdir("cases")):
    if not f.endswith(".bin") or f[:2] >= "70": continue
    name = f[:-4]; st, cl, raw, secs, h = exchange(port, open("cases/" + f, "rb").read(), wait=2)
    o = ours[name]["status"]
    print("%-36s ours %-5s nginx %-5s %s" % (name, o, st, "" if o == st else "DIFFERS"), flush=True)
