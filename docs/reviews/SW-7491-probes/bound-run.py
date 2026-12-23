"""bound-run.py ROUNDS: least cycles and instructions an element walked (25 x 200,000), list then joined, of
exe-bound in S; checks that both print the same."""
import os, re, subprocess, sys
S = os.environ["S"]; names = ["none"] + open(S + "/bound.txt").read().split()
least = {n: [1 << 62] * 2 for n in names}; out = {}
for _ in range(int(sys.argv[1])):
    for n in names:
        run = subprocess.run(["/usr/bin/time", "-l", S + "/exe-bound", n], capture_output=True, text=True, check=True); out[n] = run.stdout
        for i, what in enumerate(("cycles elapsed", "instructions retired")): least[n][i] = min(least[n][i], int(re.search(r"(\d+)\s+" + what, run.stderr)[1]))
print("load", os.getloadavg()); print("kind-A-C   cycles list joined saved | instructions list joined saved")
for n in names[1::2]:
    j = n[:-1] + "j"; assert out[n] == out[j], n
    (a, b), (c, d) = [[(least[m][i] - least["none"][i]) / 5e6 for i in (0, 1)] for m in (n, j)]
    print(f"{n[:-2]:10} {a:6.1f} {c:6.1f} {a - c:+6.1f} | {b:6.0f} {d:6.0f} {b - d:+6.0f}")
