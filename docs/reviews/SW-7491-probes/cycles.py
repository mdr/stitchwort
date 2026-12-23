"""cycles.py ROUNDS SET: runs a set's built programs turn about and prints each one's least cycles and
instructions. S is m.sh's scratch folder; sets: disk, dij, list. `list` prints figures an element, over
list-cost's 'none'."""
import os, re, subprocess, sys
S = os.environ["S"]; W = os.environ["W"]
MAIN = "/Users/agent/repos/mdr/stitchwort/target/compare/inputs/"
rounds, kind = int(sys.argv[1]), sys.argv[2]
if kind == "disk": runs = [(n, [f"{S}/exe-{n}"], MAIN + "disk.txt") for n in ("disk-nat", "disk-d0", "disk-l1", "disk-l2", "disk-l3", "disk-d1")]
elif kind == "dij": runs = [(n, [f"{S}/exe-{n}"], W + "/aoc/inputs/2021/day15.txt") for n in ("dij-nat", "dij-m0", "dij-l1", "dij-m2", "dij-l2", "dij-l3", "dij-l4", "dij-m3")]
else: runs = [(v, [f"{S}/exe-list-cost", v], os.devnull) for v in
  "none walk sumBy map-sum map-map-fused map-map-sum filter-fused filter-sum own-fused own fresh-fused fresh-map-sum map-fold tolist-fold".split()]
least = {n: [1 << 62, 1 << 62] for n, _, _ in runs}
for _ in range(rounds):
    for name, command, source in runs:
        with open(source) as stdin:
            text = subprocess.run(["/usr/bin/time", "-l", *command], stdin=stdin, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True, check=True).stderr
        for i, what in enumerate(("cycles elapsed", "instructions retired")):
            least[name][i] = min(least[name][i], int(re.search(r"(\d+)\s+" + what, text)[1]))
print("load", os.getloadavg())
base = least[runs[0][0]]
for name, (cycles, instructions) in least.items():
    if kind == "list": print(f"{name:16} {(cycles - base[0]) / 2e7:7.1f} cycles {(instructions - base[1]) / 2e7:7.1f} instructions an element")
    else: print(f"{name:16} {cycles / 1e9:7.3f} G cycles {100 * (cycles / base[0] - 1):+6.1f}%   {instructions / 1e9:7.3f} G instructions {100 * (instructions / base[1] - 1):+6.1f}%")
