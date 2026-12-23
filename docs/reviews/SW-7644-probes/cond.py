# cond.py NLOOPS PARTS DEPTH > file: NLOOPS loops, each testing a condition of PARTS (a && b) parts, then recursion DEPTH deep
import sys
nl, parts, depth = map(int, sys.argv[1:4])
out = ["import Std (List)", "",
 "def deep (n: Nat): Nat := match n with\n  | 0 => 0\n  | Succ m =>\n    let r := deep m\n    if r % 3 == 0 then r + 2 else r + 1", ""]
for l in range(nl):
    c = " || ".join(f"(j == {i * 7 + l} && n + acc == {i + 9})" for i in range(parts))
    out += [f"def loop{l} (i n acc: Nat): Nat := match i with\n  | 0 => acc\n  | Succ j => if {c} then loop{l} j n (acc + 2) else loop{l} j n (acc + 1)", ""]
calls = " + ".join(f"loop{l} (z + 30000) (z + 3) {l}" for l in range(nl))
out.append("def main(): {IO} () :=\n  let z := IO.readAll().length\n" f"  IO.print \"${{{calls}}} ${{deep (z + {depth})}}\"")
print("\n".join(out))
