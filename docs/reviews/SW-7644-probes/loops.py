# loops.py NLOOPS NEST DEPTH > file: NLOOPS loops, each a nest of NEST small helpers
# (deep_nest of crates/native/tests/it/large.rs), then plain recursion DEPTH deep.
import sys
nl, nest_n, depth = map(int, sys.argv[1:4])
out = ["import Std (List)", "",
 "def unless (b: Bool) (f: () → Nat): Nat := if b then 1 else f ()", "",
 "def deep (n: Nat): Nat := match n with\n  | 0 => 0\n  | Succ m =>\n    let r := deep m\n    if r % 3 == 0 then r + 2 else r + 1", ""]
for l in range(nl):
    nest = str(9 + l)
    for i in range(nest_n):
        nest = f"{i % 5} + unless (j == {i} || n == {i + 9 + l}) (u => {nest})"
    out += [f"def loop{l} (i n acc: Nat): Nat := match i with\n  | 0 => acc\n  | Succ j => loop{l} j n (acc + {nest})", ""]
calls = " + ".join(f"loop{l} (z + 3000) (z + 3) {l}" for l in range(nl))
out.append("def main(): {IO} () :=\n  let z := IO.readAll().length\n" f"  IO.print \"${{{calls}}} ${{deep (z + {depth})}}\"")
print("\n".join(out))
