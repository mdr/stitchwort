# stack.py NBIG LETS OUTER INNER > file: OUTER levels of plain recursion, then NBIG
# large functions nested in each other (each LETS live values across the call),
# then INNER levels of plain recursion at the bottom.
import sys
nbig, lets, outer, inner = map(int, sys.argv[1:5])
out = ["import Std (List)", "",
 "def deep (n: Nat): Nat := match n with\n  | 0 => 0\n  | Succ m =>\n    let r := deep m\n    if r % 3 == 0 then r + 2 else r + 1", ""]
for b in range(nbig - 1, -1, -1):
    out.append(f"def big{b} (n d: Nat): Nat :=")
    out.append(f"  let a0 := n + {b + 1}")
    for i in range(1, lets):
        out.append(f"  let a{i} := a{i-1} * 3 + n + {i}")
    call = f"big{b+1} (a{lets-1} + n) d" if b + 1 < nbig else "deep d"
    out.append(f"  let r := {call}")
    out.append("  r + " + " + ".join(f"a{i}" for i in range(lets)))
    out.append("")
out.append("def outer (k n d: Nat): Nat := match k with\n  | 0 => big0 n d\n  | Succ j =>\n    let r := outer j n d\n    if r % 3 == 0 then r + 2 else r + 1")
out.append("")
out.append("def main(): {IO} () :=\n  let z := IO.readAll().length\n"
           f"  IO.print \"${{outer (z + {outer}) (z + 3) (z + {inner})}}\"")
print("\n".join(out))
