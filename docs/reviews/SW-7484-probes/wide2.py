# helper: a helper over 24 nodes taking the record whole (rec) or as fields (fld), called twice a turn
# deep: recursion that isn't a tail call
import sys
out=sys.argv[1]
for n in (2,3,5,6,8):
    fs=[f"f{i}" for i in range(n)]
    ty="import Std (IO, Nat)\n\ntype R = { "+", ".join(f"{f}: Nat" for f in fs)+" }\n\n"
    pat="{ "+", ".join(fs)+" }"
    hb="if f0 < k then (if f1 < k + 7 then f0 + 1 else if f1 == k + 9 then f1 + 3 else f0 + k + 2) else if f1 < k then (f1 + f0 + k + 5) % 1000 else if f0 == k * 3 then f1 + 2 else (f0 + k * 3 + 1) % 1000"
    start="{ "+", ".join(f"{f} = {i+1}" for i,f in enumerate(fs))+" }"
    args=" ".join(str(i+1) for i in range(n))
    total=" + ".join(f"r.{f}" for f in fs)
    new=lambda v:"{ "+", ".join([f"f0 = {v}"]+[f"{f} = {f}" for f in fs[1:]])+" }"
    main=lambda c:f'def main(): {{IO}} () := IO.print "${{{c}}}"\n'
    sumd=f"def sum (r: R): Nat := {total}\n\n"
    open(f"{out}/helper-{n}-rec.sw","w").write(ty+f"def helper (k: Nat) (r: R): Nat := match r with\n  | {pat} => {hb}\n\n"
      f"def loop: (left: Nat) → R → R\n  | Zero, r => r\n  | Succ left, r =>\n    let x := helper 5 r + helper 9 r\n    match r with\n      | {pat} => loop left {new('x')}\n\n"+sumd+main(f"sum (loop 20000000 {start})"))
    open(f"{out}/helper-{n}-fld.sw","w").write(ty+f"def helper (k {' '.join(fs)}: Nat): Nat := {hb}\n\n"
      f"def loop: (left {' '.join(fs)}: Nat) → R\n  | Zero, {', '.join(fs)} => {pat}\n  | Succ left, {', '.join(fs)} =>\n    let x := helper 5 {' '.join(fs)} + helper 9 {' '.join(fs)}\n    loop left x {' '.join(fs[1:])}\n\n"+sumd+main(f"sum (loop 20000000 {args})"))
    each="def loop%s\n\ndef many: Nat → Nat → Nat\n  | Zero, t => t\n  | Succ k, t => many k (t + loop 1000 %s)\n\n"
    open(f"{out}/deep-{n}-rec.sw","w").write(ty+each%(f": (left: Nat) → R → Nat\n  | Zero, r => {total}\n  | Succ left, r => match r with\n      | {pat} => loop left {new('f0 + 1')} * 2 % 1000 + f1",start)+main("many 20000 0"))
    open(f"{out}/deep-{n}-fld.sw","w").write(ty+each%(f": (left {' '.join(fs)}: Nat) → Nat\n  | Zero, {', '.join(fs)} => {' + '.join(fs)}\n  | Succ left, {', '.join(fs)} => loop left (f0 + 1) {' '.join(fs[1:])} * 2 % 1000 + f1",args)+main("many 20000 0"))
