"""params.py OUT: loops over a record of 3 or 8 fields that also carry other numbers, so that the copy
taking the fields has 9 to 16 parameters in all: `loop-R-N.sw`; and the same with a helper given the
record and the numbers twice a turn, so that it stays a call, whose copy has N parameters: `call-R-N.sw`, where
the helper adds up all the numbers, and `few-R-N.sw`, where it adds up three.
Build each with STITCHWORT_LOOP_RECORDS 0 and 1; 20 million turns, or 5 million with a helper."""
import sys
out = sys.argv[1]
for r in (3, 8):
    fs = [f"f{i}" for i in range(r)]
    ty = "type R = { " + ", ".join(f"{f}: Nat" for f in fs) + " }\n"
    pat = "{ " + ", ".join(fs) + " }"
    start = "{ " + ", ".join(f"{f} = {i + 1}" for i, f in enumerate(fs)) + " }"
    total = " + ".join(f"r.{f}" for f in fs)
    for n in range(9, 17):
        for kind in ("loop", "call", "few"):
            count = n - r - (1 if kind == "loop" else 0)
            ks = [f"k{i}" for i in range(count)]
            names, typed = " ".join(ks), (" (" + " ".join(ks) + ": Nat)" if ks else "")
            turned = " ".join(ks[1:] + ks[:1])
            arrows, commas = "Nat → " * count, "".join(k + ", " for k in ks)
            first = "(k0 + left) % 1000" if ks else "left"
            if kind == "loop":
                helper, value = "", "f0 + " + (ks[0] if ks else "1")
            else:
                sums = " + ".join(["f0"] + (ks if kind == "call" else ks[:3]))
                helper = (f"def help{typed} (r: R): Nat := match r with\n  | {pat} =>\n"
                          f"    if f0 < {fs[-1]} then (if f1 < f0 then f0 + 1 else f1 + 2)\n"
                          f"    else if f1 < {fs[-1]} then ({sums}) % 1000\n    else (f1 + {sums}) % 1000\n\n")
                value = f"help {names} r + help {turned} r"
            record = "{ " + ", ".join([f"f0 = {value}"] + [f"{f} = {f}" for f in fs[1:]]) + " }"
            loop = (f"def loop: (left: Nat) → {arrows}R → R\n  | Zero, {commas}r => r\n"
                    f"  | Succ left, {commas}r => match r with\n    | {pat} => loop left {turned} {record}\n\n")
            turns = 20000000 if kind == "loop" else 5000000
            args = " ".join(str(i + 1) for i in range(count))
            open(f"{out}/{kind}-{r}-{n}.sw", "w").write(
                f"import Std (IO, Nat)\n\n{ty}\n{helper}{loop}def sum (r: R): Nat := {total}\n\n"
                f'def main(): {{IO}} () := IO.print "${{sum (loop {turns} {args} {start})}}"\n')
