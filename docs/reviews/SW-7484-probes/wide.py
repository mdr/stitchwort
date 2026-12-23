# wide.py OUT: loops over records of n fields: one field changed (one), all changed (all),
# one changed with an un-inlined call each turn (call), changed only every 16th turn (rare)
import sys
out=sys.argv[1]
for n in (2,3,5,6,8):
    fs=[f"f{i}" for i in range(n)]
    ty="type R = { "+", ".join(f"{f}: Nat" for f in fs)+" }\n"
    use="r.f0"
    for kind in ("one","all","call","rare"):
        def new(i,f):
            if kind=="all": return f"{f} + left" if i==0 else f"{fs[i-1]}"
            if i==0: return "f0 + 1" if kind!="call" else "(step 1 f0)"
            return f
        vals=[new(i,f) for i,f in enumerate(fs)]
        rec="{ "+", ".join(f"{f} = {v}" for f,v in zip(fs,vals))+" }"
        step="def step: Nat → Nat → Nat\n  | Zero, x => x + 1\n  | Succ k, x => step k (x + 1)\n\n" if kind=="call" else ""
        start="{ "+", ".join(f"{f} = {i+1}" for i,f in enumerate(fs))+" }"
        total=" + ".join(f"r.{f}" for f in fs)
        pat="{ "+", ".join(fs)+" }"
        body=f"match r with\n    | {pat} => loop left {rec}"
        if kind=="rare": body=f"if left % 16 == 0 then (match r with\n    | {pat} => loop left {rec}) else loop left r"
        A=f"def loop: (left: Nat) → R → R\n  | Zero, r => r\n  | Succ left, r => {body}\n\ndef sum (r: R): Nat := {total}\n\n"
        if kind=="rare": bodyb=f"if left % 16 == 0 then loop left "+" ".join(f"({v})" for v in vals)+" else loop left "+" ".join(fs)
        else: bodyb="loop left "+" ".join(f"({v})" for v in vals)
        B="def loop: (left "+" ".join(fs)+": Nat) → R\n  | Zero, "+", ".join(fs)+" => { "+", ".join(fs)+" }\n  | Succ left, "+", ".join(fs)+f" => {bodyb}\n\ndef sum (r: R): Nat := {total}\n\n"
        for v,code,call in (("rec",A,f"loop 20000000 {start}"),("fld",B,"loop 20000000 "+" ".join(str(i+1) for i in range(n)))):
            open(f"{out}/{kind}-{n}-{v}.sw","w").write("import Std (IO, Nat)\n\n"+ty+"\n"+step+code+f'def main(): {{IO}} () := IO.print "${{sum ({call})}}"\n')
