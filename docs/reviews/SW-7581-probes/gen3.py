"""gen3.py: gen2.py with catches added (SW-7581): around the loop inside the state handler,
on every step, nested, and outside as before. Programs with several state handlers of abilities whose operations answer with
constructors, and lists of function values of each row: what gen.py lacked."""
import random, sys
W = ["()", "()", "Option Nat", "Pair Nat Nat", "Pair Nat Nat", "Rec", "Rec", "Nat", "List Nat", "Bool"]
T = {"()": ["()"], "Nat": ["{s}", "5", "({s} + 1)"], "Option Nat": ["None", "Some {s}", "Some 4"],
     "Pair Nat Nat": ["({s}, 7)", "(1, 2)"], "List Nat": ["[]", "[{s}, 2]"], "Bool": ["True", "({s} < 6)"],
     "Rec": ["{ a = {s}, b = 1, c = 2 }", "{ a = 9, b = {s}, c = 3 }"]}
def use(ty, call, r):
    k = r.randrange(1, 9)
    return {"()": f"({call}; x + {k})", "Nat": f"(({call}) * {k} + x)",
      "Option Nat": f"(match {call} with | None => x + {k} | Some y => y + x)",
      "Pair Nat Nat": f"(let (w, h) := {call}; w * h + x + {k})",
      "List Nat": f"(match {call} with | [] => x * {k} | [y, ..ys] => y + ys.length + x)",
      "Bool": f"(if {call} then x + {k} else x)",
      "Rec": f"(match {call} with | {{ a, b, c }} => a + b * x + c)"}[ty]
def gen(seed):
    r = random.Random(seed)
    out = ["import Std (Bool, Empty, Fail, IO, List, Nat, Option, Pair, Result, Text)", "", "type Rec = { a: Nat, b: Nat, c: Nat }", ""]
    main = ["def main(): {IO} () :=", "  let n := IO.args().length + 2"]
    par = r.random() < .4
    if par: out += ["ability Cell (s: Type) where", "  look: () → {Cell s} s", ""]
    for i in range(r.randrange(2, 5)):
        fail = r.random() < .5
        if par and r.random() < .6:
            ty = r.choice(W); A = f"Cell ({ty})" if " " in ty else f"Cell {ty}"; ops = [("Cell.look", "()", ty)]
        else:
            A = f"Ab{i}"; ops = [(f"{A}.op{j}", r.choice(["()", "Nat"]), r.choice(W)) for j in range(r.randrange(1, 4))]
            out += [f"ability {A} where"] + [f"  {o.split('.')[1]}: {a} → {{{A}}} {ty}" for o, a, ty in ops] + [""]
        row, tail = (f"{A}, Fail", "{Fail} ") if fail else (A, "")
        out += [f"def run{i} (prog: () → {{{row}}} Nat): {tail}Nat :=", f"  let go: Nat → {tail}Nat :=", "    handle prog() with", "      | return x => st => x * 100 + st"]
        for o, a, ty in ops:
            v = r.choice(T[ty]).replace("{s}", "st")
            v = f"({v})" if " " in v and v[0] not in "([{" else v
            out.append(f"      | {o} u, k => st => k {v} {r.choice(['st', 'st', '(st + 1)', '(st * 2)'])}")
        out += [f"  go {r.randrange(9)}", "", f"def each{i}: List (Nat → {{{row}}} Nat) → Nat → {{{row}}} Nat", "  | [], x => x", f"  | [f, ..rest], x => each{i} rest (f x)", ""]
        fs = []
        for _ in range(r.randrange(1, 4)):
            o, a, ty = r.choice(ops)
            b = use(ty, f"{o} {'()' if a == '()' else 'x'}", r)
            if fail and r.random() < .5: b = f"(Fail.ensure (x % {r.choice([2, 3, 50])} != 1) \"no ${{x}}\"; {b})"
            fs.append(f"x => {b}")
        c = f"run{i} (() => each{i} [{', '.join(fs)}] n)"
        if fail:
            o, a, ty = r.choice(ops); after = use(ty, f"{o} {'()' if a == '()' else 'x'}", r)
            out += [f"def in{i} (prog: () → {{{A}}} Nat): Nat :=", f"  let go: Nat → Nat :=", "    handle prog() with", "      | return x => st => x * 100 + st"]
            for o, a, ty in ops:
                v = r.choice(T[ty]).replace("{s}", "st")
                v = f"({v})" if " " in v and v[0] not in "([{" else v
                out.append(f"      | {o} u, k => st => k {v} {r.choice(['st', '(st + 1)', '(st * 2)'])}")
            out += [f"  go {r.randrange(9)}", "",
                f"def step{i}: List (Nat → {{{row}}} Nat) → Nat → {{{A}}} Nat", "  | [], x => x",
                f"  | [f, ..rest], x => step{i} rest (match Fail.toResult (() => f x) with | Ok v => v | Err e => (let x := x + e.length; {after}))", ""]
            lst = f"[{', '.join(fs)}]"
            kind = r.randrange(4)
            if kind == 0: inner = f"match Fail.toResult (() => each{i} {lst} n) with | Ok x => {after} | Err e => (let x := e.length; {after})"
            elif kind == 1: inner = f"step{i} {lst} n"
            elif kind == 2: inner = f"match Fail.toResult (() => (match Fail.toResult (() => each{i} {lst} n) with | Ok v => each{i} {lst} (v + 1) | Err e => Fail.fail \"again ${{e}}\")) with | Ok x => {after} | Err e => e.length"
            else: inner = f"(let x := step{i} {lst} n; match Fail.toResult (() => each{i} {lst} x) with | Ok v => v | Err e => {after})"
            main += [f'  IO.print "in ${{in{i} (() => {inner})}}"']
        if fail: main += [f"  match Fail.toResult (() => {c}) with", f'    | Ok v => IO.print "ok ${{v}}"', f'    | Err e => IO.print "err ${{e}}"']
        else: main += [f'  IO.print "${{{c}}}"']
    return "\n".join(out + main) + "\n"
a, b, d = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
for s in range(a, b): open(f"{d}/g{s:04}.sw", "w").write(gen(s))
