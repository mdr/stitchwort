"""gen4.py FROM TO DIR: gen3.py's programs with the loops made recursion at {Partial} (SW-7582).
Handlers are written for any row, of abilities whose operations answer with constructors, or are
std's State. The loop under each is a tail call, a call that isn't one, two functions calling each
other, through a helper that isn't partial, or over a list of function values; with Fail it catches
on every step, or once around the loop inside the handler, or outside the handler."""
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
    out = ["import Std (Bool, Empty, Fail, IO, List, Nat, Option, Pair, Result, State, Text)", "", "type Rec = { a: Nat, b: Nat, c: Nat }", ""]
    main = ["def main(): {IO, Partial} () :=", "  let n := IO.args().length + 3"]
    for i in range(r.randrange(2, 4)):
        fail = r.random() < .5
        std = r.random() < .3
        if std:
            A = "State Nat"; ops = [("State.get", "()", "Nat")]
            out += [f"def run{i} (prog: () → {{State Nat | e}} Nat): {{e}} Nat :=", f"  let (st, x) := State.run {r.randrange(9)} prog", "  x * 100 + st", ""]
        else:
            A = f"Ab{i}"; ops = [(f"{A}.op{j}", r.choice(["()", "Nat"]), r.choice(W)) for j in range(r.randrange(1, 4))]
            out += [f"ability {A} where"] + [f"  {o.split('.')[1]}: {a} → {{{A}}} {ty}" for o, a, ty in ops] + [""]
            out += [f"def run{i} (prog: () → {{{A} | e}} Nat): {{e}} Nat :=", "  let go: Nat → {e} Nat :=", "    handle prog() with", "      | return x => st => x * 100 + st"]
            for o, a, ty in ops:
                v = r.choice(T[ty]).replace("{s}", "st")
                v = f"({v})" if " " in v and v[0] not in "([{" else v
                out.append(f"      | {o} u, k => st => k {v} {r.choice(['st', 'st', '(st + 1)', '(st * 2 % 1000)'])}")
            out += [f"  go {r.randrange(9)}", ""]
        def body():
            o, a, ty = r.choice(ops)
            b = use(ty, f"{o} {'()' if a == '()' else 'x'}", r)
            if std and r.random() < .7: b = f"(State.modify (s => (s + x + {r.randrange(5)}) % 1000); {b})"
            return b
        # where a failure is caught: 0 not raised, 1 on every step, 2 around the loop, 3 outside the handler
        caught = r.choice([1, 1, 2, 3]) if fail else 0
        def step():
            b = body()
            if not fail: return b
            b = f"(Fail.ensure (x % {r.choice([2, 3, 50])} != 1) \"no ${{x}}\"; {b})"
            if caught != 1: return b
            return f"(match Fail.toResult (() => {b}) with | Ok v => v | Err e => (let x := x + e.length; {body()}))"
        row = f"{A}, Fail, Partial" if caught > 1 else f"{A}, Partial"
        kind = r.randrange(5)
        head = f"def loop{i} (j x: Nat): {{{row}}} Nat :="
        if kind == 0: out += [head, f"  if j == 0 then x else (let x := {step()}; loop{i} (j - 1) (x % 1000))", ""]
        elif kind == 1: out += [head, f"  if j == 0 then x else (let y := loop{i} (j - 1) (x + 1); let x := y % 1000; {step()})", ""]
        elif kind == 2: out += [head, f"  if j == 0 then x else (let x := {step()}; other{i} (j - 1) (x % 1000))", "",
            f"def other{i} (j x: Nat): {{{row}}} Nat :=", f"  if j == 0 then x + 1 else (let x := {step()}; loop{i} (j - 1) (x % 997))", ""]
        elif kind == 3:
            inner = f"{A}, Fail" if caught > 1 else A
            out += [f"def step{i} (x: Nat): {{{inner}}} Nat := {step()}", "", head, f"  if j == 0 then x else loop{i} (j - 1) (step{i} x % 1000)", ""]
        else:
            inner = f"{A}, Fail" if caught > 1 else A
            fs = ", ".join(f"x => {step()}" for _ in range(r.randrange(1, 4)))
            out += [f"def each{i}: List (Nat → {{{inner}}} Nat) → Nat → {{{inner}}} Nat", "  | [], x => x", f"  | [f, ..rest], x => each{i} rest (f x)", "",
                head, f"  if j == 0 then x else loop{i} (j - 1) (each{i} [{fs}] x % 1000)", ""]
        call = f"loop{i} (n + {r.randrange(4)}) n"
        if caught == 2: top = f"run{i} (() => match Fail.toResult (() => {call}) with | Ok v => v | Err e => e.length)"
        elif caught == 3: top = f"match Fail.toResult (() => run{i} (() => {call})) with | Ok v => v | Err e => e.length + 7"
        else: top = f"run{i} (() => {call})"
        out += [f"def top{i} (n: Nat): {{Partial}} Nat := {top}", ""]
        main += [f'  IO.print "${{top{i} n}} ${{top{i} (n + 5)}}"']
    return "\n".join(out + main) + "\n"
a, b, d = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
for s in range(a, b): open(f"{d}/g{s:04}.sw", "w").write(gen(s))
