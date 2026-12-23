# rand.py SEED > file: a random program with one or two large functions: long
# runs of lets over numbers (some growing big), pairs and lists used more than
# once, arrays, calls of small helpers, in a straight line or in a loop's turn.
import random, sys
rng = random.Random(int(sys.argv[1]))
out = ["import Std (List, Array)", "",
 "def deep (n: Nat): Nat := match n with\n  | 0 => 0\n  | Succ m =>\n    let r := deep m\n    if r % 3 == 0 then r + 2 else r + 1", "",
 "def mix (a b: Nat): Nat := match a with\n  | 0 => b\n  | Succ m => if b % 2 == 0 then mix m (b / 2 + 3) else mix m (b * 2 + 1)", "",
 "def unless (b: Bool) (f: () → Nat): Nat := if b then 1 else f ()", ""]

def lets(ind, seeds, n, calls):
    names = list(seeds); pairs = []; lines = []; mults = 0
    for i in range(n):
        j, k = rng.choice(names), rng.choice(names)
        kind = rng.choices(["lin", "mul", "if", "pair", "use", "call", "arr", "unless"],
                           [50, 2, 4, 6, 8, calls, 2, 3])[0]
        if kind == "mul" and mults < 9:
            mults += 1; e = f"{j} * {k} + {i}"
        elif kind == "if":
            e = f"if {j} % 2 == 0 then {k} + 1 else {j} * 2"
        elif kind == "pair":
            pairs.append(f"p{i}"); lines.append(f"{ind}let p{i} := ({j}, [{k}, {j}, {k} + 1])")
            e = f"{j} + {i}"
        elif kind == "use" and pairs:
            p = rng.choice(pairs); e = f"{p}.fst + {p}.snd.length + {k}"
        elif kind == "call":
            e = rng.choice([f"mix ({j} % 50) {k}", f"deep ({j} % 40) + {k}"])
        elif kind == "arr":
            e = f"(Array.replicate ({j} % 5 + 1) {k}).toList.length + {k}"
        elif kind == "unless":
            e = f"unless ({j} == {i} || {k} == {i + 7}) (u => {k} + {rng.choice(names)})"
        else:
            e = f"{j} * {rng.randint(1, 3)} + {k} + {i}"
        lines.append(f"{ind}let a{i} := {e}"); names.append(f"a{i}")
    total = " + ".join(names[len(seeds):][-rng.randint(20, 60):])
    tail = "".join(f" + {p}.snd.length" for p in pairs[-5:])
    return lines, total + tail

shape = rng.choice(["line", "loop", "two"])
n = rng.randint(70, 260)
if shape == "loop":
    body, total = lets("    ", ["j", "n", "acc"], n, 1)
    out += ["def loop (i n acc: Nat): Nat := match i with\n  | 0 => acc\n  | Succ j =>"] + body
    out += [f"    loop j n (({total}) % 1000000007)", ""]
    call = f"loop (z + {rng.randint(3, 40)}) (z + 3) 1"
else:
    call = "big0 (z + 3) (z + 5)"
    if shape == "two":
        body, total = lets("  ", ["n", "d"], rng.randint(70, 200), 2)
        out += ["def big1 (n d: Nat): Nat :="] + body + [f"  {total}", ""]
    body, total = lets("  ", ["n", "d"], n, 2)
    out += ["def big0 (n d: Nat): Nat :="] + body
    out += [f"  {total}" + (" + big1 (a3 % 97) d" if shape == "two" else ""), ""]
out.append("def main(): {IO} () :=\n  let z := IO.readAll().length\n" f"  IO.print \"${{{call}}}\"")
print("\n".join(out))
