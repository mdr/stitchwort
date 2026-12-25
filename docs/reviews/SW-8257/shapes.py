#!/usr/bin/env python3
"""shapes.py K F SEED: a program whose handlers would show it if one were wrongly removed.

Its K abilities (at least 6) are `State Nat`, `Fail`, `Throw Nat` and K-3 of its own that only
stop. In two programs of three one more, `Coin`, is performed by some functions, and its
handler resumes twice (its clause adds both answers up); in one of three `Ask`, which resumes
once. F functions over shuffled rows perform, call one another, and run parts of themselves
under handlers of abilities their own row also has:

  - one ability's handlers nested, each with its own answer;
  - a clause that never resumes, one that resumes twice, one that resumes once;
  - the state's handler inside a catch and a catch inside the state's handler;
  - `Fail` and `Throw` caught in both orders;
  - a clause that performs: the state, or another stop.

`main` runs every function from two states under its row's handlers in a random order and prints
each answer with the state it ended in. The same arguments give the same program.

With `near` as a fourth argument there is no `Coin` or `Ask`, and the state's handler has at most
three catches inside it: what handler removal can take away (SW-8257).
"""
import random
import sys


def program(k, f, seed, near=False):
    r = random.Random(f"{k} {f} {seed}")
    own = k - 3
    coin, ask = r.random() < 0.67 and not near, r.random() < 0.34 and not near
    out = ["namespace Probe", "",
           "import Std (Bool, Empty, Fail, IO, Nat, Pair, State, Text, Throw)", ""]
    for i in range(own):
        out += [f"ability E{i} where", f"  stop{i}: Nat → {{E{i}}} Empty", "",
                f"def caught{i} (tag: Nat) (prog: () → {{E{i} | e}} Nat): {{e}} Nat :=",
                "  handle prog() with",
                "    | return x => x",
                f"    | E{i}.stop{i} n, _ => tag + n", ""]
        # Clauses that perform: the state's operations, or the next stop.
        out += [f"def noted{i} (prog: () → {{E{i}, State Nat | e}} Nat): {{State Nat | e}} Nat :=",
                "  handle prog() with",
                "    | return x => x + 1",
                f"    | E{i}.stop{i} n, _ =>",
                "      State.modify (s => s + n + 1)",
                "      State.get ()", ""]
        j = (i + 1) % own
        out += [f"def turned{i} (prog: () → {{E{i}, E{j} | e}} Nat): {{E{j} | e}} Nat :=",
                "  handle prog() with",
                "    | return x => x",
                f"    | E{i}.stop{i} n, _ => Empty.absurd (E{j}.stop{j} (n + 1))", ""]
    out += ["ability Coin where", "  flip: () → {Coin} Bool", "",
            "def both (prog: () → {Coin | e} Nat): {e} Nat :=",
            "  handle prog() with",
            "    | return x => x",
            "    | Coin.flip _, k =>",
            "      let a := k True",
            "      let b := k False",
            "      (a * 3 + b) % 9973", "",
            "ability Ask where", "  ask: () → {Ask} Nat", "",
            "def told (answer: Nat) (prog: () → {Ask | e} Nat): {e} Nat :=",
            "  handle prog() with",
            "    | return x => x",
            "    | Ask.ask _, k => k answer", ""]

    def under(row, body, inside=False):
        """`body` under one handler of an ability of `row`, which keeps it."""
        a = r.choice(row)
        tag = r.randrange(1, 9) * 1000
        thunk = f"(() => {body})"
        if a == "State Nat":
            return f"State.eval {r.randrange(9)} {thunk}"
        if a == "Fail":
            return f"Fail.orElse {tag} {thunk}"
        if a == "Throw Nat":
            return f"Throw.recover (n => {tag} + n) {thunk}"
        if a == "Coin":
            return f"both {thunk}"
        if a == "Ask":
            return f"told {tag} {thunk}"
        i = int(a[1:])
        how = r.random()
        if inside and how < 0.3 and "State Nat" in row:
            return f"noted{i} {thunk}"
        if inside and how < 0.5 and f"E{(i + 1) % own}" in row:
            return f"turned{i} {thunk}"
        return f"caught{i} {tag} {thunk}"

    def stop(a):
        if a == "Fail":
            return 'Fail.fail "no"'
        if a == "Throw Nat":
            return "Throw.throw s"
        return f"Empty.absurd (E{a[1:]}.stop{a[1:]} s)"

    rows = []
    stops = [f"E{i}" for i in range(own)] + ["Fail", "Throw Nat"]
    for i in range(f):
        # The last functions have every ability, so that long rows are met.
        some = stops if i >= f - 2 else r.sample(stops, r.randrange(len(stops) // 2, len(stops) + 1))
        row = r.sample(some, len(some)) + ["State Nat"]
        if coin and r.random() < 0.5:
            row.append("Coin")
        if ask and r.random() < 0.5:
            row.append("Ask")
        r.shuffle(row)
        callees = [j for j in range(i) if set(rows[j]) <= set(row)]
        rows.append(row)
        out += [f"def f{i}: Nat → {{{', '.join(row)}}} Nat",
                "  | Zero => State.get ()",
                "  | Succ n =>",
                f"    State.modify (s => s + {r.randrange(1, 9)})",
                "    let s := State.get ()"]
        if "Coin" in row:
            out.append(f"    let c := if Coin.flip () then {r.randrange(1, 9)} else 0")
        if "Ask" in row:
            out.append("    let q := Ask.ask ()")
        for a in r.sample(some, min(3, len(some))):
            m = r.choice([3, 5, 7, 11])
            out.append(f"    let _ := if s % {m} == {r.randrange(m)} then {stop(a)} else 0")
        parts = ["s"] + (["c"] if "Coin" in row else []) + (["q"] if "Ask" in row else [])
        for c, j in enumerate(r.sample(callees, min(2, len(callees)))):
            body = f"f{j} n"
            for _ in range(r.randrange(1, 4)):
                body = under(row, body, inside=True)
            out.append(f"    let x{c} := {body}")
            parts.append(f"x{c}")
        body = f"f{i} n"
        for _ in range(r.randrange(3)):
            body = under(row, body, inside=True)
        out += [f"    let y := {body}", f"    ({' + '.join(parts + ['y'])}) % 9973", ""]
    # Recursive, so that the handlers stay in a definition: `STITCHWORT_DUMP_IR` leaves out the
    # entry point and what is inlined into it.
    for i in range(f):
        body = f"f{i} 2"
        order = r.sample(rows[i], len(rows[i]))
        if near:
            order.remove("State Nat")
            order.insert(r.randrange(4), "State Nat")
        for a in order:
            if a == "State Nat":
                # The state it ended in is part of the answer.
                body = ("(match State.run (n * 37 + 3) (() => " + body
                        + ") with | (s, x) => s * 100 + x)")
            else:
                body = under([a], body)
        out += [f"def runs{i}: Nat → {{IO}} ()", "  | Zero => ()", "  | Succ n =>",
                f'    IO.print "f{i} ${{n}}: ${{{body}}}"', f"    runs{i} n", ""]
    out += ["def main(): {IO} () :="] + [f"  runs{i} 2" for i in range(f)]
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    k, f, seed = (int(a) for a in sys.argv[1:4])
    sys.stdout.write(program(k, f, seed, sys.argv[4:] == ["near"]))
