#!/usr/bin/env python3
"""rows.py K SEED [FEATURE...]: a program for the review of SW-8257 B.

One loop over K abilities (State Nat and K-1 others that only stop, in a shuffled order), run
under all their handlers from many states, so that each stop is met on some run. Every handler
answers with its own tag, so an operation in the wrong handler prints another number, and every
state is printed. Each FEATURE puts one more shape into the loop's body or its run:

  same      an ability with a type, `Halt`, at Nat and at Text, their handlers nested (a written
            row, or a row variable's, may name an ability once: `E-DUPLICATE`)
  states    `State Text` handlers nested in the state's, and `State Nat`'s inside itself, also
            round the loop's call of itself
  own       a clause that performs the operation it handles, so its handler's row has it twice
  generic   a handler inside a function generic in its row, called at the wide row
  middle    the row variable stands for abilities before and after the handled ones
  library   operations in callbacks of List.foldLeft and List.map
  cross     Fail and Throw thrown through several handlers, of others and of their own
  coin      a clause that resumes twice, round the state (inside the loop)
  kept      a clause that returns its resumption, resumed twice later (inside the loop)
  counter   a state handler of the program's own, beside the library's
  answer    a clause that performs the state's operations
  outside   the state's handler outside up to three catches (otherwise it is innermost)
  partial   the loop recurses without a measure, so its row has Partial too
  value     the loop's step passed as a function value
"""
import random
import sys

ALL = ["same", "states", "own", "generic", "middle", "library", "cross", "coin", "kept",
       "counter", "answer", "outside", "value"]


def program(k, seed, features):
    r = random.Random(f"{k} {seed} {' '.join(sorted(features))}")
    on = set(features).__contains__
    out = ["namespace Probe", "",
           "import Std (Bool, Empty, Fail, IO, List, Nat, Option, Pair, State, Text, Throw)", ""]
    special = []
    if on("same"):
        special += ["Halt Nat"]
    if on("cross"):
        special += ["Fail", "Throw Nat"]
    more = (["Count"] if on("counter") else [])
    own = max(2, k - 1 - len(special) - len(more))
    stops = [f"E{i}" for i in range(own)] + special
    r.shuffle(stops)
    for i in range(own):
        out += [f"ability E{i} where", f"  stop{i}: Nat → {{E{i}}} Empty", "",
                f"def caught{i} (tag: Nat) (prog: () → {{E{i} | e}} Nat): {{e}} Nat :=",
                "  handle prog() with",
                "    | return x => x",
                f"    | E{i}.stop{i} n, _ => tag + n", ""]
    out += ["ability Halt (a: Type) where", "  halt: a → {Halt a} Empty", "",
            "def haltedN (tag: Nat) (prog: () → {Halt Nat | e} Nat): {e} Nat :=",
            "  handle prog() with", "    | return x => x", "    | Halt.halt n, _ => tag + n", "",
            "def haltedT (tag: Nat) (prog: () → {Halt Text | e} Nat): {e} Nat :=",
            "  handle prog() with", "    | return x => x",
            "    | Halt.halt t, _ => tag + 10 * t.length", "",
            "ability Coin where", "  flip: () → {Coin} Bool", "",
            "def both (prog: () → {Coin | e} Nat): {e} Nat :=",
            "  handle prog() with", "    | return x => x", "    | Coin.flip _, k =>",
            "      let a := k True", "      let b := k False", "      a * 3 + b", "",
            "ability Ask where", "  ask: () → {Ask} Nat", "",
            "type Paused =", "  | Finished (answer: Nat)", "  | Waiting (next: Nat → Nat)", "",
            "def Paused.step: Paused → Nat → Nat", "  | Finished a, _ => a",
            "  | Waiting f, n => f n + 2 * f (n + 1)", "",
            "def paused (prog: () → {Ask} Nat): Paused :=",
            "  handle prog() with", "    | return x => Finished x",
            "    | Ask.ask _, k => Waiting (n => (k n).step (n + 1))", "",
            "def Paused.twice: Paused → Nat", "  | Finished a => a",
            "  | Waiting f => f 5 * 100 + f 6", "",
            "ability Count where", "  next: () → {Count} Nat", "",
            "def counted (start: Nat) (prog: () → {Count | e} Nat): {e} Nat :=",
            "  let go: Nat → {e} Nat :=", "    handle prog() with",
            "      | return x => s => x * 10 + s", "      | Count.next _, k => s => k s (s + 1)",
            "  go start", ""]
    a, b, c = (r.randrange(own) for _ in range(3))
    # The ability handled is performed again by its clause.
    out += [f"def again (prog: () → {{E{a} | e}} Nat): {{E{a} | e}} Nat :=",
            "  handle prog() with", "    | return x => x + 1",
            f"    | E{a}.stop{a} n, _ => Empty.absurd (E{a}.stop{a} (n + 50))", "",
            # A handler in a function generic in its row, whose own code performs too.
            f"def guarded (tag: Nat) (prog: () → {{E{b}, State Nat | e}} Nat): {{State Nat | e}} Nat :=",
            "  State.modify (s => s + 1)",
            f"  let x := caught{b} tag (() => prog () + State.get ())",
            "  State.modify (s => s + 1)",
            "  x + State.get ()", "",
            f"def around (prog: () → {{e}} Nat): {{E{b}, State Nat | e}} Nat :=",
            "  let x := prog ()",
            f"  if x % 5 == 3 then Empty.absurd (E{b}.stop{b} x) else",
            "    State.modify (s => s + x % 3)",
            "    x + State.get ()", "",
            f"def noted (prog: () → {{E{c}, State Nat | e}} Nat): {{State Nat | e}} Nat :=",
            "  handle prog() with", "    | return x => x",
            f"    | E{c}.stop{c} n, _ =>", "      State.modify (s => s + n + 1)",
            "      State.get () + 7", ""]
    out += ["def textual (init: Text) (prog: () → {State Text | e} Nat): {State Nat | e} Nat :=",
            "  let done := State.run init prog",
            "  State.modify (s => s + done.fst.length)",
            "  done.snd * 10 + done.fst.length", "",
            "def bumped (prog: () → {e} Nat): {State Text | e} Nat :=",
            '  State.modify (t => "${t}x")', "  let n := prog ()",
            '  State.modify (t => "${t}yy")', "  n + (State.get ()).length", "",
            "def around0 (prog: () → {e} Nat): {State Text | e} Nat :=",
            '  State.modify (t => "${t}abc")', "  bumped prog", "",
            # The same ability with two types, the inner through a row variable.
            "def haltT (n: Nat) (prog: () → {e} Nat): {Halt Text | e} Nat :=",
            '  if n % 3 == 0 then Empty.absurd (Halt.halt "abc") else prog () + 1', "",
            "def haltN (n: Nat) (prog: () → {e} Nat): {Halt Nat | e} Nat :=",
            "  if n % 4 == 0 then Empty.absurd (Halt.halt n) else prog () + 2", ""]
    row = stops + ["State Nat"] + more
    r.shuffle(row)
    rows = ", ".join(row)

    def stop(x, v="s"):
        if x == "Fail":
            return f'Fail.fail "f${{{v}}}"'
        if x == "Throw Nat":
            return f"Throw.throw {v}"
        if x == "Halt Nat":
            return f"Empty.absurd (Halt.halt {v})"
        return f"Empty.absurd (E{x[1:]}.stop{x[1:]} {v})"

    def under(x, body, tag):
        thunk = f"(() => {body})"
        return {"Fail": f"Fail.recover (t => {tag} + t.length) {thunk}",
                "Throw Nat": f"Throw.recover (n => {tag} + n) {thunk}",
                "Halt Nat": f"haltedN {tag} {thunk}",
                "Count": f"counted {tag % 7} {thunk}",
                }.get(x) or f"caught{x[1:]} {tag} {thunk}"

    if on("value"):
        out += [f"def through (f: Nat → {{{rows}}} Nat) (n: Nat): {{{rows}}} Nat :=",
                "  let x := f n", "  State.modify (s => s + x % 2)", "  x + f (n + 1)", ""]
    out += ([f"def loop (m: Nat) (acc: Nat): {{{rows}, Partial}} Nat :=",
             "  if m == 0 then acc + State.get () else", "    let n := m - 1"] if on("partial") else
            [f"def loop: Nat → Nat → {{{rows}}} Nat", "  | Zero, acc => acc + State.get ()",
             "  | Succ n, acc =>"]) + [
            f"    State.modify ((s: Nat) => s + {r.choice([1, 2, 3])})", "    let s: Nat := State.get ()"]
    m = 4 * len(stops) + 3
    for i, x in enumerate(stops):
        out.append(f"    let _ := if s % {m} == {i} then {stop(x)} else 0")
    parts = ["acc", "s"]

    def let(name, body):
        out.append(f"    let {name} := {body}")
        parts.append(name)

    if on("same"):
        t = r.choice([x for x in stops if x != "Halt Nat"])
        let("sa", f"haltedT 700 (() => haltT s (() => if s % {m} == {len(stops) + 4} then {stop(t)} else s))")
        let("sb", "haltedN 800 (() => haltN s (() => haltedT 700 (() => haltT (s + 1) (() => "
                  "s * 2))))")
    if on("states"):
        let("v", "State.eval (s + 1) (() => State.modify ((q: Nat) => q * 2); State.get ())")
        t = r.choice(stops)
        # States of other types, nested, round a call back into this row.
        let("w", 'textual "ab" (() => around0 (() => if s % 4 == 3 then ' + stop(t) + ' else s))')
        # The same ability's handler inside itself, round the whole row.
        let("u", f"State.eval (n + {r.randrange(9)}) (() => loop n (s % 7))")
    if on("counter"):
        let("cn", "Count.next () + Count.next ()")
    if on("own"):
        let("ow", f"caught{a} 300 (() => again (() => if s % 3 == 0 then {stop(f'E{a}')} else s))")
        let("oa", f"again (() => if s % {m} == {len(stops)} then {stop(f'E{a}')} else 2)")
    if on("generic"):
        t = r.choice(stops)
        let("ge", f"guarded 400 (() => if s % 4 == 1 then {stop(f'E{b}')} else "
                  f"if s % {m} == {len(stops) + 1} then {stop(t)} else s)")
        let("gr", f"guarded 450 (() => loop n (s % 5))")
    if on("middle"):
        t = r.choice([x for x in stops if x != f"E{b}"])
        let("mi", f"caught{b} 500 (() => around (() => if s % {m} == {len(stops) + 2} then {stop(t)} "
                  "else s + 1))")
    if on("library"):
        t, t2 = r.choice(stops), r.choice(stops)
        let("li", "List.foldLeft [1, 2, 3] 0 (x y => State.modify ((q: Nat) => q + y); "
                  f"if x + s == {r.randrange(20, 40)} then {stop(t)} else x + State.get ())")
        let("lm", "(List.map [4, 5] (y => State.modify ((q: Nat) => q + 1); "
                  f"if y + s == {r.randrange(15, 40)} then {stop(t2, 'y')} else y * State.get ())).sum")
    if on("cross"):
        x, y = stops[0], stops[-1]
        inner = f"if s % 6 == 1 then {stop('Fail')} else if s % 6 == 4 then {stop('Throw Nat')} else s"
        for i, h in enumerate([x, "Fail", y] if r.random() < 0.5 else ["Throw Nat", x, y]):
            inner = under(h, inner, 600 + 10 * i)
        let("cr", inner)
        let("cs", under(r.choice(stops), under(r.choice(stops), "loop n (s % 3)", 660), 670))
    if on("coin"):
        let("co", "both (() => let h := if Coin.flip () then 1 else 2; State.modify ((q: Nat) => q + h); "
                  f"if s % {m} == {len(stops) + 3} then {stop(r.choice(stops))} else h * State.get ())")
        let("cl", "both (() => (if Coin.flip () then 1 else 2) + loop n 1)")
    if on("kept"):
        let("ke", "(paused (() => s + Ask.ask () * Ask.ask ())).twice")
    if on("answer"):
        let("an", f"noted (() => if s % 5 == 2 then {stop(f'E{c}')} else s)")
        let("al", "noted (() => loop n 2)")
    if on("value"):
        out += ["    let next := loop n (( " + " + ".join(parts) + ") % 9973)",
                f"    next + through (x => if x + s == {r.randrange(10, 60)} then {stop(r.choice(stops))} "
                "else x + State.get ()) s", ""]
    else:
        out += ["    loop n ((" + " + ".join(parts) + ") % 9973)", ""]
    order = [x for x in row if x != "State Nat"]
    r.shuffle(order)
    order.insert(r.randrange(1, 4) if on("outside") else 0, "State Nat")
    body = "loop 3 0"
    for i, x in enumerate(order):
        if x == "State Nat":
            body = f"(match State.run start (() => {body}) with | (s, x) => s * 100000 + x)"
        else:
            body = under(x, body, 10000 * (i + 1))
    out += ["def runs: Nat → {IO, Partial} ()" if on("partial") else "def runs: Nat → {IO} ()", "  | Zero => ()", "  | Succ start =>",
            f'    IO.print "${{start}}: ${{{body}}}"', "    runs start", "",
            "def main(): {IO, Partial} () := runs 40" if on("partial") else "def main(): {IO} () := runs 40"]
    return "\n".join(out) + "\n"


if __name__ == "__main__":
    sys.stdout.write(program(int(sys.argv[1]), int(sys.argv[2]),
                             ALL if sys.argv[3:] == ["all"] else sys.argv[3:]))
