#!/usr/bin/env python3
"""Random loops over records, run with STITCHWORT_LOOP_RECORDS on and off.

Each program has several self-recursive loops that rebuild a record every
turn (docs/proposals/loop-records.md), with helpers that take it apart,
branches, shadowed names, nested records, lists, arrays and functions in
fields, a second record, and starts the caller keeps. The pass must change
nothing that is printed: natively and on the machine, on and off, all four
runs must agree.

    dev/fuzz-loop-records.py --seed 1 --count 100 --out DIR
    dev/fuzz-loop-records.py --seed 1 --count 100 --out DIR --only-write

Runs `target/release/stitchwort` (or --bin). Programs that differ stay in
DIR, with what each run said; the others are deleted unless --only-write.
"""
import argparse, collections, os, random, re, subprocess, sys

FIELD_TYPES = ["Nat"] * 6 + ["List Nat", "Option Nat", "Array Nat", "Inner", "Nat → Nat"]


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.n = 0
        self.records = {}

    def fresh(self, p="v"):
        self.n += 1
        return f"{p}{self.n}"

    def of(self, scope, t):
        return [n for n, u in scope if u == t and self.visible(scope, n) == u]

    @staticmethod
    def visible(scope, name):
        for n, u in reversed(scope):
            if n == name:
                return u

    def nat(self, sc, d):
        r = self.r
        atoms = self.of(sc, "Nat")
        recs = [(n, u) for n, u in sc if u in self.records and self.visible(sc, n) == u]
        if recs and self.helpers and d > 0 and r.random() < 0.35:
            return self.read(*r.choice(recs), sc, d)
        if d <= 0 or r.random() < 0.25:
            return r.choice(atoms) if atoms and r.random() < 0.8 else str(r.randrange(9))
        k = r.randrange(14)
        a = lambda: self.nat(sc, d - 1)
        if k < 3:
            return f"({a()} {r.choice('++*-')} {a()})"
        if k == 3:
            return f"(({a()} + {a()}) % {r.randrange(2, 50)})"
        if k == 4:
            return f"(if {self.cond(sc, d - 1)} then {a()} else {a()})"
        if k == 5:
            v = r.choice([self.fresh(), "x", "f0", "f1"])
            return f"(let {v} := {a()}; {self.nat(sc + [(v, 'Nat')], d - 1)})"
        if k == 6:
            v = r.choice([self.fresh(), "x"])
            return f"(match {self.expr('Option Nat', sc, d - 1)} with | None => {a()} | Some {v} => {self.nat(sc + [(v, 'Nat')], d - 1)})"
        if k == 7:
            v, w = "y", self.fresh()
            return f"(match {self.expr('List Nat', sc, d - 1)} with | [] => {a()} | [{v}, ..{w}] => {self.nat(sc + [(v, 'Nat'), (w, 'List Nat')], d - 1)})"
        if k == 8:
            return f"({self.expr('Array Nat', sc, d - 1)}.get {r.randrange(5)} |> orZero)"
        if k == 9:
            return f"({self.expr('Inner', sc, d - 1)}.{r.choice(['x0', 'x1'])})"
        if k == 10 and self.of(sc, "Nat → Nat"):
            return f"({r.choice(self.of(sc, 'Nat → Nat'))} {a()})"
        if k == 11:
            return f"(slow {r.randrange(3)} {a()})"
        if recs:
            n, u = r.choice(recs)
            return self.read(n, u, sc, d)
        return a()

    def read(self, n, u, sc, d):
        """A Nat got from record `n`, by a field, a match or a helper."""
        r, fields = self.r, self.records[u]
        k = r.randrange(6)
        if k == 0:
            nats = [f for f, t in fields if t == "Nat"]
            if nats:
                return f"{n}.{r.choice(nats)}"
        if k == 1:
            return f"(match {n} with | {self.pattern(fields)} => {self.nat(sc + fields, d - 1)})"
        return self.ask(n, sc, d) or self.nat([s for s in sc if s[1] not in self.records], d - 1)

    def ask(self, n, sc, d):
        """A helper called with record `n`, if there's one left."""
        r, u = self.r, self.visible(sc, n)
        hs = [h for h in self.helpers if h[1] == u]
        if not hs:
            return None
        h = r.choice(hs)
        # Called from one place, it's written there by the pass.
        if r.random() < 0.7:
            self.helpers.remove(h)
        args = [n if t == u and i == h[3] else self.argument(t, sc, d - 1) for i, t in enumerate(h[2])]
        return "(" + " ".join([h[0], *args]) + ")"

    def argument(self, t, sc, d):
        """An argument of a helper, often one that binds a variable (`%` of
        a sum does) or takes something apart."""
        if t == "Nat" and self.r.random() < 0.85:
            a, b = self.expr(t, sc, 0), self.expr(t, sc, 0)
            return self.r.choice([f"(({a} + {b}) % 100)", f"({a} * 2 + {b})", f"(slow {b} {a})"])
        return self.expr(t, sc, d)

    @staticmethod
    def pattern(fields):
        return "{ " + ", ".join(f for f, _ in fields) + " }"

    def cond(self, sc, d):
        a, b = self.nat(sc, d), self.nat(sc, d)
        return self.r.choice([f"{a} < {b}", f"{a} == {b}", f"{a} % 2 == 0", f"{a} % 3 == 1"])

    def expr(self, t, sc, d):
        r = self.r
        if t == "Nat":
            return self.nat(sc, d)
        vs = self.of(sc, t)
        if vs and (d <= 0 or r.random() < 0.6):
            return r.choice(vs)
        n = lambda: self.nat(sc, d - 1)
        if t == "List Nat":
            return f"[{n()}, ..{r.choice(vs)}]" if vs and r.random() < 0.4 else f"[{n()}, {n()}]"
        if t == "Option Nat":
            return r.choice(["(None: Option Nat)", f"(Some {n()})", f"(if {self.cond(sc, 0)} then None else Some {n()})"])
        if t == "Array Nat":
            base = r.choice(vs) if vs else f"(Array.replicate 4 {n()})"
            return f"({base}.set {r.randrange(5)} ({n()} % 1000))"
        if t == "Inner":
            return f"({{ x0 = {n()}, x1 = {n()} }}: Inner)"
        if t == "Nat → Nat":
            v = self.fresh("z")
            return f"({v} => {self.nat(sc + [(v, 'Nat')], d - 1)} % 1000)"
        return self.record(t, sc, d)

    def record(self, t, sc, d):
        def field(f, u):
            if self.r.random() < 0.3 and self.visible(sc, f) == u:
                return f
            e = self.expr(u, sc, d)
            held = [n for n, v in sc if v in self.records and self.visible(sc, n) == v]
            if u == "Nat" and d > 1 and held and self.r.random() < 0.3:
                e = self.ask(self.r.choice(held), sc, d) or e
            return f"({e}) % 1000" if u == "Nat" else e
        body = ", ".join(f"{f} = {field(f, u)}" for f, u in self.records[t])
        return f"({{ {body} }}: {t})"

    def next(self, p, t, sc, d):
        """The record for the next turn."""
        r, k = self.r, self.r.randrange(9)
        if k == 0 and self.visible(sc, p) == t:
            return p
        if k == 1 and d > 0:
            return f"(if {self.cond(sc, 1)} then {self.next(p, t, sc, d - 1)} else {self.next(p, t, sc, d - 1)})"
        if k == 2 and d > 0:
            v = self.fresh()
            return f"(let {v} := {self.nat(sc, 2)}; {self.next(p, t, sc + [(v, 'Nat')], d - 1)})"
        if k == 3 and d > 0:
            v = self.fresh()
            return f"(match {self.expr('Option Nat', sc, 1)} with | None => {self.next(p, t, sc, d - 1)} | Some {v} => {self.next(p, t, sc + [(v, 'Nat')], d - 1)})"
        if k == 4 and r.random() < 0.3:
            return self.record(t, [], 0)
        return self.record(t, sc, 2)

    def turn(self, name, params, sc, d):
        r, k = self.r, self.r.randrange(8)
        if d > 0:
            if k == 0:
                return f"(if {self.cond(sc, 1)} then {self.turn(name, params, sc, d - 1)} else {self.turn(name, params, sc, d - 1)})"
            if k == 1:
                v = r.choice([self.fresh(), "f0"])
                return f"(let {v} := {self.nat(sc, 2)}; {self.turn(name, params, sc + [(v, 'Nat')], d - 1)})"
            if k == 2 and r.random() < 0.3:
                return self.end(params, sc)
            if k < 6:
                p, t = r.choice([(p, t) for p, t in params if t in self.records])
                if self.visible(sc, p) == t:
                    return f"(match {p} with | {self.pattern(self.records[t])} => {self.turn(name, params, sc + self.records[t], d - 1)})"
        args = ["left"]
        for p, t in params:
            if t in self.records:
                same = [q for q, u in params if u == t and q != p]
                args.append(r.choice(same) if same and r.random() < 0.1 else self.next(p, t, sc, 2))
            else:
                args.append(self.expr(t, sc, r.choice([0, 0, 1, 2])))
        return "(" + " ".join([name, *args]) + ")"

    def end(self, params, sc):
        if self.result == "Nat":
            return self.nat(sc, 2) + " % 100000"
        ends = [p for p, t in params if t == self.result and self.visible(sc, p) == t]
        return self.r.choice(ends) if self.r.random() < 0.8 and ends else self.record(self.result, sc, 1)

    def program(self, loops=5):
        r = self.r
        out = ["namespace Probe", "", "import Std (Array, IO, List, Nat, Option)", "",
               "type Inner = { x0: Nat, x1: Nat }", "",
               "def orZero: Option Nat → Nat\n  | None => 0\n  | Some n => n", "",
               "def slow: (n: Nat) → Nat → Nat\n  | Zero, acc => acc\n  | Succ n, acc => slow n (acc + 1)", ""]
        self.helpers, lines = [], []
        for i in range(2):
            fields = [(f"f{j}", r.choice(FIELD_TYPES)) for j in range(r.choice([1, 2, 2, 3, 4, 6, 8]))]
            t = f"State{i}"
            self.records[t] = fields
            out.append(f"type {t} = {{ {', '.join(f'{f}: {u}' for f, u in fields)} }}\n")
            shown = []
            for f, u in fields:
                shown.append({"Nat": f"[s.{f}]", "List Nat": f"s.{f}", "Option Nat": f"[orZero s.{f}]",
                              "Array Nat": f"s.{f}.toList", "Inner": f"[s.{f}.x0, s.{f}.x1]",
                              "Nat → Nat": f"[s.{f} 3]"}[u])
            out.append(f"def show{i} (s: {t}): List Nat := {' ++ '.join(shown)}\n")
        for i in range(r.randrange(2, 8)):
            t = r.choice(list(self.records))
            types = [t] + r.choices(["Nat", "Nat", "Nat", "Nat", "List Nat", t], k=r.randrange(0, 4))
            at = r.randrange(len(types))
            types[0], types[at] = types[at], types[0]
            at = r.choice([j for j, u in enumerate(types) if u == t])
            sc = [(f"p{j}", u) for j, u in enumerate(types)]
            body = self.nat(sc, 1)
            for _ in range(r.randrange(4, 9)):
                body = f"(if {self.cond(sc, 1)} then {self.nat(sc, 2)} else {body})"
            head = f"def helper{i} " + " ".join(f"(p{j}: {u})" for j, u in enumerate(types)) + ": Nat :="
            if r.random() < 0.8:
                inner = self.nat(sc + self.records[t], 3)
                test = self.cond(sc + self.records[t], 1)
                body = f"match p{at} with | {self.pattern(self.records[t])} => (if {test} then {inner} else {body})"
                # Without the `%` the match is the definition's body, and the
                # optimiser leaves the helper's arguments where they are.
                body = f"({body}) % 1000" if r.random() < 0.3 else body
            out.append(f"{head} {body}\n")
            self.helpers.append((f"helper{i}", t, types, at))
        for i in range(loops):
            t = r.choice(list(self.records))
            params = [("s", t)] + [(self.fresh("a"), r.choice(["Nat", "Nat", "List Nat", *self.records])) for _ in range(r.randrange(0, 3))]
            r.shuffle(params)
            self.result = r.choice([t, t, "Nat"])
            names = ", ".join(p for p, _ in params)
            sc = params + [("left", "Nat")]
            out.append(f"def loop{i}: (left: Nat) → " + " → ".join(f"({u})" if "→" in u else u for _, u in params) + f" → {self.result}\n"
                       f"  | Zero, {names} => {self.end(params, params)}\n"
                       f"  | Succ left, {names} => {self.turn(f'loop{i}', params, sc, 3)}\n")
            start = [("t", "Nat"), ("n", "Nat")]
            args = [self.expr(u, start, 1) if r.random() < 0.8 else self.expr(u, [], 0) for _, u in params]
            call, keep = f"loop{i} t " + " ".join(args), ""
            shows = "" if self.result == "Nat" else f"show{self.result[-1]} "
            if r.random() < 0.4:
                at = params.index(("s", t))
                call = f"loop{i} t " + " ".join(args[:at] + ["kept"] + args[at + 1:])
                keep = f"let kept := {args[at]}; "
                value = f"({shows}({call}), show{t[-1]} kept)" if shows else f"({call}, show{t[-1]} kept)"
            else:
                value = f"{shows}({call})"
            lines.append(f'  IO.print "{i}: ${{[0, 1, 2, 3, 7].map (t => ({keep}{value}))}}"')
        out.append("def main(): {IO} () :=\n  let n := IO.args().length\n" + "\n".join(lines) + "\n")
        return "\n".join(out)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--seed", type=int, default=1)
    p.add_argument("--count", type=int, default=100)
    p.add_argument("--out", required=True)
    p.add_argument("--bin", default=os.path.join(os.path.dirname(__file__), "../target/release/stitchwort"))
    p.add_argument("--only-write", action="store_true")
    a = p.parse_args()
    os.makedirs(a.out, exist_ok=True)
    tally = collections.Counter()
    carried = helpers = 0
    for seed in range(a.seed, a.seed + a.count):
        path = os.path.join(a.out, f"loops-{seed}.sw")
        with open(path, "w") as f:
            f.write(Gen(seed).program())
        if a.only_write:
            continue
        runs = {}
        for where in ["--native", "--machine"]:
            for on in "01":
                env = dict(os.environ, STITCHWORT_LOOP_RECORDS=on)
                if (where, on) == ("--machine", "1"):
                    env["STITCHWORT_DUMP_IR"] = "Probe.*"
                done = subprocess.run([a.bin, "run", where, path], env=env, capture_output=True, text=True)
                if "STITCHWORT_DUMP_IR" in env:
                    copies = set(re.findall(r"^fn (\S*)\[fields\d*\]\(", done.stderr, re.M))
                    carried += sum("loop" in c for c in copies)
                    helpers += sum("helper" in c for c in copies)
                said = [line for line in done.stderr.splitlines() if re.match(r"\[E-|error", line)]
                runs[where, on] = (done.returncode, done.stdout, "\n".join(said))
        ok = runs["--machine", "0"]
        if ok[0] != 0 and "E-RUNTIME" not in ok[2]:
            tally["doesn't check"] += 1
            print(f"{path}: doesn't check: {ok[2][:200]!r}")
        elif len(set(runs.values())) > 1:
            tally["DIFFERENT"] += 1
            print(f"{path}: DIFFERENT")
            for key, (code, stdout, stderr) in runs.items():
                print(f"  {key}: {code} {stdout[-200:]!r} {stderr[:250]!r}")
        else:
            tally["agree"] += 1
            os.remove(path)
    print(dict(tally), f"{carried} loops carried, {helpers} helpers of them called")
    sys.exit(1 if tally["DIFFERENT"] else 0)


main()
