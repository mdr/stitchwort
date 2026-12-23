"""gen5.py FROM TO DIR: random programs for a state handler around code that may not finish (SW-7582's review).
Unlike gen4.py's (one loop, one ability, one shape of body), each program is a group of two to four mutually
recursive functions over one shared row, whose bodies are random expressions, so ticks, state operations, catches,
branches, unread values and calls (tail or not, as arguments, in a `forEach` or `map` callback, inside a catch) nest
freely; the state is a number, a pair, a list, an array or a text, held by std's State or by the program's own
handler, whose clauses and return clause vary (a final state computed, a clause that stops, one that answers with a
computed value); sites are in helpers, bound and run twice or never, in lists and records, or inside another loop."""
import random, sys

STATES = {  # type: first states, updates of `st` by a number `v`, readings of `st`
  "Nat": (["0", "3", "(n + 2)"], ["(st + {v}) % 9973", "st * 2 % 101 + {v} % 50", "{v}"], ["st", "st % 5", "(st + 1)"]),
  "Pair Nat Nat": (["(1, 2)", "(n, 0)"], ["(st.snd, (st.fst + {v}) % 997)", "({v} % 100, st.fst)"], ["st.fst", "(st.fst + st.snd)"]),
  "List Nat": (["[]", "[n, 1]"], ["[{v} % 100, ..st.take 6]", "(st.map (z => (z + {v}) % 100))", "(match st with | [] => [{v} % 10] | [y, ..ys] => ys ++ [(y + 1) % 100])"], ["st.sum", "st.length"]),
  "Array Nat": (["Array.empty", "(Array.empty.push n)"], ["(if st.size > 9 then Array.empty.push ({v} % 100) else st.push ({v} % 100))"], ["st.size", "st.toList.sum"]),
  "Text": (['""', '"s"'], ['(if st.length > 12 then "r" else st ++ "${{{v} % 10}}")'], ["st.length"]),
}

class G:
    def __init__(s, seed):
        s.r = random.Random(seed); s.seed = seed; s.n = 0
    def var(s, p="v"):
        s.n += 1; return f"{p}{s.n}"
    def pick(s, xs): return s.r.choice(xs)

    # ---- one group of functions
    def group(s, i):
        r = s.r
        s.ty = r.choice(list(STATES)); inits, ups, reads = STATES[s.ty]
        s.own = r.random() < .5; s.fail = r.random() < .5
        s.quit = s.own and r.random() < .4
        s.ups, s.reads = ups, reads
        s.A = f"Ab{i}" if s.own else f"State ({s.ty})"
        out = []
        if s.own:
            out += [f"ability {s.A} where", f"  look: () → {{{s.A}}} {s.ty if ' ' not in s.ty else s.ty}", f"  bump: Nat → {{{s.A}}} Nat",
                    f"  upd: ({s.ty} → {s.ty}) → {{{s.A}}} ()"] + ([f"  quit: Nat → {{{s.A}}} Empty"] if s.quit else []) + [""]
            res = "Pair Nat Nat"
            up = r.choice(ups).format(v="m"); 
            ret = r.choice([f"({r.choice(reads)}, x)", f"(let t := {r.choice(reads)}; (t * 2, x + t))", f"(if x % 2 == 0 then ({r.choice(reads)}, x) else (0, x))"])
            bump = r.choice([f"k m ({up})", f"(let next := {up}; k m next)", f"(let a := m + 1; k a ({up}))", f"(if m % 2 == 0 then k m ({up}) else k 7 st)"])
            out += [f"def over{i} (init: {s.ty}) (prog: () → {{{s.A} | e}} Nat): {{e}} {res} :=", f"  let go: {s.ty} → {{e}} {res} :=", "    handle prog() with",
                    f"      | return x => st => {ret}", f"      | {s.A}.look u, k => st => k st st", f"      | {s.A}.bump m, k => st => {bump}",
                    f"      | {s.A}.upd f, k => st => (let next := f st; k () next)"]
            if s.quit: out.append(f"      | {s.A}.quit m, k => st => ({r.choice(reads)}, m + 5000)")
            out += ["  go init", ""]
        else:
            # (a handler wrapped for any row isn't reached by the pass, so most aren't)
            out += [f"def over{i} (init: {s.ty}) (prog: () → {{State ({s.ty}) | e}} Nat): {{e}} Pair Nat Nat :=",
                    "  let (st, x) := State.run init prog", f"  ({r.choice(reads)}, x)", ""]
        s.i = i; s.each = r.random() < .85
        s.fs = [f"f{i}{c}" for c in "abcd"[:r.randrange(2, 5)]]
        s.funs = {}
        failrow = s.fail and r.random() < .6   # failures may leave the functions
        s.failrow = failrow
        row = f"{s.A}, Fail, Partial" if failrow else f"{s.A}, Partial"
        s.incatch = r.random() < .1   # recursive calls inside a catch, which the pass leaves to the runner
        s.help = f"h{i}"
        # a helper that isn't partial
        s.calls = False; s.infail = failrow
        out += [f"def {s.help} (x: Nat): {{{s.A}}} Nat :=", s.block(2, 2, helper=True), ""]
        s.calls = True
        for f in s.fs:
            s.left = r.randrange(1, 4)   # recursive calls in the body, at most
            s.infail = failrow
            out += [f"def {f} (j x: Nat): {{{row}}} Nat :=", f"  if j == 0 then {r.choice(['x', '(x + 1)', s.read()])}", "  else", s.block(4, 3), ""]
        if s.each: out += [f"def e{i} (q: Nat): {{{row}}} () := (let _ := {r.choice(s.fs)} (q / 1000) (q % 1000); ())", ""]
        call = lambda a, b: f"{r.choice(s.fs)} ({a}) ({b})"
        def prog(a, b):
            c = call(a, b)
            if failrow and r.random() < .95: return f"(match Fail.toResult (() => {c}) with | Ok v => v | Err e => e.length)", False
            return c, failrow
        out2 = []
        shape = r.randrange(5)
        # a failure that leaves the site keeps it on the runner: mostly caught
        p, open_ = prog("j", "n"); init = r.choice(inits)
        site = f"over{i} {init} (() => {p})"
        if not s.own and r.random() < .85: site = f"(let (st, x) := State.run {init} (() => {p}); ({r.choice(reads)}, x))"
        if open_: site = f"(match Fail.toResult (() => {site}) with | Ok v => v | Err e => (e.length, 77))"
        out2 += [f"def site{i} (j n: Nat): {{Partial}} Pair Nat Nat := {site}", ""]
        d = r.randrange(3, 7)
        if shape == 0: out2 += [f"def top{i} (n: Nat): {{Partial}} List (Pair Nat Nat) := [site{i} {d} n, site{i} 2 (n * 3)]", ""]
        elif shape == 1: out2 += [f"def top{i} (n: Nat): {{Partial}} List (Pair Nat Nat) :=", f"  let run: () → {{Partial}} Pair Nat Nat := () => site{i} {d} n", f"  let never: () → {{Partial}} Pair Nat Nat := () => site{i} 1000000000 n", "  let a := run()", f"  let b := if n > 100000 then never() else run()", "  [a, b]", ""]
        elif shape == 2: out2 += [f"def top{i} (n: Nat): {{Partial}} List (Pair Nat Nat) := [1, {d}, 3].map (j => site{i} j (n + j))", ""]
        elif shape == 3: out2 += [f"def turn{i} (m acc: Nat): {{Partial}} Nat := if m == 0 then acc else (let (a, b) := site{i} m acc; turn{i} (m - 1) ((a + b) % 1000))", "", f"def top{i} (n: Nat): {{Partial}} List (Pair Nat Nat) := [(turn{i} {d} n, 0)]", ""]
        else: out2 += [f"type Job{i} = {{ job: Nat → {{Partial}} Pair Nat Nat, w: Nat }}", "", f"def top{i} (n: Nat): {{Partial}} List (Pair Nat Nat) := [{{ job = j => site{i} j n, w = {d} }}, {{ job = j => site{i} 3 (n + j), w = 2 }}].map ((x: Job{i}) => x.job x.w)", ""]
        return out + out2

    # ---- expressions: st operations are written through these
    def read(s):
        e = s.pick(s.reads)
        get = f"{s.A}.look ()" if s.own else "State.get ()"
        return f"(let st := {get}; {e})"
    def change(s, v):
        u = s.pick(s.ups).format(v=v)
        if s.own: return f"{s.A}.upd (st => {u})"
        return s.pick([f"State.modify (st => {u})", f"(let st := State.get (); State.put ({u}))"])
    def pure(s, vs):
        a, b = s.pick(vs), s.pick(vs)
        return s.pick([a, f"({a} + {s.r.randrange(9)})", f"({a} * 3 % 100)", f"({a} + {b} % 10)", f"({a} - 1)"])
    def rec(s, vs, down="j - 1"):
        s.left -= 1
        return f"{s.pick(s.fs)} ({down}) ({s.pure(vs)} % 1000)"
    def value(s, vs, d, helper=False):
        """An expression of type Nat that may perform."""
        r = s.r; k = r.random()
        if d <= 0 or k < .15: return s.pick([s.pure(vs), s.read(), s.read()])
        if s.own and k < .3: return f"({s.A}.bump ({s.pure(vs)}))"
        if s.calls and not helper and s.left > 0 and k < .6: return f"({s.rec(vs)})"
        if k < .7: return f"(if {s.pure(vs)} % {r.choice([2, 3])} == 0 then {s.value(vs, d - 1, helper)} else {s.value(vs, d - 1, helper)})"
        if s.fail and not helper and k < .85:
            old, s.infail = s.infail, True
            calls, s.calls = s.calls, s.calls and s.incatch
            b = s.value(vs, d - 1, helper); 
            b = f"(Fail.ensure ({s.pure(vs)} % {r.choice([2, 3, 5])} != 1) \"no ${{{s.pick(vs)}}}\"; {b})"
            if r.random() < .5: b = f"({s.change(s.pick(vs))}; {b})"
            s.infail, s.calls = old, calls
            e = s.var("e")
            return f"(match Fail.toResult (() => {b}) with | Ok w => w | Err {e} => {e}.length + {s.value(vs, d - 1, helper)})"
        if s.quit and k < .9: return f"(if {s.pure(vs)} % 7 == 3 then Empty.absurd ({s.A}.quit ({s.pick(vs)})) else {s.pure(vs)})"
        if not helper and s.calls: return f"({s.help} ({s.pure(vs)}))"
        return s.read()
    def block(s, ind, d, helper=False):
        r = s.r; vs = ["x"] if helper else ["x", "j", "x"]; pad = " " * ind; out = []
        for _ in range(r.randrange(1, 5)):
            k = r.random()
            if k < .3: out.append(pad + s.change(s.pure(vs)))
            elif k < .75:
                v = s.var(); out.append(f"{pad}let {v} := {s.value(vs, d, helper)}")
                if r.random() < .8: vs.append(v)
            elif k < .85 and not helper and s.left > 0 and s.calls:
                if s.each:   # a callback that captures nothing, which the pass reaches
                    s.left -= 1
                    out.append(f"{pad}[(j - 2) * 1000 + {s.pick(vs)} % 100, (j - 3) * 1000 + 7].forEach e{s.i}")
                    continue
                q = s.var("q"); s.left -= 1
                out.append(f"{pad}[1, {s.pure(vs)} % 5].forEach ({q} => (let _ := {s.pick(s.fs)} (j - 2) ({q} + {s.pick(vs)} % 100); ()))")
            elif k < .93:
                q = s.var("q"); v = s.var()
                out.append(f"{pad}let {v} := [{s.pure(vs)}, 2, 5].map ({q} => {s.value([q] if s.each else vs + [q], 1, True)} + {q}) |> .sum"); vs.append(v)
            elif s.fail and s.infail and not helper: out.append(f"{pad}Fail.ensure ({s.pure(vs)} % 11 != 1) \"out ${{{s.pick(vs)}}}\"")
        k = r.random()
        if not helper and s.calls and (k < .6 or s.left > 0): out.append(pad + s.pick([s.rec(vs), f"{s.rec(vs)} + {s.pick(vs)}", f"({s.rec(vs)}) % 1000", f"if {s.pure(vs)} % 2 == 0 then {s.rec(vs)} else {s.rec(vs)}"]))
        else: out.append(f"{pad}{s.pure(vs)} + {s.read()}")
        return "\n".join(out)
    def program(s):
        k = s.r.randrange(1, 3)
        out = ["import Std (Array, Bool, Empty, Fail, IO, List, Nat, Option, Pair, Result, State, Text)", ""]
        main = ["def main(): {IO, Partial} () :=", "  let n := IO.args().length + 3"]
        for i in range(k):
            out += s.group(i); main += [f'  IO.print "${{top{i} n}}"', f'  IO.print "${{top{i} (n + 5)}}"']
        return "\n".join(out + main) + "\n"

if __name__ == "__main__":
    a, b, d = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    for i in range(a, b): open(f"{d}/g{i:04}.sw", "w").write(G(i).program())
