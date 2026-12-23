# SW-7627 review: a named condition of many parts makes no closure

Reviewed 23 Dec 2026 by Fable, independently of the builder (Opus). Branch
`lane/SW-7627`, commit `fbc5a5b20d`: `Simp::used_up` and the `once` set in
`crates/rt/src/opt.rs`, `jump_unless` in `crates/rt/src/code.rs`. No code was
changed in the review. "main" below is the builder's compiler built from the
merge base (`6831f42518`), "new" the lane's; programs ran natively unless said,
each under a 2 GB and 60 s cap.

## Verdict

**Merge**, with two follow-up tickets (F1, F2) and one comment fix (L1).

- No wrong answer was found: 200 random programs and seven hand-written
  probes print the same on the reference evaluator, the machine and native
  code, and the same as main's machine and native code.
- No program's code grew against main. Several that exploded on main are now
  linear (nested `when2` calls: main passes 2 GB in under a second at 40 deep,
  new builds 689 lines of IR).
- Build time and memory of a very deep nest grow much faster than on main
  (F1): 2,400 calls deep, main builds in 5 s and 252 MB, new was stopped at
  60 s and 1,264 MB. Nothing under a few hundred deep is affected.
- Some shapes run slower with no closure left (F2), up to 2.6 times. It is
  the cost of one large function in native code that the performance log
  already lists as left over for conditions; user helpers reach it too.

## Findings

### F1 (medium, build time and memory): a nest of once-applied helpers builds in more than quadratic time

`app (x => x % 7 + app (x => x % 7 + … j) n) n`, K deep, with
`def app (f: Nat → Nat) (x: Nat): Nat := f x` (`deep.py` below writes it).
Whole `build --native`, peak memory and seconds:

| K | main | new |
|---:|---|---|
| 400 | 141 MB, 1 s | 167 MB, 1 s |
| 800 | 172 MB, 2 s | 288 MB, 4 s |
| 1,200 | 193 MB, 2 s | 466 MB, 10 s |
| 1,600 | 221 MB, 4 s | 726 MB, 22 s |
| 2,400 | 252 MB, 5 s | stopped at 60 s, 1,264 MB and rising |

`run --machine` of the 1,600 program takes 1 s and 145 MB on main, 22 s and
672 MB on new, so the time is in the optimiser or the bytecode compiler, not
in native code generation. On main the depth limit left a call every twelve
levels (319 closures at 1,600), which kept each piece small; with no limit
the whole nest is one expression, and something walks it once per level. I
didn't profile it. The size of the result is fine (6 lines of IR: the sums
fold). A cap on how deep the free rule nests (a few hundred, then the
ordinary rule) would bound it; so would finding the repeated walk.

The nest with a test at each level (`unless (j == i || n == i + 9) (u => c +
…)`) is milder: 800 deep, 7 s on main and 14 s on new; 1,600 deep neither
finishes in 40 s.

### F2 (medium, run time): shapes that are slower with no closure left

G instructions of the built program (20,000 turns), one run each:

| Shape (`shapes.py`, `deep.py`) | Size | main | new | Closures in IR, main and new |
|---|---:|---:|---:|---|
| `andThenO (pick c x) (x => …)`, an `Option` chain | 16 | 0.081 | 0.084 | 0, 0 |
| | 20 | 0.092 | 0.244 | 0, 0 |
| | 24 | 0.240 | 0.279 | 0, 0 |
| | 80 | 0.762 | 1.228 | 27, 0 |
| `unless (a \|\| b) (u => c + …)` | 32 | 0.084 | 0.070 | 1, 0 |
| | 48 | 0.148 | 0.353 | 5, 0 |
| | 100 | 0.056 | 0.110 | 18, 0 (2,000 turns) |
| | 400 | 0.164 | 0.424 | 93, 0 (2,000 turns) |
| `when2 (a \|\| b) (x => …) n` | 16 | 0.097 | 0.037 | 200, 0 |
| | 20 | 0.097 | 0.128 | 1,640, 0 |
| | 24 | 0.097 | 0.143 | 13,160, 0 |
| `step (pick c x) (x => x + …)` | 40 | 0.371 | 0.399 | 17, 0 |
| | 80 | 0.747 | 0.985 | 37, 0 |
| `app (x => x % 7 + …) n` | 100 to 1,600 | | 13% to 50% more | |

Each has a step where the cost jumps (between 16 and 20 for the `Option`
chain on new, between 20 and 24 on main), so the lane moves a cliff that main
also has: main reaches it later because its leftover calls split the loop
into smaller functions. Two things differ in the IR. The slots of
`Main.loop` grow with the nest on new (16 slots at 16 `unless` calls, 24 at
24) and stay at 9 on main. And the `Option` chain keeps more `Some` cells
that a `match` then takes apart (about twice as many at 16 on new as on
main): case of case declines the larger rest. I didn't find which of these, or the frame
cost the log names, is the cause, and didn't measure the machine route.

Faster or equal on new: the `orElseO` chain (0.407 to 0.308 at 40), the
`andThenO` pipeline of `pick` (0.375 to 0.189 at 80), `both` with `app`
inside (27.1 to 20.8 at 80), all sizes below the steps above.

The performance log's "Left: big conditions in native code" should say that
user helpers nested 20 or more deep reach it as well.

### L1 (low, comment): why `used_up` ends

The doc of `Simp::used_up` says "nothing is added that could be another such
call, since a body that makes a function itself is left to the ordinary
rule". The closure's own body is added, and it may hold such calls: that is
the nesting the rule is for. It ends because each step removes a closure
written in the program and puts nothing in but that closure's body, so the
steps number at most the lambdas nested there. "Copies nothing" is true of
the code; F1 shows it isn't true of the work.

## What I checked, by the brief's questions

1. **Wrong answers.** By reading: `used_up` needs the function's body to make
   no closure or partial application, and one read of the parameter, which is
   an application to the lambda's own number of arguments. A body in
   `cx.inline` isn't recursive, so with no closure in it the one place runs
   at most once a call; two arms are two reads and go to the ordinary rule.
   The lambda's captures must be trivial, and arguments are bound by `let` in
   order as the ordinary rule does. By running (five routes each, all the
   same): effects around a helper and inside its lambda (`order.sw`, prints
   in the same order); arrays set in a lambda and in a guarded helper
   (`arr.sw`: same IR as main, no copies on either); arrays, lists and big
   numbers bound by `let`s under a test and consumed by the next `let`
   (`lets.sw`, `lets2.sw`: same answers, the same 40,000 array copies on main
   and new, no crash in 20,000 turns); curried lambdas, a lambda applied in
   two steps, under-application (`curry.sw`); the same names bound in helper,
   lambda and caller, helpers inside lambdas, matches on tuples (`shadow.sw`);
   a recursion 3 million deep through a helper (`partial.sw`: the machine
   reports `E-RESOURCE` with the same message on both, native passes 2 GB on
   both).
   `jump_unless` by reading: a slot is taken only when nothing after the test
   reads it, both branches get it in `inside` so each drops it unless it
   rebinds it, and it leaves `bound` after the `if`. The machine's `Drop`
   overwrites the register, so a value the next `let` moved out is safe
   there; native code tracks full and empty registers (`n1.rs`), and the
   probes that move an array and a big number out before the test ran clean.
2. **Termination and size.** Above; no growth found, F1 for time.
3. **Slower.** F2.
4. **Random programs.** `gen.py` below, seeds 1 to 200, loop of 40 turns: all
   200 the same on new native, new machine, new reference, main native and
   main machine, every run exit 0. They are shallow (depth 3 to 5), and 46
   distinct answers came out of 200, many of them 0: a weak net, good for
   the common paths only.
5. **Comments and tests.** L1. The three tests pass on the lane
   (`code::tests::a_test_under_a_let_makes_no_bool`,
   `lower::a_named_condition_of_many_parts_makes_no_closure`,
   `lower::the_library_s_determined_fields`, 31 s). I didn't rebuild without
   the fix; the builder's log of that run shows the first failing on the
   count of `Test` instructions (0 against 1) and the second on "a closure is
   left", which are the right reasons.

## Not checked

Handlers and resumptions around a helper call, `?` holes, step limits and
their messages (only the depth limit), JavaScript, the 35 `bench/compare`
programs, parsers, std's own `Option.map` and `andThen` (my helpers are
user-written copies), the machine route's run time, a profile of F1, and
the tests without the fix.

## Generators

`gen.py SEED OUT` writes one random program:

```python
# gen.py SEED OUT: one random program of nested named conditions and user
# higher-order helpers (applied once, twice, under a match), for SW-7627.
import random, sys
seed = int(sys.argv[1]); r = random.Random(seed)
BIG = '100000000000000000000000'
def atom(vs):
    k = r.random()
    if k < 0.55: return r.choice(vs)
    if k < 0.85: return str(r.randrange(0, 9))
    return f'({r.choice(vs)} * {BIG} + {r.randrange(5)})'
def nat(d, vs):
    if d <= 0: return atom(vs)
    k = r.randrange(13)
    a = lambda: nat(d - 1, vs)
    if k == 0: return f'({a()} + {a()})'
    if k == 1: return f'({a()} * {atom(vs)} % 1000003)'
    if k == 2: return f'(if h: {prop(d - 1, vs)} then {a()} else {a()})'
    if k == 3: return f'(if {boo(d - 1, vs)} then {a()} else {a()})'
    if k == 4:
        v = f'u{len(vs)}'; return f'(unless ({boo(d - 1, vs)}) ({v} => {nat(d - 1, vs)}))'
    if k == 5:
        v = f'x{len(vs)}'; return f'(when2 ({boo(d - 1, vs)}) ({v} => {nat(d - 1, vs + [v])}) {a()})'
    if k == 6:
        v = f'x{len(vs)}'; return f'(both ({v} => {nat(d - 1, vs + [v])}) {a()})'
    if k == 7:
        v = f'x{len(vs)}'; w = f'y{len(vs)}'; return f'(onPair ({a()}, {a()}) ({v} {w} => {nat(d - 1, vs + [v, w])}))'
    if k == 8: return f'[{a()}, {a()}, {atom(vs)}].length'
    if k == 9:
        v = f'x{len(vs)}'; return f'(orZero (pick ({boo(d - 1, vs)}) {a()}) ({v} => {nat(d - 1, vs + [v])}))'
    if k == 10:
        v = f'm{len(vs)}'; return f'(let {v} := {a()}; if {v} == {atom(vs)} then {nat(d - 1, vs + [v])} else {a()})'
    if k == 11:
        v = f'x{len(vs)}'; return f'(app ({v} => {nat(d - 1, vs + [v])}) {a()})'
    return f'({a()} - {a()})'
def prop(d, vs):
    k = r.randrange(9 if d > 0 else 4)
    a = lambda: atom(vs)
    if k == 0: return f'{a()} = {a()}'
    if k == 1: return f'{a()} ≠ {a()}'
    if k == 2: return f'[{a()}, {a()}] = [{a()}, {a()}]'
    if k == 3: return f'({a()}, {a()}) = ({a()}, {a()})'
    if k in (4, 5): return '(' + ' ∧ '.join(prop(d - 1, vs) for _ in range(r.randrange(2, 5))) + ')'
    if k in (6, 7): return '(' + ' ∨ '.join(prop(d - 1, vs) for _ in range(r.randrange(2, 5))) + ')'
    return f'¬ ({prop(d - 1, vs)})'
def boo(d, vs):
    k = r.randrange(7 if d > 0 else 3)
    a = lambda: nat(min(d, 1) - 1, vs)
    if k == 0: return f'({a()} == {a()})'
    if k == 1: return f'({a()} < {a()})'
    if k == 2: return f'({a()} != {a()})'
    if k in (3, 4): return f'({boo(d - 1, vs)} && {boo(d - 1, vs)})'
    if k == 5: return f'({boo(d - 1, vs)} || {boo(d - 1, vs)})'
    return f'(!{boo(d - 1, vs)})'
e = nat(r.randrange(3, 6), ['j', 'n', 'acc'])
open(sys.argv[2], 'w').write(f'''import Std (List, Option)
def unless (b: Bool) (f: () → Nat): Nat := if b then 1 else f ()
def when2 (b: Bool) (f: Nat → Nat) (x: Nat): Nat := if b then f x else x
def both (f: Nat → Nat) (x: Nat): Nat := f x + f (x + 1)
def app (f: Nat → Nat) (x: Nat): Nat := f x
def onPair (p: (Nat, Nat)) (f: Nat → Nat → Nat): Nat := match p with
  | (a, b) => f a b
def pick (b: Bool) (x: Nat): Option Nat := if b then Some x else None
def orZero (o: Option Nat) (f: Nat → Nat): Nat := match o with
  | None => 0
  | Some x => f x
def loop (i n acc: Nat): Nat := match i with
  | 0 => acc
  | Succ j => loop j n (({e}) % 1000000007 + acc % 7)
def main(): {{IO}} () :=
  let n := IO.readAll().length + 3
  IO.print "${{loop 40 n 0}}"
''')
```

`shapes.py` (sizes 6 to 80) and `deep.py` (8 to 2,400) write the nests of F1
and F2 around the same `loop`; the expression for size `k` is built inside
out:

```text
def pick (b: Bool) (x: Nat): Option Nat := if b then Some x else None
def step (o: Option Nat) (f: Nat → Nat): Nat := f (match o with
def orElseO (o: Option Nat) (f: () → Option Nat): Option Nat := match o with
def andThenO (o: Option Nat) (f: Nat → Option Nat): Option Nat := match o with
def app (f: Nat → Nat) (x: Nat): Nat := f x
def both (f: Nat → Nat) (x: Nat): Nat := f x + f (x + 1)
def when2 (b: Bool) (f: Nat → Nat) (x: Nat): Nat := if b then f x else x
def mk (k: Nat) (f: Nat → Nat): Nat → Nat := if k == 0 then f else (y => f (y + k))
def get (o: Option Nat): Nat := match o with
    for i in range(k): e = f'step (pick (j % {i+2} == n) (j + {i})) (x{i} => x{i} + {e})'
    prog(f'argmatch-{k}', '(' + e + ')')
    for i in range(k): e = f'orElseO (pick (j % {i+2} == n + {i}) (j + {i})) (u => {e})'
    prog(f'orelse-{k}', f'get ({e})')
    for i in range(k): e = f'andThenO (pick (j % {i+2} != n + {i}) (j + {i})) (x{i} => {e.replace("j + n", "j + n + x%d" % i, 1) if i == 0 else e})'
    prog(f'andthen-{k}', f'get ({e})')
    for i in range(k): e = f'when2 (j % {i+2} == n || acc == {i}) (x => x * {i+2} % 1009) (when2 (j < {i}) (x => x + {e}) n)' if i % 4 == 3 else f'when2 (j % {i+2} == n || acc == {i}) (x => x * {i+2} % 1009 + {e}) n'
    prog(f'when-{k}', '(' + e + ')')
    for i in range(k): e = f'both (x => app (y => y + x * {i+1} % 13) ({e})) n' if i % 10 == 9 else f'app (x => app (y => y + x * {i+1} % 13) ({e})) n'
    prog(f'bothapp-{k}', '(' + e + ')')
    for i in range(k): e = f'app (mk (n + {i}) (x => x + {e} % 17)) {i}'
    prog(f'mk-{k}', '(' + e + ')')
    for i in range(k): e = f'({e}).map (x => x + {i}) |> .orElse (pick (j == {i}) n)' if False else f'(andThenO ({e}) (x => pick (x % {i+2} != 1) (x + {i})))'
    prog(f'pipe-{k}', f'get ({e})')
    for i in range(k): e = f'app (x => x % 7 + {e}) n'
def app (f: Nat → Nat) (x: Nat): Nat := f x
def loop (i n acc: Nat): Nat := match i with
    for i in range(k): e = f'unless (j == {i} || n == {i + 9}) (u => {i % 5} + {e})'
def unless (b: Bool) (f: () → Nat): Nat := if b then 1 else f ()
def loop (i n acc: Nat): Nat := match i with
```

Each was built with both compilers under `STITCHWORT_DUMP_IR='*'`, counting
IR lines and `λ`, and the executable run under `/usr/bin/time -l`.
