# SW-7392 review: unrolling over short character literals

Opus review of `lane/SW-7392` (c344fda64a), 20 Dec 2026.

## Verdict

**Hold the merge: stack regression.** No miscompile found: every probe
prints the same on the lane's machine, its native code, the lane with
`STITCHWORT_UNROLL_CHARS=0` and main's binary, and the selected tests
pass. But unrolled copies of a list builder escape `trmc`, so a builder
that restarts on a literal runs out of frames on the machine where main
runs it in constant stack. The bug is SW-7375's (main already fails one
variant, with a constructor list literal). This lane makes many more
programs reach it: (2) makes every short text literal a chain, and (3)
lets the usual counter argument (`k + 1`) through. It needs a fix lane
(below) before or soon after merging; the orchestrator's call which.
The naming fix (4) is correct and could merge on its own.

## The regression

```
def build (n: Nat) (w: List Char) (k: Nat): List Nat := match w with
  | [c, ..r] => [k + c.code, ..build n r (k + 1)]
  | [] => match n with
    | 0 => []
    | Succ m => build m "ab".toList (k + 1)

def main(): {IO} () :=
  let n := match IO.readLine() with
    | Some l => l.length * 100000
    | None => 3
  IO.print "${(build n "xyz".toList 0).length}"
```

With 20 characters of input (4,000,003 elements), `run --machine`:

| variant (the `Succ m` call, and `main`'s call) | lane | lane, chars off | main |
|---|---|---|---|
| `"ab".toList (k + 1)`, `"xyz".toList` (above) | **out of frames** (1,999,999 pending in `build`) | 4000003 | 4000003 |
| `"ab".toList k`, `"xyz".toList`; `build n r k` in the `Cons` arm | 4000003 | | 4000003 |
| `['a', 'b'] k`, `"xyz".toList`; `build n r k` | **out of frames** | | 4000003 |
| `['a', 'b'] (k + 1)`, `['x', 'y', 'z']` | **out of frames** | | 4000003 |
| `['a', 'b'] k`, `['x', 'y', 'z']`; `build n r k` | out of frames | | **out of frames** (SW-7375) |

Native code ran all of them to 4000003 (its frame limit is larger); the
machine's limit is the default 2,000,000 frames, the limit
`machine::list_builders_dont_grow_the_stack` exercises.

What happens (`STITCHWORT_DUMP_IR='*'`): main's IR is one function,
`build[cells]`, a loop. On the lane the entry calls `build[0]`, the copy
unrolled over `"xyz"`, which ends in `build[3]`, a copy for `"ab"`:

```
fn Probe.build[3](v0, v1) =
  match v0: Nat {
    Zero => Nil
    Succ(pred: v2) =>
      let v3 = %Nat.add(v1, 1)
      Cons(%Nat.add(v3, 97), {
        let v4 = %Nat.add(v3, 1)
        Cons(%Nat.add(v4, 98), Probe.build[3](v2, %Nat.add(v4, 1)))
      })
  }
```

That recursion is built around a call in a field of a field, but with a
`let` (of the arithmetic argument) between the two constructors, which
`trmc` doesn't look through (`trmc.rs`, `hole`: a field counts only if
it is a call or a constructor, not a `let` around one), so it gets no `[cells]` twin and takes a
frame per round. With the constructor list literal the copies instead
form a cycle, `build[4]` → `[5]` → `[6]` → `[4]`, which isn't twinned
either. Both shapes are new loops the optimiser makes out of a loop
`trmc` had already handled: SW-7375's guard ("a copy would hide the tail
from it") protects against the other argument holding the recursive
call, but not against the copy *being* the new recursion.

A fix needs a design choice, more than ten lines: refuse a chain copy
whose making reaches a copy for the same function and chain again (a
recursion among copies), or of a function `trmc` would twin; or teach
`trmc` to look through a `let` of a pure value between constructors
and to twin cycles of copies. The first keeps today's loop and is the
smaller change; the second keeps the unrolling's gain. A test: the
probe above as a machine test beside `list_builders_dont_grow_the_stack`,
in all five variants.

## The questions

**1. Is the match on a `Lit::Chars` right?** Yes.
`chars_ctor` splits with `str::chars`, so a `Char` is a Unicode scalar
value: surrogates can't occur in a Rust `str`. It builds `MkChar(code)`
with one `Nat` field, the shape the runtime's own expansion
(`prims::str_chars` → `char_value`) and the lowering (`ctor(MkChar, 1)`)
use. `""` gives `Nil`. The rest is `Expr::Lit(Lit::Chars(rest))`, which
code generation turns into a constant of the pool (`Instr::Const`,
cloned, so never unique and never reused in place): a probe that takes
the tail of `"hello"` twice, maps one and reverses the other, prints the
same everywhere, and its IR has `chars"ello"` and `chars"llo"` as
constants. Probed: lengths 0, 1, 7 and 8; `é→ß`, `𝄞😀` (astral) and
`\u{0}`; matches of 0, 1 and 2+ elements; the same literal matched in
three places; equality and append over literals. All agree across the
four runs.

Two small points, neither a bug:
- Each distinct rest is a new pool constant (`"mul("` gives `"ul("`,
  `"l("`, `"("` where only the match arms read them); a few bytes each.
- The match fold doesn't check the match is on a `List`: it can't be
  otherwise for a well-typed `Lit::Chars`.

**2. Is the arithmetic exemption sound?** For values, yes; for the
stack, no (above). `arithmetic` accepts only `Prim(PrimOp::Nat(_), …)`
over trivial values or more of the same. The kernel natives are `Add`,
`Sub` (stops at zero), `Mul`, `Leq`, `EqNat` and `DivFuel`: all total, no
calls, nothing that aborts. `/` and `%` by zero are `0` and the
dividend, the same before and after (probed: `10 / k` and `10 % k` with
`k = 0`, and an ignored `5 / k` argument, agree on all four runs). `Mul`
can make a big number, but no bigger than the original evaluates, since
each argument is still evaluated once. So no hidden call, abort or
unbounded allocation. What it does let in is the stack problem: the
counter is exactly what the copies bind in a `let`, which is what hides
the second shape from `trmc`. `list_builders_dont_grow_the_stack` still
passes, but it has no literal chain in it, so it no longer covers what
it was meant to keep true; the probe above should join it.

Code size is bounded (`FUEL` 200, `DEPTH` 12, `UNROLL_CELLS` 8) but can
grow more than the chain: in the constructor-list variant, the new
inlining of a copy where it's made inlines a copy that is part of a
cycle, unrolling the loop over `n` four times (five `match … : Nat` in
the IR against one with the rule off). That loop isn't over the
literal. Requiring the inlined copy not to reach itself would stop it
(one condition, for the fix lane).

**3. Is the naming deterministic?** Yes. The number is
`copies.len()` plus the first free offset, read against a set of the
names (only `contains` is asked of it, so its order doesn't matter),
and copies are made in the order the simplifier walks the program. Names
change only where the old rule gave two globals one name, which
`validate` rejects anyway. Nothing looks a global up by a copy's name:
the lookups by name are of data constructors (`Direct.Step`, `Ops`,
`Empty`), and the tests match names in printed IR (`display_named`). The
lowered program's codec stores names, so a cached program is the same
on every run and machine.

**4. Evidence.** All with `STITCHWORT_TEST_THREADS=2
NEXTEST_TEST_THREADS=2 nice -n 19`, one at a time:

- rt `it` without the sweeps: 170 passed (5 skipped).
- rt lib: 87 passed.
- native `it` without `examples_agree` and `aoc`: 130 passed (19
  skipped), including `character_literals_unroll_and_agree`.
- cli `running`, `copy_model` and `run::`: 55 passed.

None of these has a literal chain inside a long-running builder, which
is why they all pass.

## Smaller notes

- The snapshot change (`a_lambda_capturing_variables`) is the
  arithmetic exemption at work on a constructor list: `foldLeft` over
  `[4, 7]` with a `%Nat.add` accumulator is now three one-line copies
  instead of building the list. Fine.
- `a_literal_and_its_comparison_are_known` now looks for
  `%Nat.equal(98`; it still fails if the literal is built at run time.
- The performance log gives scan −1.4%, exactly the stop line, and
  expressions −1.3%: the gain is real but small against the stack risk.

## Recheck (57225e39b3, 20 Dec 2026)

**Verdict: merge.** The stack regression is fixed, and SW-7375's own
case with it; no probe is worse than main.

The fix (`Simp::restarts`, `builds_around`, `Cx::reaches_itself` in
`opt.rs`): in a function that builds its result around a call of
itself, a copy is unrolled only over the rest of its own chain (a
shorter chain at the same parameter), so a call that starts a chain
again stays the function's own and `trmc` loops it. Inlining a copy
where it's made skips one that reaches itself, directly or round a
ring (at most 64 followed; unknown counts as yes). Both err towards
not unrolling. Functions that don't build around themselves keep
their rings of copies: their calls there are tail calls or ordinary
recursion, costing the frames the function's own recursion would.

Rerun with a rebuilt release binary, `run --machine`, 20 characters of
input (4,000,003 elements unless said):

| probe | lane | main |
|---|---|---|
| the five variants in the first table, and three more mixes of them | 4000003, all | 4000003, except `['a','b'] k` with `['x','y','z']`: out of frames |
| self-calls under a `match`, each in a constructor (`[k + c, ..build …]` or `[k, k + c, ..build …]` by arm) | 6000005 | 6000005 |
| a mutual pair, `evens` restarting `odds` on `"ab"` and back on `"cd"` | out of frames at 10 characters (3,000,000 frames' worth: 2,000,003 passes) | out of frames at 10 characters (2,000,003 fails) |
| the restart through a helper, `restart m k := build m "ab".toList (k + 1)` | out of frames | out of frames |

The last two fail on main too: `trmc` loops neither a mutual pair of
builders nor one that comes back through a helper. The lane is no
worse (better on the mutual pair, since `odds` is unrolled). If `trmc`
ever loops such groups, `builds_around` must look for calls of the
group, not only of the function itself.

The loop over `n` that inlining unrolled four times is gone: two
`match … : Nat` in the IR (the copy for `"xyz"` ends in one) against
one with the rule off; the program is `build`, `build[1]` and
`build[cells]`. The value probes (lengths 0, 1, 7, 8, non-ASCII,
division by zero, shared tails) print the same on the lane and main,
machine and native.

Tests, one at a time with the brief's settings: rt `it` `lower::a_lambda_capturing_variables`,
`a_short_literal_list_is_unrolled`, `a_literal_and_its_comparison_are_known`,
`recursion_inside_a_closure_is_not_unrolled`,
`machine::list_builders_dont_grow_the_stack` and the new
`list_builders_restarting_on_a_literal_dont_grow_the_stack`: 6 passed.
Native `it` `handler_direct::builders_restarting_on_a_literal_agree_in_few_frames`,
`character_literals_unroll_and_agree` and
`literal_lists_of_alternatives_unroll_and_agree`: 3 passed.
