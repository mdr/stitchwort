# Second review of lane/SW-8590 (90245ade13): is any `f.time` still below the machine?

Fable, 26 Dec 2026, 15:34 to 15:55. Read only; nothing built, no suites. Compiler
`/private/tmp/claude-550/s/318779087158/scratchpad/lane-8590/sw-new24` (sha256 1bcbc794…, 15:03) with the
SW-8590 worktree's std; baseline `/private/tmp/claude-550/s/318779087158/scratchpad/ver-batch73/stitchwort`
with its own std. 103 one-off programs, each run for `f.time` at 1,000 and 3,000 items and on the
machine (`run --machine --profile`: array copies, and program time where a list is built).

## Verdict

**Let it into main.** I found no program whose time is below what the machine does with its arrays:
89 shapes aimed at the six claims are all charged at least the machine's copies, most of them exactly.
Nothing accepted before is refused or made dearer in the 82 shapes I ran on both compilers, except
where batch 73's time was itself below the machine.

**One false bound remains, not from this lane and not about arrays: `Text`.** Taking a `Text` apart
by pattern (or `t.toList`), and building one with `MkText`, cost a constant in `f.time` and the
text's length on the machine. It is the same fault as the first review's B, for the other built-in
type stored as a buffer. The lane's new doc comment on `list_read` (time.rs) says a `Text` is
covered ("charged by their definitions on its characters, this one among them"); it isn't.

## The find: a `Text` taken apart or built costs nothing

`/private/tmp/claude-550/s/318779087158/scratchpad/review-8590b/p/textfault.sw`:

```
def firstC (t: Text): Nat := match t with
  | MkText [c, ..rest] => 1
  | MkText [] => 0

def firstCs (t: Text): (k: Nat) → Nat
  | Zero => 0
  | Succ j => firstC t + firstCs t j

def big (n: Nat): Text := MkText (List.replicate n 'a')

theorem cheap: firstCs.time (big 200000) 300 ≤ 1000 := byComputing
```

- `check` accepts it, exit 0, with the mended compiler and with batch 73's.
- `firstCs.time t 300` is **901** for 1,000 and for 3,000 characters.
- The machine: **1.555 s in the program** at 200,000 characters, 0.045 s at 2,000 (96.6% in
  `firstCs`): each of the 300 calls turns the buffer into a list, 60 million cells against a bound
  of 1,000. Native code 1.28 s, `--js` 6.5 s for the same run.
- With `match t.toList with` instead: **1,201** at every size, 1.618 s on the machine.
- Building is the same (`p/x9small.sw`, case X9 of `t6.sw`): `MkText cs` in a loop of 300 is
  charged **91** at every length; the machine takes 0.55 s at 300,000 characters and 0.004 s at
  3,000.

Cause: `Walk::tree` charges a `Case` only for `Builtin::Array` (`list_read`), and `Walk::cost`
charges `Proj`/`Ctor` only for `Array`; `Text` is `type Text = | MkText (chars: List Char)`, which
`lower.rs` matches as `MatchKind::Text` (a `TextToList`) and builds with `TextFromList`. docs/syntax.md
(line 2269) names only `Text.append` as off, and on the dear side. Either charge it as an array is
charged (length + 1 for the match that uses the list, for `toList`, and for `MkText`), or refuse a
time as `Bytes` does until SW-5566. Worth a ticket of its own; the comment on `list_read` should
stop saying it is covered.

## Refused or dearer than before

None found. On the 82 shapes run with both compilers, the mended time differs from batch 73's in 35;
in every one of those batch 73's time was below the machine's count for that shape or a sibling
input (for example `w17`, a twin as a fold's step: batch 73 says 6,044 where the machine copies
12,000 elements on `[0,1,0,1,0,1,0,1]`; the mend says 54,063). No `E-NO-TIME` is new. Eleven
programs that change in place (Z1 to Z12: a method, a lifted `match` whose `let` isn't used after, a
twin at the last use, a split record, a fold's accumulator, a `decreasing` loop) have the same time
under both.

## What held, by claim (time at 1,000 / 3,000 items against the machine at 3,000)

1. **Twins judged by the kernel body** (`t1.sw`, `t7.sw`; 20 shapes, W1 to W20): the `let` changed in
   a recursive twin, in a twin inside a twin, in one twin called by another, given in a pair, an
   `Option`, a list and a record, returned by the twin and held by the caller, made from nothing
   (`Array.replicate`), from a field, from another `let`, a twin called from a lifted `match` (alone
   and beside a change of the same `let`), a twin with its own `let` and `match`, a twin in a
   recursive owner, a twin as a fold's step. All at or above the machine, most exactly. The argument that
   I think makes it true in general: every extra holder the run program has of a twin's `let` is, in
   the kernel program, one more making of it from its sources, charged a copy unless that is the
   sources' last use; so the kernel program pays for each alias the machine can copy for.
2. **`unrun_verdicts`** (`t2.sw`, `t8.sw`; 28 shapes): arms written with pipes, `if`, a nested
   `match`, a lambda in a fold, a `let` in the arm, `modify`, a record and a callee, a local
   definition in the arm, the `let` in a pair, two lifted matches on one `let`, a recursive owner, the
   `match` as an `if`'s condition, a record update as the `let`, a helper in a helper, a fold's lambda
   with its own `let`; then the generated matches: `let … else`, `let x <- o`, a clause lambda, a
   guard that changes the `let`, number patterns, a match on two values, a destructured record, an
   alias of the `let`, a `let` made by a twin, a `let` in an outer arm given to an inner helper, a
   shadowed `let`. All at or above, nearly all exactly.
3. **`result_steps`** (`t3.sw`, `t6.sw`; 20 shapes): a constant's array in a field (30 copies, charged
   150,181 for 150,000 elements), an item of a list parameter, a record in a record both ways, an
   `Option`, one array at two fields, a recursive builder, a two-constructor type, a result of a type
   variable, a callback's result, `swap` of a doubled record, a one-constructor type read by field
   and by a callee, an indexed `Vec` holding the array once and twice, a tree with the array at eight
   leaves. All at or above.
4. **`{ toList }`** (`t4.sw`, `t5.sw`; 14 shapes): the use in a later arm, `let { toList } := a`, a
   clause definition, a lambda, an instance's method, inside a record and an `Option`, two arrays,
   a local recursive definition, a use only under a nested `match` on something else, nested arrays,
   a `decreasing` definition, a `{Fail}` definition, a list comprehension. Each charged the length
   per call (10 calls: 10,041 and 30,041), where batch 73 says 21 to 53. Other built-in types:
   `Bytes` has no time; `Text` is the find above; I didn't look at `Map`, `Set` or `Float`.
5. **Verdicts by owner** (`t5.sw`): an instance's method with a `let` and a lifted `match`, called
   twice (charged 4,022 for 3 copies; batch 73 says 2,020), a `decreasing` definition with the same,
   a `{Fail}` one, arrays of records (`getOr` then a callee's change, `modify` on shared items).
6. **Interactions**: covered inside the above (twin × lifted `match` W12 to W15, Y9; lifted `match`
   × result of a callee U7, U14; `toList` × `decreasing` and `Fail`; instance × lifted `match`).

## Not done

- `--optimize`, and `--js` beyond the one `Text` run; `Map`, `Set`, `Float` matches.
- No reading of `run_lets.rs` or `lift.rs` beyond their module docs: claim 1 rests on the argument
  above and 20 measurements, not on the code.
- Two calls at one span from sugar I couldn't name (the first review's chained comparisons and
  defaults were right); `where` clauses and interfaces with laws.
- The repo's own proved bounds (aoc, std): the lane's logs compare them; I didn't rerun them.

Probe files: `/private/tmp/claude-550/s/318779087158/scratchpad/review-8590b/t1.sw` to `t9.sw`
(cases `-- CASE Name`), results in `t*.out` and `t*.b73.out` (t4 with the mended compiler was read from the terminal: 10,041 / 30,041 for H1 and the like), run by
`/private/tmp/claude-550/s/318779087158/scratchpad/review-8590b/probe.sh FILE [Name…]`
(`SW=`, `STD=`, `PD=p73` for the baseline).
