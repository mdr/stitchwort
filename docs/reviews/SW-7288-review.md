# SW-7288 review: one copy for an array changed through two arguments of a call

Reviewer: Opus paper lane, 19 Dec 2026. Branch `lane/SW-7288` at a3eb9dfd1b
(board commit 6a18bad4a9).

## Verdict: don't merge as it stands; merge after fix F1

The pair rule can charge **0** copies where the machine makes **1**, so
`f.time` undercounts. On `main` the same program is charged 2 (record
version: 1, which is exact). Counterexample, run on the branch's release
binary with opaque inputs (`mk` goes through the recursive `hide`):

```
def armSplit (a: Array Nat) (o: Option (Array Nat)) (c: Bool): Nat := if c
  then match o with
    | Some b => (b.push 2).size + a.size
    | None => 0
  else (a.push 1).size

def p1 (a: Array Nat) (c: Bool): Nat := armSplit a (Some a) c
```

| | `p1.time (mk 1000) True / 1000` | `run --machine --profile`, `c` true |
|---|---|---|
| main (target/release at 04:22, includes SW-7284) | 2 | 1 copy |
| branch | **0** | 1 copy |

The same with a record literal as the later holder (`armSplitRec a { arr =
a, tag = 1 } c`, the callee pushing `x.arr` in the `then` arm): main charges
1 (exact), the branch **0**, the machine makes 1.

### Why

`second_of_pair` exempts the later holder's change on the grounds that "the
earlier parameter is charged it". That is not checked, and the earlier
holder's change can itself be exempt: `last_use`'s
`o.in_literal && dropped_by_call(c, o)` rule (consume.rs:3380) skips the
later holder when the callee drops that parameter before every change of the
earlier one (`Summary::drops`). In `armSplit`, `a` is changed only in the
`else` arm, where `o` is unused and so dropped, so `drops(0, 1)` holds and
the `a` argument is judged in place. That half is right on its own: on the
`else` path the machine makes no copy (`c` false: charged 0, machine 0). But
`a` is also consumed (`else` arm) and `o`'s array is consumed (`then` arm),
so `second_of_pair` exempts the `Some a` argument too, and on the `then` path,
where `a` is read after `b.push`, the push finds two references and copies.

So the rule's premise ("one of the two changes is charged") fails whenever
the earlier holder's change is exempt for another reason. For a constructor
literal this interaction is new with the branch's tagging (`Some a` now gets
`call` and `in_literal`). For a record literal it was already tagged on main,
and the branch's pair rule alone turns main's exact 1 into 0.

### Fixes

- **F1 (blocking).** In `second_of_pair`, require that the earlier holder's
  change is not exempted by the drop rule: add `&& !summary.drops(j, k)`
  (the callee does not drop parameter `k` before every change relying on
  `j`). Better still, state the premise directly: exempt the later change
  only when the earlier one was judged a copy against the later holder. If
  the rule keeps listing conditions, the doc comment should say why each one
  makes "the earlier one is charged" true, since that is what soundness rests
  on. Add `armSplit`/`p1` (charged 1 at `True`; 0 machine copies at `False`)
  and the record version to `copy_model.sw` as regression cases: they fail
  today in the dangerous direction, which the harness catches (charged 0 ≠
  done 1).
- **F2 (minor).** `gone_with_call` and `holder_gone` also read `Occ::call`,
  and constructor literals now reach them. I found no wrong verdict through
  them (below), and the reasoning carries over from records (the callee holds
  the only reference to a fresh literal), but their doc comments still say
  "a field of a record literal"; widen them to "a literal" as `Occ` now does.

With F1 I expect the rest to hold: every other probe below is exact or
over-charges.

## Probes

Branch binary copied to the scratch folder; charges from `stitchwort test`
(`f.time (mk 1000) / 1000`), machine copies from `run --machine --profile`
with `size + IO.args().length`, as `copy_model.rs` does. Probe file kept at
`/private/tmp/claude-550/-Users-agent-repos-mdr-stitchwort/8230e28a-2fab-4832-920d-c5160adb7e00/scratchpad/sw7288r/probe-final.sw`.

| Case | Shape | main | branch | machine |
|---|---|---|---|---|
| base | `pushTwo a (Some a)` (the motivating shape) | 2 | 1 | 1 |
| **p1** | earlier holder's change in an arm that drops the later (above) | 2 | **0** | 1 |
| p1f | p1 at `c = False` | 2 | 0 | 0 |
| **p1r** | p1 with a record literal `{ arr = a, tag = 1 }` | 1 | **0** | 1 |
| p1b | p1 with both holders bare (`f a a c`) | 2 | 1 | 1 |
| p1s | p1 with the literal first, bare second | 2 | 1 | 1 |
| p2 | callee pushes the second, reads then pushes the first | 2 | 1 | 1 |
| p3 | callee returns the first, pushes the second; caller pushes the returned one | 2 | 1 | 1 |
| p4 | the two pushes in different branches of the callee | 2 | 1 | 0 |
| p5 | callee passes both on to `pushTwo` | 2 | 1 | 1 |
| p6 | `a` read after the call | 2 | 2 | 2 |
| p7 | `a` captured by a closure called after (no `time` generated) | n/a | n/a | 2 |
| p8 | third holder nested deeper in the same call, `Some (Some a)` | 2 | 2 | 2 |
| p9 | third holder through `let c := Some a` passed to the call | 2 | 2 | 2 |
| p10 | third holder through `hide a 2` in the same call | 2 | 2 | 2 |
| p11 | first holder at depth two (`Some (Some a)`), second bare | 2 | 2 | 1 |
| p12 | the pair carried down a recursion to `pushTwo` | 2 | 1 | 1 |
| p13 | the pair at each of three recursion levels, `a` live after | 6 | 6 | 6 |
| p14 | inside a lambda (no `time` generated) | n/a | n/a | 1 |
| p15 | the caller's own parameter shared by its caller | 2 | 2 | 2 |
| p16 | record literal first, option literal second | 2 | 1 | 1 |
| p17 | option of a record (depth two) second | 2 | 2 | 1 |
| p18 | callee pushes the first twice through its name | 3 | 2 | 2 |
| p19 | callee matches its option twice itself | 3 | 2 | 2 |
| p20 | list literal `[a]` as the second holder | 2 | 1 | 1 |
| p21 | `Some (a, a)` plus bare `a`: three holders | 3 | 3 | 2 |

Only p1 and p1r undercount. The three-holder, live-after, nested-third-holder
and shared-caller cases keep their second copy (the count of exactly two
holders, and the other occurrences still being judged, do their job).
Lambdas get no `time`, so there is nothing to undercount.

## Tests run

- `copy_model_charges_match_machine_copies` (stitchwort-cli, `running`):
  passed, 9.3 s.
- `task test:example NAME=array-copy,time-array`: 7 tests, all passed (the
  constructor-literal tagging changed no other example's verdict).

## Working friction

- The brief's `task test:example NAME=array-copy,time-array` and the
  copy_model filter worked first time; no friction there.
- A probe file whose `test` refers to a missing `f.time` (lambdas get none,
  `E-NO-TIME`) makes `run` of the same file fail, so every machine run
  silently printed nothing until I dropped those two tests. About 2 minutes.
  A line in `copy_model.sw`'s header, or the testing doc's "Measuring a
  probe", saying that a closure-built function has no `time` would have
  saved it.
- Otherwise none.
