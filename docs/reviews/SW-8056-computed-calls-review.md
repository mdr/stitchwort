# SW-8056: a call of a computed function runs where it is written: review

Reviewed: `origin/lane/SW-8056` at 8d5e9b9999, against batch 42's compiler and library, 24 Dec 2026.
Probes: [SW-8056-probes](SW-8056-probes/), named by number below. "Named" is the same program calling the function by name.

## Verdict: merge after fixes

The rule is right, and where it fires it is right: once, in written order, the same on every runner. But it doesn't
fire in several ordinary places the ticket and the docs say it covers, and there the call is still dropped with no warning.
One program that was an error is now accepted and runs neither of its calls. Findings 1 and 2 should be fixed before
merging; 3 is a decision for Matt; 4 to 7 are small.

## Findings, by cost to a user

### 1. The last line of a callback whose result type isn't known yet is still never run, silently

```
let r := timed "named" (() => shout "x")                                       -- start, ran x, end
let s := timed "computed" (() => (if c == 0 then shout else whisper) "x")      -- start, end
let u: Nat := timed "typed" (() => (if c == 0 then shout else whisper) "x")    -- start, ran x, end
```

(`30`; `timed (label: Text) (body: () → {IO} a): {IO} a`.) The second line runs nothing and warns of nothing. Writing `: Nat` on the
`let` changes what the program does. The same happens with:

- `Fail.toOption (() => (if c == 0 then bad else good) "x")`: gives `Some`, though `bad` fails; named, `None` (`04`, `23`: also a
  `match` head, a field head and a pipe);
- a block in `List.map`: `xs.map (x => IO.print "in"; (if x == 1 then shout else whisper) "x")` prints only "in" (`29`).

The baseline does the same, so this isn't a regression, but it is the ticket's bug, in its most likely place.

Cause: `check_or_run_computed` tries the plain check first. Where the wanted type `t` is still an unknown, that check can't fail: it
solves `t` to the computation type itself. Commit 36e26aeab6 tried running first, which by reading avoids this; d409d1bdcc turned it round
so that a call that already checked keeps its term. Where `t` is an unknown, the terms that kept are the wrong ones.

Should: infer the call, and if its type is a computation and `t` is an unknown, run it; keep value-first only where `t` is known. The same
fix covers `let r: _ := …`, which still runs at each use (`09`). Each position in `computed-call-beside-named.sw` wants a twin inside a
callback with a generic result.

### 2. An `if` with computed calls in both arms was an error; now it is accepted and runs neither

```
let v := if c == 0 then (if c == 0 then shout else whisper) "then" else (if c == 0 then shout else whisper) "else"
IO.print "after"
```

(`33b`.) Baseline: E-TYPE-MISMATCH. Now: checks without a warning and prints only "after". Named, it runs the chosen arm (`33e`). The second
arm is now run into the type the first one gave, and the `if` as a whole is bound as an unrun value, because `computed_call` looks at the
outermost expression only.

The neighbours are unchanged from the baseline, and still differ from named calls: one computed arm of a `let`'s `if` or `match`, the
last part of a `let`'s block or sequence (`33`, `33c`), and an `if` or `match` line with a computed arm, which at least warns (`33d`).

Should: run in the arm, as the named call does. At the least, 33b must stay an error.

### 3. Decision about meaning: a `let` whose call can't run here

A computed call whose ability the enclosing function lacks stays an unrun value under an untyped `let`, with no warning. So adding an
ability to a function's type changes what its body does:

- `let attempt := (if c == 0 then bad else good) "x"`, then `Fail.orElse 9 (() => attempt)`. In a `{IO}` function the failure is caught
  and gives 9 (`02`). In a `{Fail}` function it fails at the `let`, outside `orElse` (`01`: 9 before this change, 100 now).
- With a user ability, `26` printed 8 and now prints 5001: an outer handler answers in place of the inner one.
- Unused, the `let` is dropped silently (`32`); as a line it would warn.

Named, the `{IO}` version is E-ABILITY (`02b`). Options: (a) refuse it as the named call is, which refuses `02` and `noAsk` in `26`,
programs that check today; (b) keep it and warn; (c) leave it, documented. Recommendation: (a), since "as a call by name" is the whole
rule, and `() => …` says "later" plainly. It accepts less, so it is Matt's.

### 4. Arguments of a generic type are dropped silently, and the docs say they are errors

`Some ((if c == 0 then shout else whisper) "x")`, `[… "x"]` and `(… "x", 1)` check and never run (`31`); `Some (shout "x")` runs. Leaving
arguments alone was deliberate, but syntax.md says "As an argument or an operand it is still `E-TYPE-MISMATCH`", which is true only where
the parameter's type is known. Should: a warning or an error here (a ticket), and the sentence corrected now.

### 5. Checking time doubles, or triples, with each nested callback

`check_or_run_computed` elaborates the call twice when it runs and three times when it is wrong, callbacks included.
`(if c then again else once) (() => …)` nested, user CPU seconds for `check` (0.1 is the floor):

| Depth | Named | Computed | Computed, a type error inside |
|---|---|---|---|
| 8 | | 0.17 | 1.20 |
| 10 | | 0.38 | 4.29 |
| 12 | 0.09 | 1.42 | |

Named with the error inside, depth 10: 0.21. From depth 9 the error reported is E-INSTANCE-BUDGET in place of the real E-TYPE-MISMATCH (`14`).
Such depth is unlikely by hand, so this needn't hold the merge, but inferring once (as in finding 1) removes most of it.

### 6. The message for a missing ability is worse than the named call's

As a last line or a typed `let`, a computed `{Fail}` call in a `{IO}` function says "expected `Nat`, but this has type `{Fail} Nat`"; named,
it is E-ABILITY with "add `Fail` to the function's type" (`18`). Unchanged from the baseline, but the call would now run if the row allowed
it, so the ability is the reason. Should: E-ABILITY where the result type fits and only the row doesn't.

### 7. The words

- `computed-call-beside-named.sw` and `computed-function-call-runs.sw` open with "a call runs where it is written, whether its function
  is a name or worked out by an expression". Too strong: not as an argument, an operand, a `match` scrutinee (`17`) or in findings 1 and 2.
- syntax.md says a call that can't run warns as a line; it doesn't say an untyped `let` keeps it unrun, silently.
- "worked out by an expression" is plain enough, and the advice to wrap a call in a function to keep it is true (`keptComputed` in `computed-call-beside-named.sw`, run natively, with `--js` and `--reference`).
- "it is still `E-TYPE-MISMATCH`" in syntax.md tells of the change; drop "still".
- The guide says nothing of computed calls, which is fine.

## The questions

1. **Programs that now do something else.** A `let` holding a computation to run later: in a list it ran at each use and now runs once at
   the `let` (`03`); a retry of a kept job made 3 tries and now fails on the first, outside the retry (`22`); a handler around the kept
   name no longer sees it (`01`, `26`). All now match the named call. Unchanged: a partly applied call and a call returning a function
   (`12`), a record field holding a function (`05`), a method on a computed receiver (`05b`), effect-polymorphic functions with
   pure callbacks (`06c`, `06d`, `21b`, `21c`).
2. **Refused now.** One kind: a proof about a kept computation (`28b`, `let same: caught = 5 := byComputing`), because the name is now a
   result known only when the program runs. The named version is refused too (`28d`). Computation types can't be written for a field
   or a parameter, so I found no others.
3. **`check_or_run_computed`.** It falls back on any error except the fatal ones (out of resources, an ill-typed term, a certain error).
   The run needs the call to infer and its result to fit `t`, so a wrong argument isn't hidden; the third check gives the value's own
   error, the same text as the baseline's in all of `18`. The hidden case is success, not failure (finding 1). `undo.rs` takes back metas,
   queued checks, goals, notes, lint facts and W-NO-EFFECT; I saw no doubled warning (`15`), but tried only one. Cost: finding 5.
4. **Order and number.** `10`: a recursive loop beside its named twin (same output), an `if` arm, a handler clause with `resume` once and
   twice, and a line before and after a `Fail`. Each once and in order. `16` (Partial) and `17b` (a handled call) now check and run.
5. **Proofs.** A computed call as a line of a proof block isn't run, and warns (`27`). Theorems by `byComputing` about functions with
   computed calls hold, as a `let`, a typed `let` and a last line (`13`, `27`). `holds (…)` and the hash snapshots I didn't run. The count
   over std shows the rule moved no library term.
6. **Lambda bodies.** `xs.map (x => (if …) x)` goes through `unknown_row_value`, before the new rule: the row is a bare unknown, so the
   call's whole type is compared with the callback's and the call is the callback's computation. That is right and ran before too (`19`).
   The new rule isn't reached there, so the counter prints nothing. But that path needs a bare unknown row. After an earlier line has fixed the
   row, or under `{Fail | e}`, the call reaches `check_or_run_computed` with an unknown `t`: finding 1. The counter is silent there too, so
   **a count of zero doesn't show there are no such calls**.
7. **Count over std.** None: `check --std --no-cache` on every folder with this build (254 library and 29 core files, 169 s, exit 0). The
   same variable prints on the probes. Read it with the caveat in 6.
8. **Docs:** finding 7.

## What I ran

One release build of 8d5e9b9999. Every probe on both compilers natively, and `01`, `02`, `03`, `04b`, `10`, `12`, `13`, `16`, `17b`, `22`, `26`, `29`,
`30`, `33b` with `--js` and `--reference` on the new build: same output on each. The baseline on `--js` and `--reference` for `01`, `03`, `04b` and `22` only.
Not run: any test binary, the hash snapshots, aoc, games/rogue, tools/fmt. The fix in finding 1 is from reading, not tried.

## The fixes (`lane/SW-8056-fixes`)

Written by this review's author, so they need another reader. Everything above describes 8d5e9b9999, before them.

- **1, 5 and 6.** `check_or_run_computed` decides from the two types. If the wanted type is a computation type, the call is passed unrun. Otherwise
  the call's function alone is elaborated, undone, and its type read (`computed_call_reaches`): if it reaches a computation, the call is
  run. Only a function in a bare row (`{e} b`) needs its arguments first. A call that can't run for want of an ability is E-ABILITY where
  the wanted type is known; where it is unknown the call stays an unrun value, as before (finding 3's question).
  Depth 12 of `14` now takes 0.11 s, with or without the error, and the error is the real one.
- **2.** A `let`'s value or a line that is an `if`, a `match` or a block ending in a computed call is elaborated as the named twin is
  (`plainly_or_run_branches`), when plain elaboration gives a computation or fails.
- **A method that dot notation finds** (`x.f y`) is no longer taken for a computed call: it has been judged by its name.
- **The counter** also prints for a call that is a callback's whole body (`callback`).
- **4 and 7.** The words are corrected. Generic arguments still drop the call silently, and finding 3 is unchanged.

Points worth a second look: the undone elaboration of the head; `plainly_or_run_branches` elaborating branches twice when they run, so nesting
through `let`s of branches still doubles; and a branch whose call can't run here, which stays unrun under an untyped `let`.

**Left as in the baseline: a computed call bound by a `let` inside a branch of a `let`'s value.**
`let r := if c == 0 then (let y := (if c == 0 then shout else whisper) "x"; 5) else 3` never runs the call, with no warning (`36`), and with `y + 1` in
place of `5` it is E-ABILITY for `IO` in a function that has `IO` (`36b`). Named, both run. As a function's last line the same `if` runs
it. The branches are searched for a computed call at their end only. Running every branch that binds one would hide the value of pure
ones from later proofs, so it needs its own decision.
