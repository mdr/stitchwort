# Review: SW-6662, specialisation stage 1b

Branch `lane/SW-6662` (b81149087, board commit e98aa0849), reviewed against
`main` on 12 Dec 2026. This is a paper review: I read the code and built or
ran nothing. Line numbers refer to `crates/rt/src/opt.rs` on the branch.

## Summary

I found no bug that changes results, and native still agrees with the
machine, because both run the same optimised IR. Effects keep their order
and count, and the optimiser terminates. Taking the five rules in turn:

- **Rule 1 (copies of non-recursive functions).** The copy cache is keyed by
  position and the shape's `Debug`. Two different dictionaries are different
  `Global` ids, so they never share a copy. Non-recursive copies count as
  `!plain` in `copy_for`, so the 1a guard applies to them (cost, `Own`, and
  no copies at `EARLY_DEPTH`). A partial application of constants rebuilt in
  the copy is refused. Copies of copies are still bounded: each one is
  counted against its origin's 64 and spends its size from the budget.
- **Rule 2 (constant aliases).** This only removes one frame on the first
  read. The single `Fun` allocation is the same (`function_value` caches it
  in both the machine and native's `sw_global`). Partial applications and
  closures are excluded: their body isn't `Expr::Global`, and
  `params[h] > 0` rules out constants and arity-0 natives.
- **Rule 3 (`(let a = e; f) x`).** `operands` evaluates `f` and then the
  arguments, left to right (code.rs:804). Before the change the order is
  `e, f, x`, and after it, it is the same. Each of `e` and `x` is still
  evaluated once.
- **Rule 4 (records).** The new `let`s sit exactly where the record's `let`
  was, so a record built in one branch still builds its closures in that
  branch, once. Dropping an unused record drops only pure allocations.
- **Rule 5 (`Known::Nested`).** Its acceptance test is conservative.

One thing should be fixed before merging. A discarded `Known::Nested` try
spends fuel, which can raise steps compared with `main`. One thing should be
explained: the enlarged `BIG`.

## Blocking

None.

## Fix before merge

### M1. A discarded `Known::Nested` try spends the body's fuel, so steps can rise (opt.rs:2409-2418)

**The problem.** `self.apply(f, args.clone())` takes the `Closure` arm, which
does `self.fuel -= 1` and instantiates the lambda's body. That in turn
inlines calls, each spending more fuel, and may make copies and lifted
globals. When the result builds more than the arguments do, the code
returns `Apply(Local s, args)`, but `self.fuel` is not restored.

On `main` this path didn't exist: such a variable was unknown, and the
apply stayed an apply at no cost. So in a body near `FUEL` (200), a
discarded try can leave a later call un-inlined that `main` inlined. That
costs one more frame each time the call runs, which breaks "steps never
rise".

**Failing shape.** One body that does both of these:

- applies a few variables bound to nested closures, whose inlined bodies read
  the inner closure other than by applying it (for example, they pass it to
  a function that isn't copied, so the try is discarded);
- then makes many small inlinable calls (`Nat` comparisons through
  `Decidable.holds`), enough to exhaust fuel.

On the branch the last calls stay calls. Large AoC solution bodies and big
copies are where fuel runs out in practice.

**Fix.** Keep `let fuel = self.fuel;` before the try, and set
`self.fuel = fuel;` in the discard branch. This is one line, and it makes
the discard free in fuel. (Copies made in the try are covered in F1.)

### M2. `BIG` was enlarged without saying why (crates/rt/tests/it/lower.rs:579-583)

**The problem.** `a_refused_closure_copy_keeps_the_copy_for_a_known_function`
grew `big` by about 14 applies of `h`. Neither the commit message nor the
ticket explains this.

As I read the test, the refusal comes from `g`'s copy building `x => x + k`
on every round to pass it to `big`. That holds whatever `big`'s size is,
unless `big` is now inlined or copied in `g`'s copy. Two things could
explain the need for a bigger body:

- `big`'s simplified size fell (the aliases make its `<` tests direct) below
  a threshold that matters here;
- the original program now has the closure copy accepted, which means the
  guard no longer refuses it.

**What the enlarged test still checks.** `run` still builds the λ, and
`g`'s copy for `less` is direct. So the test still checks what its name
says, for a larger `big`.

**Fix.** Before merging, the lane should state what the original `BIG` now
produces:

- If the closure copy is now accepted because `big`'s applies of `h` became
  beta-reduced in the copy (nothing built per round), that is a legitimate
  improvement. Then say so in the test's doc comment, and keep the original
  `BIG` as a second test asserting that copy has no `λ` and no `apply`.
- If it is accepted while building per round, the guard has a hole, and that
  is blocking.

## Follow-ups (file as tickets)

### F1. Copies and lifted globals made in a discarded `Nested` try stay in the program, and use budget and the 64 per origin (opt.rs:2409-2418)

**The problem.** A discarded try can call `specialise`, `lifted` and
`closure` inside the instantiated body. The copies stay cached and counted
against `COPIES_PER_FUNCTION` and `budget`, though nothing calls them.

So a later call that `main` would have copied (`List.map` given yet another
closure) can find its origin's 64 used up, stay generic, and run an apply
per element: more steps than `main`.

**How likely.** It needs one origin near 64 copies, or a program near
`COPY_BUDGET` plus its own size. The core ten won't get there. A big AoC
day with many `map` and `foldLeft` sites given closures might.

**Fix.** Measure first: add a counter of discarded tries and the copies they
leave, behind the `apply-sites` feature, and run it over the core ten and a
couple of large days. If the count is non-zero, there are two options:

- roll the try back: truncate `globals` and the parallel vectors, and remove
  the `copies`, `copies_of`, `origin`, `lifted` and closure-cache entries
  added since, restoring `budget`;
- or decide before trying, from the lambda body, whether it reads each
  nested capture only by applying it (an `only_applied`-style walk) instead
  of building and discarding.

### F2. Rule 3 rests on slots being renamed apart; assert it (opt.rs:2367)

`Expr::Let(s, v, b) => self.let_with(s, *v, |me| me.apply(*b, args))` is
correct as long as no argument reads `s`. The existing let-floating in
`let_with` makes the same assumption.

Add `debug_assert!(args.iter().all(|a| reads(a, s) == 0))`, or fall back to
`Expr::Apply(Box::new(Expr::Let(..)), args)` when it fails. Then a future
rewrite that copies code without renaming fails loudly rather than
capturing a variable.

### F3. Rule 4 moves closure builds before reads of trivial `Global` fields (opt.rs:1213-1233)

`trivial` includes `Expr::Global`. Reading a constant for the first time
runs its body (frames and allocations). In `C(Const, closure)` that used to
run before the closure was built; now the closure is built first.

Results, step totals and native-machine agreement are unchanged. Only the
allocation order differs from `main`. No action is needed unless some test
compares traces with ones recorded on `main` (I know of none: `same_trace`
compares native with the machine).

### F4. E-RESOURCE notes

The wording is unchanged. `source_name` strips copy numbers, and the depth
note adds up frames by source name, so the new non-recursive copies read as
their originals.

Rule 2's constant frame is a single instruction and can never be among the
deepest. Frame and step counts only fall, so a program that hit a limit
exactly may now pass, or name different functions in the note. That is the
accepted consequence of any frame-removing rewrite, as in 1a.

Ties in the note are broken by code id, and new copies shift those ids.
This was already the case before this branch.

### F5. Small things

- `exploited` repeats `passed_on`'s `Call` arm. Write it as
  `applied_or_matched(e, p) || passed_on(e, p)`.
- The doc comment on `specialise` has one over-long line ("... Copies are
  bounded by size ([`Cx::budget`], ...").
- `it__lower__determined_fields_are_rebuilt.snap` gained an
  `assertion_line: 957` header. It is insta metadata churn and harmless.

## The re-recorded tests (f)

- **`determined_fields_are_rebuilt`.** The parts it is about (`Fin`,
  `height`, `Vec` cells) are unchanged. The `Show` part now takes the record
  apart where it is built: rules 3 and 4 turn `apply {let …; match %mk(…)}`
  into a direct `%NatToText` loop. `itemsAfter[1]` and `[2]` only swapped
  numbers. The change is justified.
- **`text_and_int_natives`.** `Std.Text.instOrd`'s field is now
  `Std.Text.decEq`, not the constant `Std.Text.instDecEq`. This is rule 2
  inside a closed constant record, and it is justified.
- **The enlarged `BIG`.** See M2.

## Missing tests (g)

Each of these is the smallest test that would catch a wrong rewrite:

1. **Rule 1 cache keying.** In one program, call `Map.insertIn` at `Nat`
   keys and at `Text` keys. Assert two different `Std.Map.insertIn[` callees
   in the IR, and the right results with `agrees` and `same_trace`.
2. **Rule 2 exclusion.** `def add2: Nat → Nat := Nat.add 2` and a constant
   that is a capturing closure, each applied in a loop. Assert that the use
   site still reads `Main.add2` (no `pap Std.Nat.add` at the use), and the
   same for the closure constant.
3. **Rule 3.** `(let a := (k, k); y => y + a.fst) (let a := [k, k]; a.length)`,
   with the same source name bound on both sides and both sides allocating.
   Check `agrees` and `same_trace`.
4. **Rule 4 in one branch.** `if k > 3 then use { f = x => x + k } else 0`.
   Assert the `λ` (or its lifted call) sits inside the `if`'s branch in the
   IR, never before the `if`, and `same_trace`.
5. **Rule 5 discard.** A nested closure whose inlined body would rebuild the
   inner closure: assert `apply` remains for it, and pin the machine's step
   count for the program. With M1 fixed, a test that pins steps would catch
   the fuel leak.

## Verdict

**Merge after M1 and M2.** M1 is a one-line fuel restore. M2 needs an
explanation of the enlarged `BIG`; it becomes blocking only if the original
`BIG` now has a closure copy accepted that builds per round. File F1-F5 as
follow-ups, F1 first, after measuring how often a try is discarded.
