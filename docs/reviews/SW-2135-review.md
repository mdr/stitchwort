# Review: SW-2135 stage 1a (specialisation on capturing closures, PAPs, dictionaries)

Branch `lane/SW-2135` (0010af9fb, ce984348a, 4fc0d112f), reviewed against `main`
on 12 Dec 2026. Paper review: read only, nothing built or run. Line numbers are
`crates/rt/src/opt.rs` on the branch.

## Summary

I found no result-changing bug. The copy mechanics are sound:

- Hole numbering (`open_at`, the bases in `specialise`, `holes`/`fill` in
  `respecialise`) is consistent.
- The renaming can't capture variables: map values aren't renamed again, and
  fresh slots start at `kept + open`.
- Recursive calls pass the hole parameters on correctly.
- Every open value is evaluated exactly once, at the call site, in place of
  the closure's construction.

Three things are wrong or weak, and none of them is a semantics bug:

- **The safety net has holes.** It is skipped at nesting depth 8. It doesn't
  count constructors. Its limit is loosened by the pasted lambdas' own builds.
- **The guard's fallback drops more than it should.** When a new-kind copy
  fails the guard, the call goes fully generic and loses the old-kind copy the
  previous code made. Steps can rise here, which the brief rules out.
- **The text-literal explanation doesn't match the backends.**

The tests check the shape of the IR only. None of them runs a specialised
program, and every new test captures a single variable, so a hole-order bug
would pass them all.

## Should fix before merge

### S1. A failed guard drops the old-kind copy too, so steps can rise (opt.rs:1956, 2048-2069)

**The problem.** When a call has both a plain known argument and a new-kind
shape, the key covers both. If that copy is `worse`, `specialise` returns
`None` and the call stays fully generic. The old code would have made the plain
copy for the known argument alone.

**Failing shape.** A recursive `g f h xs` where:
- `f` is `Nat.compare` (old kind);
- `h` is `x => x + k` (new kind);
- `g` also passes `h` to a big helper over `COPY_SIZE`, so the closure is
  materialised in the copy and the guard rejects it.

Before this branch, `g[n]` was specialised on `Nat.compare`, with its compare
calls direct or inlined. Now every compare is an apply: more steps and more
frames entered.

**Fix.** When the guard rejects a copy, or the key is cached as `worse`, retry
`specialise` with only the positions whose shape is a `known_argument`. That is
the old behaviour exactly.

### S2. The guard is skipped at nesting depth 8 (opt.rs:2048)

**The problem.** At `self.cx.nested >= EARLY_DEPTH` the copy is still made and
used. It isn't simplified early, and `Cost` is never checked. So the 2021 day 15
failure mode the guard exists for (a lambda turned into a closure holding an
array, then shared and copied on every update) is unguarded in deep copy
chains.

**Failing shape.** A chain of eight or more library loops, each passing a
capturing closure to the next. Nested grid helpers in AoC code come close: the
lane's octopus case already needs three levels of shape.

**Fix.** At depth 8, refuse non-`plain` copies (`return None`) and keep plain
ones as now. The other option, checking the cost when the drain reaches the
copy, is too late: the call has already been redirected.

### S3. The guard doesn't count records rebuilt, and Lean's rule is skipped for hole-free record shapes (opt.rs:1928, 2525-2531)

**The problem.** `cost_of` counts `Closure`/`PartialApp` and `Apply` only. Two
gaps follow:

- **Hole-free records.** A record shape with no holes, such as
  `%mk(Nat.compare, Nat.toText)` built locally, passed to a recursive function,
  is `!plain`, because a `Ctor` isn't a `known_argument`. It skips the
  `fixed`/`only_applied` check, because `holes.is_empty() && recursive`. The
  guard can't see `Ctor` builds.
- **Dictionaries with holes.** The same applies to a dictionary with holes that
  the copy passes on to a callee that isn't copied. This is allowed by
  `only_applied`'s `Call` arm.

**Failing shape.**
```
go (d: Ops) xs = match xs | [] => 0 | [x, ..r] => big d x + go d r
```
Here `big` is over `COPY_SIZE` and `d` is built from locals.

The copy rebuilds `%mk(...)` on every iteration where the original passed one
record built once. That is one extra allocation per element. It also changes
the allocation trace. The machine and native code still agree, since both run
the same IR.

**Fix.** Either:
- count non-empty `Ctor` nodes in `Cost::builds`; or
- apply the `fixed && only_applied` condition to every shape that isn't a
  `known_argument`, holes or not. Then a record with a non-match use is
  rejected.

The second is the more principled fix, and the first catches the passed-on
case as well. I'd do both.

### S4. The guard's limit is loosened by the pasted lambdas' own builds (opt.rs `shape_cost`, about line 2089)

**The problem.** `limit = cost_of(g) + Σ cost_of(lambda bodies)`. So a copy that
materialises the shape's closure once per iteration still passes, as long as
the lambda body itself contains one closure build. That is exactly the case the
guard is meant to catch.

**Failing shape.** `g f xs = ... big f x ... g f r`, where
`f = x => ys.any (y => y == x + k)`. The copy builds `Closure(l_f, [k, ys])` per
iteration, plus the inner `any` closure. The limit allows one build (from `f`'s
body), and the count is satisfied by the materialised one.

**Fix.** Count the copy's builds of the shape's own lambdas and heads, the
`Closure(l, _)` with `l` in the shape and the `PartialApp(h, _)` with `h` in the
shape. Require it to be at most the original's (zero, normally). Keep the
aggregate check for the rest.

### S5. The E-RESOURCE depth note now names copies and lifted lambdas (opt.rs:2148; shared.rs:144 `body_name`)

**The problem.** The frame-limit note ("the recursion was deepest in `X` (N
frames pending)") prints global names verbatim. New-kind copies make
`Std.List.map[empty][7]` names far more common than before. Lifted lambdas show
as `Main.f.λ12`, or after whatever global happened to be simplified when the
lambda was first lifted (`lifted` is cached by lambda id). Before, they showed
as "an anonymous function". Frames also merge differently: lambda frames
inlined into the copy now count toward the copy. So a runaway program's report
changes text, though not its kind or exit code.

`[n]` copies are an existing issue, but this branch widens it. Lifted names are
new.

**Fix.** Two small changes in `body_name`, or in a name table built at link
time:
- strip trailing `[n]` copy suffixes back to the source name;
- print lifted lambdas as "an anonymous function", or record the lambda's real
  owner.

**Test.** A runaway `xs.map (x => recurse x k)` checking the note names
`recurse` or `List.map`.

## Follow-ups (file as tickets)

### F1. The steps-rising cases the lane names, and whether they matter

- **(a) Fuel inside a copy.**
  - *What happens.* A pasted lambda's body is inlined from its unsimplified
    form and simplified with the copy's single `FUEL` (200). It used to be
    simplified in the lambda's own body with its own 200.
  - *Steps.* So calls the lambda inlined before can stay calls in the copy:
    more steps per iteration, minus the one apply saved. This is bounded by
    `BETA_SIZE` (48): only lambdas at most that big are inlined; bigger ones go
    through `lifted`, which keeps their own fuel.
  - *Fix.* Give a copy `FUEL × (1 + number of shape lambdas)`, or add `calls` to
    `Cost`.
- **(b) The shared budget can starve old-kind copies.**
  - *Why it can happen.* The old global cap of 64 old-kind copies is gone. New-
    and old-kind copies now share one budget, `max(32768, program size)`,
    charged in simplification order. A large program whose early globals make
    many new-kind copies could exhaust it before reaching a call the old code
    would have specialised. The lane's "2.5× of 64 × 200" argument compares
    against the old cap, but old-kind copies are now uncapped too, apart from
    64 per function.
  - *Fix.* Reserve `64 × COPY_SIZE` of budget for `plain` copies, or exempt the
    first 64 plain copies from the budget. Then never-worse-than-before holds by
    construction.
- **(c) A third, minor case.** Plain copies are now simplified early, while the
  global that made them is still a placeholder (`Cx::global` swaps its kind
  out), so a copy can't inline or specialise that global. This is harmless in
  practice: a global that appears in its own copies is recursive and wasn't
  inlinable anyway.
- **In practice.**
  - *Steps are bounded per stretch.* Steps are counted per stretch between
    operations and ticks, with the default work limit. A terminating program
    would have to be within a few percent of the limit in one operation-free
    stretch for (a) or (b) to change its outcome.
  - *Runaway programs.* They hit E-RESOURCE either way, with the same report
    apart from S5's names.
  - *Frames.* They can't rise. A lifted call enters the one frame the apply
    did, and an inlined lambda's tail call is still in the same position
    relative to the copy's frame.
  - *Conclusion.* I don't expect a reported E-RESOURCE to change in practice.
    The fixes for S1 and (b) are cheap and make it hold by construction rather
    than by measurement.

### F2. The text-literal finding doesn't match the backends (opt.rs:2424 comment)

**What the code does.** Both runners load `Lit::Text`/`Lit::Chars` from the
constant pool with a reference-count clone:
- machine: `code.rs:884-893` (`Instr::Const`, `Value::Text` over `Rc<Units>`);
- native: `n1.rs:4105-4117` (`clone_from` the pool).

So a text literal pasted into a loop or a lambda is not "built on every round".
`Simp::closure` substituting a text capture into a lambda costs a clone either
way, the same as reading `Captured`. I don't see an existing bug there.

**What to do.** Disk's 10% must have another cause: perhaps `respecialise`
making extra copies for text constants, and their effect on inlining or budget.
Re-measure before keeping the explanation. Keeping the exclusion is harmless,
but the comment at `fixed_value` should state the real reason. Note also that
`known_function` (`PartialApp` of `constant`s) still lets texts through, so the
exclusion isn't applied everywhere in any case.

### F3. The budget charges a copy's input size, not what it adds

`cost = size(&body.expr)` is the source body before the copy is simplified.
Inlining in the copy can make it several times larger, so "copies may add up to
the program's size" understates the growth.

Charge the simplified size after early simplification, adjusting `budget` by
the difference. Also add the note the survey asked for when the budget runs out.

### F4. Copies rejected as `worse` stay in the program

They are compiled to bytecode and native code, as are copies made only during
their early simplification. Those inner copies can also be reached from
elsewhere through the cache, for example M1 calling the worse G1.

This is correct, but it is dead code and compile time. Sweep unreachable
globals after `optimize`.

### F5. Stack depth of nested early simplification

Up to 8 nested `Cx::global` calls, each a full `Simp` over a body of up to
`MAX_NESTING` deep with inlining up to `DEPTH` 12, all on the caller's stack.
Check the playground (wasm, small default stack) on a deeply nested program,
or lower `EARLY_DEPTH` there.

### F6. Mutual recursion through `%match` helpers is handled, though not by Lean's rule

**What happens.** A function that recurses only through a split-off helper has
`calls(body, i) == false`, so it takes the non-recursive path. `fixed` is then
trivially true, and Lean's rule is checked one function at a time, not across
the cycle.

**Why it's still correct.** Each copy is a correct instantiation. Termination
holds through `SHAPE_DEPTH`, the per-origin cap and the budget, and a growing
closure (`g (x => p (x + 1))`) stabilises at depth 3. The per-iteration
closures that the depth-3 shape materialises are left to the guard (S3 and S4
make that reliable).

Worth a test, and worth a line in the doc comment, since the lane's write-up
says these "stay generic", which isn't quite what the code does.

## Answers to the brief's questions, briefly

1. **Captures' evaluation time and count.**
   - *Order.* The open values are the closure's caps. They are evaluated once,
     at the call site, as call arguments after the remaining arguments rather
     than at the argument's position. The IR is pure (effects are data), so the
     order changes nothing observable.
   - *Arbitrary expressions.* An arbitrary cap expression can be a hole. It is
     never duplicated: `open` deduplicates only `Local` and `Captured`, and
     `fill` places each value once.
2. **Shadowing.**
   - *Renaming.* None found. The `Renamer` doesn't rename map values again.
     Fresh binders start past the hole parameters. Extras use `body.frame + j`,
     which the original body never reads.
   - *Pasted lambdas.* Their bodies are pasted through `instantiate`, which
     renames.
3. **Lean's rule.**
   - *Direct self-calls and tail calls.* Enforced: tail calls are ordinary
     `Call`s.
   - *Partial applications and aliases.* `PartialApp(g, [p…])` and any non-call
     use of `p` are rejected by `only_applied`.
   - *Gaps.* Not enforced across `%match`-helper cycles (F6), nor for hole-free
     records (S3).
4. **Budget and the cap.**
   - *The cap.* 64 per function can't be exceeded: copies of copies and
     `respecialise` resolve to the origin.
   - *The key.* `function:position=shape` keys distinguish lambdas and
     constants, and share correctly when only the holes differ.
   - *The budget.* It bounds input size, not real growth (F3).
5. **The guard.**
   - *Safety.* Dropping a copy is always safe: the call stays generic.
   - *The count.* Too loose (S3, S4) and skipped at depth 8 (S2).
   - *The fallback.* Too coarse (S1).
6. **Steps and frames.** See F1. Frames can't rise. Steps can rise in S1 and in
   cases (a) and (b), and are unlikely to change a reported E-RESOURCE.
7. **Reference counts.**
   - *Captures as parameters.* A capture passed as a parameter replaces the
     closure's reference with the frame's. The live range is the same: the
     closure was live across the loop too.
   - *Uniqueness.* Where the copy's last use of the parameter is an update
     (a final branch with no recursive call), it can now update in place. That
     is correct, since the count is 1.
   - *Lost uniqueness.* I found no case where an array unique before becomes
     shared, except through a closure materialised in the copy (S2-S4's net).
8. **Text literals.** Not a real existing bug by my reading (F2). The new code
   doesn't apply the exclusion everywhere either: `known_function`'s
   `PartialApp` still admits texts.
9. **Test coverage.** See below.

## Tests to add (smallest that would fail on a wrong copy)

All of these should *run* the program, machine and native (`crates/native/tests/n1.rs`
style, with allocation traces), not only match IR text:

1. **Two different captures, non-commutative.**
   `xs.foldLeft 0 (acc x => acc * a + x - b)`, with `a` and `b` read from input
   and different. This catches a swapped hole order or base. Every current test
   captures one variable.
2. **Two specialised positions, each with holes.**
   `fold2 (x => x + a) (y => y * b) xs`. This catches a wrong `next_open` base
   across positions, and wrong `respecialise` slicing.
3. **One lambda, two capture values, at two call sites in one function.**
   `total a xs + total b xs`, where they share a copy. This catches a cache key
   that wrongly includes, or excludes, the holes.
4. **Constants arriving later.** A `respecialise` case whose result is printed:
   the snapshot covers the IR only.
5. **A captured array updated after the loop.** For example
   `let s = xs.foldLeft 0 (acc i => acc + arr[i]); arr.set 0 s`, with the
   allocation trace showing the set in place on both runners.
6. **A lambda that performs an effect, passed to a loop.**
   `xs.forEach (x => IO.print (x * k))`, or a `State` handler. Check the output
   order and count.
7. **A lifted closure applied over-saturated.** A lambda over `BETA_SIZE`
   returning a function, applied to two arguments where it is made.
8. **For S1.** A function with one old-kind and one new-kind argument whose
   new-kind copy fails the guard. Check that the old-kind copy is still made.
9. **For S3.** A hole-free locally built dictionary passed to a recursive
   function that hands it to a big helper. Check there is no `%mk` inside the
   copy's loop.
10. **For S5.** The runaway-through-`map` depth-note test.
11. **Termination with a growing closure through a `%match` helper (F6).**
    Assert that the IR is produced and the result is right.

## Verdict

**Merge after named fixes: S1, S2 and S3** (each a few lines), plus tests 1, 2
and 5 above. S4 and S5 can merge with this or follow at once. F1-F6 are
follow-up tickets. The speed-up is real and I found no result-changing bug, but
the guard is the only thing standing between this change and the day-15-style
slowdowns, and today it has three gaps.
