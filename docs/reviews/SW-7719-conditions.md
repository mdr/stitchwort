# Review: `cases` on a dependent `if`, the `else` of a named `||`, and E-AUTO-STUCK's advice (SW-7719, SW-7701, SW-7700, SW-7691)

Reviewed: `lane/SW-7719` at `39973f419f` (five commits), by reading the
changes to `matching.rs`, `auto.rs`, `omega/read.rs`, `logic.rs` and
`checking.rs`, and by running programs with the branch's compiler and the
base compiler (`ver-batch5`), both on the branch's std. The programs are in
[SW-7719-probes](SW-7719-probes/). No builds.

## Verdict: merge

Nothing wrong was found: no term the kernel refused, no proof of a false
statement, no error that got worse. Three small follow-ups on the advice
(findings 1 to 3), one gap left in `cases` (finding 4), and the timing
question is not answered to the precision it deserves (see "Time").

## 1. `cases`, the proposition kept (`matching.rs`)

**Kernel-refused terms, or a worse message.** None found.
`cases-kept-proposition.sw` has ten theorems over functions written `if h: …
then` whose branch keeps `h`: both branches keeping it (`¬(n ≤ 10)` in a
field of the `else`), two nested `if`s, a condition of three parts, an `∨`,
the same condition twice, the proof passed through a function, two
arguments. On the base nine fail, and not with a clear `E-CASES`: seven are
`E-TYPE-MISMATCH` ("expected `True = True`, but this has type `n ≤ 10`") and
two `E-MATCH-MOTIVE`. On the branch nine check and one is unchanged
(finding 4). `cases-false-statements.sw` has five false statements about
the same functions: `E-CASES` with the same splits named, word for word, on
both compilers. The 33 `examples/reject/cases*.sw` give the same codes on
both.

**Which proof is found for what worked.** It can't change: the new attempt
runs only where every earlier one returned nothing, takes its own snapshot,
and is kept only if `motive_checks_now` accepts its motive; otherwise the
snapshot is restored and the old path (carried, or the error) follows as
before. The hash snapshots agree: only the new example's entries are new.

**`kept_if` counting arguments.** It makes the same assumption as
`decided_if`, already there: the helper `Decidable.elim` computes to takes
seven arguments, the decision at 2, the test at 5, its equation at 6. If the
helper's arity changes, both return `None`, the attempt generalises as usual,
its motive fails `motive_checks_now`, and `cases` reports as it did before
this change; `examples/accept/cases-dependent-if.sw` would then fail, which
is the alarm. If the arity stays seven and the order changes, the wrong
argument is kept and again the motive doesn't check. In neither case is
anything unchecked accepted. A debug assertion in `elim_helper` that the
helper takes seven parameters would say so at the place it goes wrong, not
through a failing example; small, optional.

## 2. `¬(p ∨ q)` read as `¬p` and `¬q` (`auto.rs`, `omega/read.rs`)

`neither-holds.sw`: three-way and nested disjunctions on both sides
(`¬((a = 1 ∨ b = 2) ∨ (c = 3 ∨ d = 4))`), inside a conjunction, on `Int`,
with a `let h: ¬(…) := (e => match e with …)` whose proof is itself a
lambda, under two lambdas' binders (`xs.map (i => xs.foldLeft 0 (acc j =>
if h: i >= xs.length || j >= 3 || acc >= 100 then acc else acc +
xs.getLt i))`), in a `match` arm after a `let`, and after five introduced
hypotheses. All check on the branch, by `auto` and by `arithmetic`; on the
base the `arithmetic` ones are "facts: none in scope" and the `getLt` ones
`E-AUTO-STUCK`. The index arithmetic for a lambda proof is right: the body,
under `[…, x]`, is shifted above its own binder to make room, and
instantiating `x` with `Inl (Var 0)` brings the free variables back and
leaves `Var 0` as the new `held`. The nested cases above go through that
path twice (each part made is a lambda, taken apart again), and the kernel
took every one.

Two that don't check, on both compilers, and aren't this change's to fix:
`auto` on a goal that still has its `∀`s (`E-AUTO-NONE`), and
`¬(p ∨ q) → p = False` for `Bool`s `p`, `q` (`E-AUTO-STUCK`).

**Proofs found in existing code.** One example's hash moved, `splitIt` in
`lint-if-name-not-firing.sw`: its `else arithmetic` has `h: ¬(a < b ∨ b ≤
a)` in scope, which used to be ignored and is now a contradiction, so the
proof is by that. The statement is the same and the proof is checked. The
same will happen to any `arithmetic` or `auto` with a `¬(… ∨ …)` in scope
whose goal now follows more directly; only hashes move.

## 3. The advice in `E-AUTO-STUCK`

Every piece of advice the message gave, followed as printed, checks
(`advice-followed.sw`, which checks whole): the condition without its name
and the nested `if`s for `&&`; without its name and one test after another
for `||`; the opposite test for `!(…) ||` and `!(…) &&`; two hypotheses and
`p → q` for a statement's `∧` (also where the `∧` is a parameter's type);
and the bracketed `(i < xs.length ∧ x < 3) && …`, whose suggestion prints
without the brackets and still means the same. Where the left side
wouldn't settle it (`x < xs.length && xs.getLt i == x`; a `Bool` left side)
the old message stays, as it should. The advice appears inside another
`if`'s branch and in a `let`.

Findings, all wording:

1. **Three sides: no advice where the first side is the one needed**
   (`stuck-more.sw`, `d7`; `stuck-advice.sw`, `c4`). `if h: i < xs.length &&
   x < 3 && xs.getLt i == x` gets the old message, "it involves values that
   aren't known here", because only the nearest `&&`'s left side (`x < 3`)
   is tried. The same for a right side in brackets, `i < xs.length && (x < 3
   || xs.getLt i == x)`, and for `j < i` with `i < xs.length` together.
   Leaving out the name does work in all three, so the advice would be
   right; it just isn't given. Keeping every enclosing left side, and trying
   them together, would cover it.
2. **Three sides of `||`: the suggestion drops a side** (`stuck-advice.sw`,
   `c6`). For `if h: x < 3 || i >= xs.length || xs.getLt i == x` the note
   says "leave out the name (`if xs.length ≤ i || …`", without the `x < 3
   ||` in front. Someone copying it loses a case. It also prints the left
   side as computed (`xs.length ≤ i` for `i >= xs.length`), which is fine
   but not what was written.
3. **"Leave out the name" when a branch uses the name.** The first
   suggestion breaks a branch that mentions `h`. The second (nesting) is
   the one that works then; the note could say so, or give only that one
   when `h` is used.

## 4. A gap left in `cases`

`cases-kept-proposition.sw`, `tinyKeeps`: with `def isSmall (n: Nat): Bool`
and `if h: isSmall n then Some { value = n, ok = h }`, `cases` is still
`E-TYPE-MISMATCH`, "expected `isSmall n`, but this has type `True = True`",
the same as on the base. The condition is a `Bool` function's call, not a
decided proposition, so there is no decision whose proofs can be carried.
Worth a ticket; not a reason to hold this.

## Time

Wall clock only, one or a few runs each, on a machine whose load average was
about 165 at the time, so treat these as "no large change", no more. The 33
failing `examples/reject/cases*.sw`, each checked alone: 132 s in all on the
branch, 151 s on the base, the slowest (`cases-step-budget.sw`) 33 s against
48 s; the differences are noise in both directions. `many-facts.sw` (40
hypotheses `¬(x = k ∨ (y = k ∨ x + y = k))`, so 120 more parts to read, with
one `arithmetic`, three `getLt`s that succeed and one that is stuck): 11.5
to 19.2 s on the branch over five runs, 11.7 to 17.3 s on the base, the
fastest runs equal. That one stuck goal also runs `how_to_write` only when a
`∧` or `∨` is beside it, so plain stuck goals pay nothing new. A count of
steps on a quiet machine (the verifier or Overmind) would settle whether
reading the extra parts costs a few percent; I couldn't see it.

## Not done

The std's own failing `cases` (there are none in a std that checks: I took
the rejected examples instead), anything through the language server, the
snapshots, and a whole-std or whole-examples check.
