# Deciding `if h: a ∧ b` computes the operands it needn't (SW-5160)

23 Dec 2026, Opus, paper only: read at `9a1f4a8188`, probed with that branch's
release binary (this morning's `main` gave the same answers where both were run).
Nothing was built, so the change below is untested; its effect is estimated from
programs with the same binding written by hand.

**Recommendation: do it, as a small low-priority fix.** The reported case (a
computed list of over 30,000 cells) is artificial. The same gap makes an ordinary
test slow: `if h: x ∈ [… 1,000 numbers …] ∧ x ≠ 3` takes 8.9 s to check, and 0.08 s
with the list bound by hand. No kernel change.

## 1. The cause

`bind::decide` (`crates/elab/src/bind.rs`) already has a defence against this. It
first searches with the proposition's costly operands bound as variables
(`bound_decision`): `zeros 50000 = []` is decided as `x = []`, and the program is
`(x => …) (zeros 50000)`. Nothing computes the list. That is why `= []` alone checks.

`shape`, which finds the operands, looks into equations and calls of definitions.
`¬`, `∈` and `≤` are definitions, so they are looked into. `∧`, `∨` and `↔` are data
types (`Term::Data`), so they fall to `_ => Shape::Kept`: no operand is found and the
search runs on the computed proposition. From there:

1. `auto::decide` reads the proposition back (`quote_folded`) and evaluates it with
   gluing off. Both compute the list: `zeros 50000` "steps at once" (its `match` is
   on a known number), and `quote_folded` unfolds such calls.
2. `instantiate` unifies with `Decidable (?p ∧ ?q)`, and `rename_in` writes the list
   as `?p`'s solution, a stack frame a cell. This is where it stops.

So the lane was right about where it stops and that the list is already computed by
then. Keeping gluing on in the search can't help, as it found: step 1's read-back and
`rename_in` each unfold calls that step at once.

The kernel dumps show it: `zeros 5 = []` is stored with `(zeros 5)` as an argument;
`zeros 5 = [] ∧ 1 = 1` is stored with `[0, 0, 0, 0, 0]`.

## 2. What is affected

Checking `if h: …`, whole command, seconds:

| Condition | Result |
|---|---|
| `zeros 50000 = []`, `≠ []`, `¬(… = [])`, `1 ∈ zeros 50000` | checks, about 0.1 |
| `zeros 50000 = [] ∧ 1 = 1`, either order; the same with `∨`, `↔`; `¬(… ∧ …)`; `1 ∈ zeros 50000 ∧ …`; the list in a `let` or a `def` | E-RESOURCE (`∧` checks at 30,000, not at 35,000) |
| `x ∈ [400 literals]`, or `¬` of it | 0.09, 0.07 |
| `x ∈ [400 literals] ∧ x ≠ 3`; `∨ x = 3` | 1.84; 1.80 |
| `x ∈ [1,000 literals] ∧ x ≠ 3` | 8.87 |
| the same with the list bound by hand (a helper's parameter), 400 and 1,000 | 0.07, 0.08 |
| the deep `∧`, `∨`, `↔`, `∈ … ∧`, `¬(∧)` with the list bound by hand | all check, under 0.1 |
| a text of 60,000 characters, `.toList` too, with `∧` | checks |
| no `h` (`if a ∧ b`), and `test … := a ∧ b` | not affected |

The membership rows are slow for a second reason: computed, `x ∈ [a, b, …]` is a chain
of `∨`, whose decision grows with the square of the list (SW-6572, SW-7226). Bound, it
is one `List.decMem`.

How often it matters: a one-line search of `aoc/`, `games/rogue`, `tools/fmt` and std
found one line with `∧` beside an `if h:`, and there `∧` joins two `if`s. No code in the
repository gains today. The gain is for users, and that adding `∧ x ≠ 3` to a condition
stops costing seconds.

**Not fixed by this: proofs by `auto`.** `[auto h: xs ≠ []]` on `zeros 50000`, and
`byDecision` on it, stop in the same walk by another route (`auto::prove`), which has
only the proposition's value. One case there is worse and quite ordinary:
`theorem t: 999 ∈ [0, …, 999] := byDecision` (or `:= auto`) fails, "too large to write
out", and takes 0.4 s at 400 elements. A direct `[auto h: 0 ∈ xs]` argument takes 0.09 s,
through SW-6572's shortcut. The likely reason (inferred, not traced): `byDecision`'s
`p` is solved by unification, which writes the membership as its chain of `∨`, so the
shortcut no longer sees a `List.Mem`. That deserves its own ticket, and matters more
than this one.

## 3. The change

In `shape`, add an arm for `Term::Data(d, [p, q])` where `d` is `And`, `Or` or `Iff`
(`Builtin::And`, `Or`, `Iff`): take the shape of each side, and rebuild with a new
`Shape::Data(d, parts)` in `Shape::build`. About 20 lines. Neither side can depend on
the other, so operands are numbered straight through, as for an equation.

Rejected:

- **Keep calls as written in the search** (gluing on, `quote_as_written`,
  `rename`'s `at_once_as_written`; the "goals as written" work, D2541, SW-5989). It
  would work against D484/D2535, by which procedures are matched against what the
  proposition computes to (`y < 10` by `Nat.decLessEq y 9`), for every proposition. That
  machinery isn't needed here, since `bind::decide` still has the written term.
- **Build `Decidable.and` directly from the two sides' decisions.** It would pass over a
  user's own instance for a conjunction, which is tried first today (probed).
- **Make `rename_in` not recurse.** The term would still be 50,000 deep, and membership
  still quadratic.

## 4. Risks

- **A proof about a function with such a condition could stop checking.** This is the
  one to watch. The search itself falls back to today's when the bound one finds nothing,
  but when it succeeds the function's body changes: `x + 1 < n ∧ …` may be decided by
  another procedure, or sit under a binder, and a proof that unfolds the function sees
  that. Operands stuck on a variable are put back in place (`substitutable`), which
  covers most. The same change was accepted for conditions without `∧`. If a proof does
  break, stop and report it.
- **An instance for particular values inside a conjunction** (one for `zeros 3 = []`)
  may lose to the general one, as it already does outside a conjunction.
- **Soundness:** the kernel is untouched and checks the result as now.
- **Evaluation:** `Decidable.and` already takes both sides' decisions as arguments, so
  binding the operands first should run nothing new. Check that the native and
  JavaScript back ends don't skip the right side today; if they do, binding its operand
  would lose that.
- **Size and time:** terms shrink or gain a binder per costly operand. A condition the
  bound search can't decide is searched twice, as others already are.

## 5. Implementer's brief

Opus (elaborator core, small), expected 25 min. Files: `crates/elab/src/bind.rs` (`Shape`,
`build`, `shape` and its doc comment). No syntax or guide change.

1. Add the arm. Operands under `¬`, and under nested `∧`/`∨`, follow by recursion.
2. New `examples/accept/if-h-compound-operands.sw`, failing before and passing after:
   `zeros 50000 = []` with `∧` on either side, `∨`, `↔` and inside `¬(… ∧ …)`; the list
   in a `let`; `1 ∈ zeros 50000 ∧ 1 = 1`. Add `x ∈ [100 literals] ∧ x ≠ 3` if a work
   count is easy to assert; don't assert a time.
3. In the same file, what must stay: a user's instance for `x = 1 ∧ x = 1` is still the
   one used; a proof that unfolds a function whose condition is `x + 1 < n ∧ x ≠ 3`.
4. Look at the kernel dump (`STITCHWORT_DUMP_KERNEL`, `STITCHWORT_DUMP_KERNEL_RAW=1`) of
   `zeros 5 = [] ∧ 1 = 1`: `zeros 5` must be there, not the list.
5. Answer the back-end question in section 4 with a small `run` before and after.
6. Run by name: the new example, `if-decidable`, `if-h-on-bool`, `decide-iff`,
   `decide-dependent-if`, `bind-fallback`, `array-copy-decided-if`. Example hashes may
   move: re-record them. The verifier adds `scan_tests::` and `undo::tests::`; Overmind's
   whole-AoC and roguelike check covers the proof risk.

## 6. Not checked

The change itself; whether the back ends run the right side of `if h: a ∧ b` lazily;
multi-line conditions in the repository search; the cause given for `byDecision`.
