# Reading a list after setting it: `Desk.backOnce` (SW-7842)

24 Dec 2026. From finding 2 of [second-service.md](second-service.md): a true, ordinary fact about the lending desk that its author gave up on after six minutes. Every claim below is marked *ran* (checked with the compiler of main at batch 14) or *read* (from `crates/elab/src/cases.rs`).

## The proofs, with today's compiler

Both are now in [second-service/tools.sw](second-service/tools.sw), statements as asked:

```stitchwort
theorem Desk.backOnce ∀ (desk after: Desk) (id: Nat) (given: desk.giveBack id = Ok after):
    after.giveBack id = Err AlreadyBack :=
  match found: desk.loan id with
    | Some loan =>
      match back: loan.back with
        | False =>
          match zero: id == 0 with
            | False =>
              let read := List.getSetFound desk.loans (id - 1) { loan | back = True } loan found
              cases
```

`Desk.backKeepsOthers` (another id's loan is unchanged) has the same three matches, one more on `other == 0`, `arithmetic` for `other - 1 ≠ id - 1`, and `List.getSetOther`.

Time, for an agent that knows the tools (clock times, so not a person's): `backOnce` checked on the third attempt, two minutes after starting; `backKeepsOthers` on the first, in under a minute, by copying the shape. The six minutes were not lost on difficulty but on not knowing the recipe: **decide the program's own tests with `match name:` first, state the one library fact, then `cases`.** Nothing in the guide says so for a fact about a list. The arms that can't happen (`None`, `True`) need not be written: `W-UNREACHABLE` says each can be deleted.

The recipe is fragile, which is the real finding (*ran*, each a variant of the proof above, `read` always in scope):

| Matched before `cases` | Result |
|---|---|
| `id == 0`, then `desk.loans.get (id - 1)` | proved (`loan.back` need not be matched) |
| `desk.loan id`, `loan.back`, `id == 0` | proved |
| `id == 0`, then `desk.loan id` | fails: `cases` splits `desk.loans` first; `loan` "is replaced by `value✝`" |
| `desk.loans.get (id - 1)` only | fails: `cases` splits `desk.loans` first |

A user has no way to predict the third row from the second.

## Wrong turns, and why

| What was written | What came back | Cause |
|---|---|---|
| `cases` | 19 open cases; the first has the splits `desk.loans.get (id - 1) = Some value✝` and `List.get (desk.loans.set (id - 1) { value✝ \| back = True }) (id - 1) = None`, goal `Err NoSuchLoan = Err AlreadyBack` (*ran*) | `cases` knows no library facts but `@[reading]` theorems, which say what a `Bool` test means (*read*). It can't know that a `get` after a `set` finds something |
| `cases then byFacts [List.getSet, List.getSomeLt]` | `E-FACTS`, "left open: `Err NoSuchLoan = Err AlreadyBack`" (*ran*) | The goal of the open case is false; the case is closed only by contradicting a split equation. `byFacts` works back from the goal's head and never looks for a contradiction (*ran*, also with a lemma concluding `≠ None`) |
| `match found: desk.loans.get (id - 1)`, then `let read := List.getSet …`, then `cases` | the first split is `desk.loans = [head✝, ..tail✝]`, then `List.set [head✝, ..tail✝] (id - 1) … = [head✝, ..tail✝]`; `found` and `read` now read `List.get [head✝, ..tail✝] (id - 1) = …` and close nothing (*ran*) | `cases` has two routes into a list (*read*): the survey before a split (`Finder::shared`, SW-939), when two chains of stuck calls end at the same list, and the last resort, when a case is otherwise open. With `id == 0` matched first the same facts prove it and the list is never split (*ran*); with only `found` in scope the list is split last (*ran*). Which route fires first here I did not determine: the path shown is the second try's (`thrifty`, which splits what hypotheses wait for first), not the first's, and there is no trace switch for `cases` |
| `if zero: id == 0 then … else …` | `given` still reads `match if id == 0 then None else Some loan with …` (*ran*) | `if h:` gives the proof `¬(id == 0)` and rewrites nothing, as the guide says; `match zero: id == 0 with` rewrites the test in the goal and in `given` (*ran*) |
| `theorem List.getSetFound` in the program | `E-STD-NAMESPACE` (*ran*) | as designed; the message says what to write |

The author's `W-MATCH-NOT-FOUND` on `loan.back` was not reproduced exactly; after the `if zero:` above a `match back: loan.back` finds nothing to rewrite, for the same cause.

Underneath the third row is a gap that surprised me (*ran*, three lines):

```stitchwort
theorem clash ∀ (f: Nat → Option Nat) (none: f 0 = None) (some: f 0 = Some 1): Void := cases
```

fails: "`cases` found nothing to split on, and nothing closes the goal". `cases` sees a contradiction in one equation between two constructors, and in `e = True` beside `e = False` (`bool_clash`), but not in `e = None` beside `e = Some v` for the same stuck `e` (*read*: the header of `cases.rs`, closer 2). As I read the split's code (not traced), the proof above works only because `cases` meets `(…set…).get (id - 1)` as something the goal waits for, splits it, and the split rewrites `read` into `None = Some …`.

## What would make it easy

1. **Library, done here:** `List.getSetFound: xs.get i = Some x → (xs.set i v).get i = Some v`, in `List/Zip.sw`. It asks for the fact a program has (what was there) instead of a bound on the index, and saves the `List.getSomeLt` step. `List.getSetOther` already had the right shape. It does not make `cases` alone close the theorem: no shape of lemma can, since the value set (`{ loan | back = True }`) has no name until the loan is matched, and `cases` applies no `∀` fact (*ran*: a `let` of the partly applied lemma gives the note "is a rule `cases` doesn't apply").
2. **Compiler, small: two facts that give one term different constructors are a contradiction.** Extend `bool_clash` from `Bool` to any data type: `e = C …` beside `e = D …` closes the case, by `Eq.trans` and the closer for two constructors that is already there. It adds no splits, so it can only close cases that are open today; proof terms move only where a case now closes earlier. Cheap test of whether it pays: count, over std and `tools/fmt`, the `cases` whose path ends in such a pair (a counter in the closer, one run), before writing the proof term.
3. **Compiler, to investigate before proposing: `cases` shouldn't take a list apart while a fact about `get` or `set` of the whole list is unused.** First step is a trace switch for `cases` (which route chose each split, in which try): it would have settled the third row of the table in a minute, and is worth having whatever follows. With 2 in place the split may stop mattering here, since the clash is seen before any split once both facts are in scope; so do 2 first and rerun the four variants above.
4. **Compiler, larger: `byFacts` (or `cases then …`) closing a false goal from a listed lemma that contradicts a hypothesis.** With 2, `cases then byFacts [List.getSetFound]` would be the whole proof if `byFacts` tried, when the goal's head matches nothing, each listed lemma forwards against the hypotheses and looked for a clash. This is SW-608 item 1 (a case's own split equations can't be named or used to fill `t`) from the other side, and the one that would turn the nine lines into one. Predicted saving is from this one proof only; the last two ideas of this kind saved far less than predicted, so pilot on the desk and on `Graph/Search.sw`'s `getSet`/`getSetOther` uses before building.
5. **Message:** when a case is left open with `e = C …` among its splits and the goal false, say "this case holds only if no fact contradicts `e = None`; `match name: e with` before `cases` lets you state one". Today's note 3 ("give this case's proof as `cases then t`") points at a route that can't name `value✝`.
6. **Guide:** chapter on proofs, or the proving guide's `cases` entry: the recipe in bold above, with this theorem.

Compared tickets: SW-7802 (a call alike on both sides) and SW-7729 (`reify`) are not this; SW-4494 (substituting `x = C`) is about variables, and 2 is its neighbour for stuck calls; SW-608 items 1 and 2 are 4.
