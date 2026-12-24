# When `cases` takes a computation apart without end

SW-8091's finding 1. A sketch: nothing here is built.

**The problem.** `lendKeepsBooks` is stuck on `lend book reader today`, whose
transaction is sealed. `cases` splits the call as data, into `Done value✝` and
`Call o✝ rest✝`. The handler then runs `rest✝ (Known library way)`, which is
split into `Done` and `Call` in turn, and so on until the steps run out. Nothing
is known of `rest✝`, so every round has the same goal as the one before.

**The sign.** *The value about to be split is a field of an earlier split of its
own type, applied to arguments.* `cases` already refuses the field itself: a
value of a recursive type is split once, never a part of an earlier split
(`Finder::split_field`, asked by `last_resort_atom`), which is why it doesn't
follow a list down. `Comp` counts as recursive, but its recursion is under a
function (`rest: answer → Comp …`), so what comes back is `rest✝ x`, not
`rest✝`, and the comparison misses it. The change is to compare the head: a
neutral value whose head is a variable that is a field of an earlier split's
constructor, where the split was of the same type. It names no ability, no
library and not even `Comp`: a user's own tree with `children: Nat → Tree` is
the same.

**When it would be wrong.** Where both `Done` and `Call` of the second split
close without knowing what the continuation does: a handler that looks at a
bounded number of operations, or a hypothesis that refutes either answer.
Counted with the trace, over the files that use `cases`:

| | Files | That split such a value | Tries that did, and proved the theorem |
|---|---|---|---|
| `examples/accept` | 127 | 2 (`cases-inside-a-helper`, `cases-no-operations-left`) | **0** of 10 |
| the library | 76 | 0 | |

In those two files every try that split a continuation failed, and a later try
that didn't proved the theorem. The failing tries made up to 371 cases each, so
the stop would also save time: `cases-inside-a-helper` takes 45 s to check now.
Not counted: `aoc/`, `tools/fmt`, the roguelike and the guides.

If a proof did turn out to need it, the stop could come last instead: only where
no other split is left, and only for the second continuation, not the first.

**What could go wrong in building it.** The later tries are asked for by what
the earlier ones meet (`Wants`: a variable of an empty type, a call split as
data). A try that stops sooner must still have met it. By reading, both files
above do (the operation of the empty row is bound by the same split as the
first continuation), but that should be a test.

**The message.** The case is then open, `E-CASES`, stuck on `rest✝ …`. It
should name the call the user wrote (`Run::split_call`, kept already), not
`rest✝`. For an ability of the user's own:

> `cases` can't see what `restock shelf` does: it took the call apart into its
> first operation and the rest, and the goal waits for the rest, which could be
> anything.
>
> Note: rewrite the goal with a theorem that says what `restock shelf` is
> (`rewrite restockIs then cases`), or prove what you need of it as a theorem
> of its own and use it here.

Followed by today's `match reify` offer, which is right when only the first
operation matters.

**Pointing at `Sql.Closed.aroundIs`** without naming it in the compiler: when
the call computes to one that can't unfold (a definition of an abstract type's
module), name that definition (`Sql.Closed.around`), and offer the theorems in
scope that are equations, under any `∀` and `∃`, with a call of it on one side.
`Sql.Closed.aroundIs` is `∃ closed => ∀ … => Sql.Closed.around body = …`, so it
is found by its statement, as a user's own `restockIs` would be. If none is
found, only the definition is named. The search is over statements, on the error
path only; how many theorems it would read has not been measured.
