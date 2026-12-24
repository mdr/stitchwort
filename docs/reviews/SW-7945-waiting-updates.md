# Review of lane/SW-7945 (SW-7945, SW-7942, SW-7946)

Independent review, 24 Dec 2026, by programs only (no builds, no suites).
Diff: `git diff 20a80ef66f lane/SW-7945`. Compilers: the lane's
(`lane-7945r/new`) against the baseline `ver-batch28/stitchwort`, both on
main's std. The probe files are `p/*.sw` in the review's scratch folder
(`lane-7945r`); the ones quoted below are small enough to retype.

## Verdict: merge, with follow-ups

- **Nothing accepted before is refused now, and nothing ran in the wrong
  order**, in any probe. No false statement got through (b). No time
  blow-up in (b).
- Three follow-ups, none blocking: (c)'s note misleads on number
  conversions (F1, the one I would fix soonest: it fires on very common
  mistakes); a waiting update doesn't get (b)'s second check (F2); a
  waiting update can't change a type parameter and its error doesn't say
  so (F3). Two message remarks (F4, F5) and one fault of `arithmetic`
  itself that predates the lane (F6).

What I did not check: the terms themselves (the CLI prints no hashes, and
`STITCHWORT_DUMP_IR` printed nothing for these small functions, so
"same term" below means same output on `run`, `--machine` and `--js`);
updates inside `cases` or a tactic's `then`; lint hints that re-run a
check. The lane's two hash snapshots are new files, so they say nothing
about old programs either: the batch's `hash_stability::examples` and
`::projects` are the check that no existing term moved.

## Regressions and order: none found

### (a) Order of running (`p/a1.sw`, `p/a2.sw`, `p/a7.sw`)

Each unannotated function beside the same one with the base annotated;
the old compiler refuses the unannotated ones (`E-CANNOT-INFER`), so the
comparison is new-unannotated against new-annotated. Identical output on
`run`, `run --machine` and `run --js` for all of:

```
def args (ns: List Nat): {State Book, IO} List Nat := ns.map (page =>
  other (tick "first" 0)
    { (IO.print "base1"; State.get ()) | id = tick "id" page, due = tick "due" (page + 1) }
    (tick "second" 1)
    { { (IO.print "base2"; State.get ()) | id = tick "id2" page } | due = tick "due2" (page + 1) }
    (tick "third" 2))
```

prints `first base1 id due second base2 id2 due2 third`, once each, as
written. Also: fields written out of declaration order
(`{ … | due = …, id = … }` runs `due` then `id`, as the annotated one
does); a waiting update in a `let` followed by other performing lines and
a second update of the first; a waiting update in a handler clause
between `State.get` and `resume`; two updates waiting on two different
unknowns, one per nested lambda.

### (a) Programs the old compiler accepted (`p/a3.sw`, `p/a5.sw`)

The three places that treat `E-CANNOT-INFER` as information
(`numbers.rs` `speculate`, `apply.rs` `lambda_arg` and
`finish_application`) and the in-place lambda trial. All accepted by both,
same output:

- an update as an operand: `{ book | id = n } == target`, `target ==
  { book | id = n }`, in a list beside a typed item, in an `if` branch
  beside a typed one, under `Some`;
- a lambda holding an update, passed before the argument that says its
  type: `pick (n b => { b | id = n }) book`, `pick2 4 (n b => …) book`,
  `(b => { b | id = 9 }) book`, `books |> List.map (b => …)`.

Newly accepted, all reasonable: `match { book | id = n } with`,
`{ book | id = n }.due`, updates inside updates, `(pick (n b => { b | id
= n }) book).id`, `let f := b => { b | id = 9 }` then `f book`, and
`((x => { x | id = 1 }) { id = 1, due = 2, title = "t" }).id` (the
literal's field-name default settles the update).

### (a) Errors (`p/a3.sw`, `p/a6.sw`, `p/a8.sw`)

All better than before, and the later mistake is the one reported:

| Program | Old | New |
|---|---|---|
| state is `Nat`, `{ book \| id = n }` | `E-CANNOT-INFER` | `E-UNKNOWN-FIELD`: `Nat` has no field `id` (same as annotated) |
| `{ book \| idd = n }` | `E-CANNOT-INFER` | `E-UNKNOWN-FIELD`, lists the fields |
| `{ book \| id = "x" }` | `E-CANNOT-INFER` | `E-TYPE-MISMATCH` at `"x"` |
| update fine, `let z: Text := n` after it | `E-CANNOT-INFER` at the update | `E-TYPE-MISMATCH` at `n` |
| `{ p \| n = k + 1 }` on `Pos` (proof field) | `E-CANNOT-INFER` | `E-RECORD-UPDATE`, as annotated |
| `{ s \| radius = k }` on a two-constructor type | `E-CANNOT-INFER` | `E-UNKNOWN-FIELD` "no shared field", as annotated |
| `let g := b => { b \| id = n }`, never used | `E-CANNOT-INFER` | the same error, same place |
| `let g := b => ({ b \| id = n }).id + 1` | `E-CANNOT-INFER` at the update | `E-CANNOT-INFER` at `.id` ("can't tell what the value is, so can't look up `.id`") |

In a theorem's statement, `(x => { x | count = 1 }) b = { b | count = 1 }`
checks by `byComputing` on both.

### (b) Soundness (`p/b1.sw`)

Still refused, with the same error as before: the wrong branch
(`if n == 0 then Some { n, ok = arithmetic } else None`), the wrong
branch under `!`, a shadowing `let n := 0` and a shadowing lambda
parameter in the `else`, `if a == 0 || b == 0 then (a = 0 by
arithmetic)`, a test that performs (`if (IO.print "t"; n == 0)`).
Newly accepted, all true: `if !(n == 0) then Some { n, ok = arithmetic }`;
the fact of an outer `if` under an inner one on another variable; and the
dead branch `if n == 0 then None else if n == 0 then Some { n = 0, ok =
arithmetic } else …`, where `1 ≤ 0` follows from `n ≠ 0` and `n = 0`
(correct: the branch can't run). `Int` tests give their fact too
(`if i == 0 … else if i < 0 …`; the goal there needed more than the
facts and failed as before).

### (b) Time (`p/d_fail_N.sw`, `gen.py`)

A chain of N plain `if x_i == 0 then 0 else …` with `let h: 0 < z :=
arithmetic` (unprovable) at the bottom; user CPU seconds of `check
--no-cache`, most of which is loading std:

| Levels | Old | New |
|---|---|---|
| 3 | 1.45 | 1.41 |
| 6 | 1.50 | 1.34 |
| 9 | 1.39 | 1.38 |
| 12 | 1.39 | 1.40 |
| 15 | 1.45 | 1.40 |
| 18 | 1.43 | 1.44 |

Flat: the second check doesn't multiply by level. The same chain with a
goal the facts prove (`N ≤ x0 + … + x(N-1)`) is as flat (1.35 to 1.47 at
3 to 15 levels), and is accepted up to 6 levels; see F6 for 7.

## Follow-ups

### F1 (c): the note points at `Int.pow` and `Text.take` for a missing conversion

`p/c1.sw`. Old: no note. New:

```
def c01 (i: Int) (n: Nat): Int := Int.mul i n
                                            ╰── expected `Int`, but this has type `Nat`
   Note: `Int.pow` takes a `Nat` as this argument
```

The same note on `Int.add i n`, `Int.sub i n`, `Int.div i n`, `Int.mod i
n` and the dot form `i.mul n`. Nobody who wrote `Int.add i n` wants
`Int.pow`; they want `n.toInt`, which the operator form's error already
says (`i * n`: "a `Nat` becomes an `Int` with `.toInt`"). Likewise:

```
def c03 (t: Text) (n: Nat): Text := Text.append t n
   Note: `Text.take`, `Text.drop` and `Text.repeat` take a `Nat` as this argument
```

The rule (same namespace, same result type, same other parameters) finds
"another function of this shape", which is "another way to make the same
thing" only for constructors-by-another-name like `Route.on`/`Route.fixed`.
The one good std hit in my probes was `Text.join xs t` ("`Text.joinWith`
takes a `Text` as this argument"). Suggested narrowing, any of: no note
when the argument's and the parameter's types are both number types (or
there is a known conversion between them, where the conversion is the
advice); no note when the returned type is also the type of another
explicit parameter (`Int -> Int -> Int`, `Text -> Text -> Text`: an
operation on the type, not a way to make one). The second rule alone
removes every misleading case I found and keeps `Route.fixed`,
`Fence.ofFeet` and `Text.joinWith`.

No note (correctly) on 16 other mismatches tried: swapped arguments to
`List.append`, `List.take`, `Text.split`, `Text.replace`, `Text.padLeft`,
`Nat.add n i`, `Rat.add r i`, a `Set` or `Array` where a
`List` goes.

### F2 (a)+(b): a waiting update misses the `if`'s fact

`p/b1.sw`. With the base annotated this checks; waiting, it doesn't:

```
type Pos = { n: Nat, ok: 0 < n }

def waits (ns: List Nat): {State Pos} List () := ns.map (k =>
  let p := State.get ()
  if k == 0 then () else State.put { p | n = k, ok = arithmetic })
```

```
[E-ARITHMETIC] `arithmetic` can't prove `1 ≤ k`
  Note 1: facts: `1 ≤ p.n` (p.ok)
```

(Old: `E-CANNOT-INFER`; with `let p: Pos := …`, both new features
together accept it.) The update's fields are elaborated when it is
resumed, after the `if` has been checked plainly and found nothing to
retry for. The same must hold for an `auto` or a left-out proof field in
a waiting update. Not a regression, but it is the two halves of this
branch not meeting, in exactly the service-handler shape (a) was written
for.

### F3 (a): a waiting update can't change a type parameter, and doesn't say why

`p/a8.sw`:

```
type Box (a: Type) = { item: a, count: Nat }

def changeInfer (ns: List Nat): {State (Box Nat)} List Text := ns.map (k =>
  let b := State.get ()
  let c := { b | item = "t" }
  c.item)
```

New: `E-TYPE-MISMATCH` at `"t"`, "expected `Nat`, but this has type
`Text`". With `let b: Box Nat := …` it is accepted. The code comment says
so ("a waiting update never changes a parameter"), `docs/syntax.md`
should, and the error could carry the note that annotating the base
allows it. (Where the update has an expected type, `{ b | item = "t" }`
as the lambda's result of type `Box Text`, both compilers give "`State`
is used with different arguments: `Box Text` and `Box Nat`", pointing at
the whole lambda: older than this lane, same cause.)

### F4 (b): the error after a failed second check hides that the fact was tried

`def wrongBranch (n: Nat): Option Pos := if n == 0 then Some { n, ok =
arithmetic } else None` reports, as before the change, "facts: none in
scope" and the model `n = 0`. A reader who has learnt that the `if` gives
its fact sees no trace of it. Reporting the second check's error (facts:
`n = 0`) when both fail on the same `arithmetic` would explain itself.
No worse than before; could be better.

### F5 (a): `Nat` "has no shared fields"

`{ book | id = n }` on a `Nat` says "`Nat` has no field `id`. Note: it has
no shared fields": the wording for a several-constructor type, odd for a
number. Same text with the base annotated on the old compiler, so not
from this lane; it is only reachable more easily now.

### F6 (older than the lane): `arithmetic` gives up at seven `≠` facts, with a model that breaks one

Found through the deep chain: 7 levels of `if x_i == 0` fail where 6
pass. It is `arithmetic`, on both compilers:

```
theorem deep (x0: Nat) (h0: x0 ≠ 0) … (x6: Nat) (h6: x6 ≠ 0):
    7 ≤ x0 + x1 + x2 + x3 + x4 + x5 + x6 := arithmetic
```

```
[E-ARITHMETIC] `arithmetic` can't prove `7 ≤ x0 + … + x6`
  Note 1: facts: `x0 ≠ 0` (h0), … `x6 ≠ 0` (h6)
  Note 3: an integer model …: x0 = 1, x1 = 1, x2 = 1, x3 = 1, x4 = 1, x5 = 1, x6 = 0
```

The model has `x6 = 0` against the listed fact `x6 ≠ 0`: a limit on case
splits reported as a counterexample. With 6 facts it proves the goal.
Worth its own ticket: say that the limit was reached. In the `if` chain
the error is the plain check's ("facts: none in scope"), which hides this
further (F4).
