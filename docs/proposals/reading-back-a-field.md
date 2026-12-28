# Reading back a field of a written-out record

**Status:** proposal, 28 December 2026 (SW-8799, from SW-8789). Option C and
"Beside C" are built (SW-8915); the rest is as it was before that. Programs were run
with batch 94's compiler; what was only read in the code says so.

**Recommendation.** Don't change the read-back that proofs use. Let `match`'s late search, which
SW-8789 added, also run in the cases it leaves out today, and take the field in the read-back that
is only printed.

## 1. When it happens

A goal computed out can hold `{ from = p, to = p }.from.x` where it could hold `p.x`.

The ticket says that the call was stuck and has become a record since. That isn't needed: the
programs below have no unknowns, and the call computes to a record from the start. It takes two
fields in a row, taken directly of a call (read in `crates/core/src/value.rs`):

1. `(dot p).from.x` is evaluated as a call with two fields after it. `dot p` is a record, so `.from`
   gives `p`. `p.x` is stuck, since `p` is a variable.
2. A stuck field of a call is kept under the call's name, `(dot p).from.x` (`Frame::CallField`), so
   that goals show what was written.
3. The unfolded read-back (`visit`) writes the call computed out, then puts the fields back on it:
   `{ from = p, to = p }.from.x`.

In source `l.from.x` is two calls of accessors, `Point.x (Line.from l)`, which reads back as `p.x`.
The two bare fields come from a goal that was read back once already: `l => f l.from.x` then has
bare fields, and a definition applies it later to a call. So it takes an earlier `match` that
computed the goal out, which is why it shows up in long proofs about handlers.

An unknown solved later should give the same term, by the same three lines of `visit`. I didn't
make a program for that.

## 2. What a user sees

[SW-8799-written-out-field.sw.txt](../reviews/SW-8799-written-out-field.sw.txt) has the programs.
The smallest, with `run` testing `k (dot p)` once `b` is known:

```
theorem named ∀ (b: Bool) (p: Point) (f: Nat -> Bool) (h: asked f p = True):
    run b (l => f l.from.x) p = 5 :=
  match on b with
    | True => match same: asked f p with
      | True => byComputing
      | False => arithmetic
    | False => byComputing
```

It is right, and refused with `E-REFL`. With `{ from = p, to = p }` for `dot p` in `run` it is
accepted. The same pair of runs gives:

| proof | with `dot p` | with the record |
| --- | --- | --- |
| one scrutinee, in the goal only | accepted (SW-8789) | accepted |
| `named`: the scrutinee is also in a hypothesis | **refused** | accepted |
| `inHypothesis`: the field is in a hypothesis | **refused** | accepted |
| `two`: two scrutinees | **refused**, with `W-MATCH-NOT-FOUND` | accepted |
| `rewritesBefore`: an arm rewrites with `h: asked f p = True` | **refused** | accepted |
| `rewritesAfter`: an arm does `rewrite same` itself | accepted | **refused**, `E-REWRITE-NOTHING` |

So people do see it: right proofs are refused. The way round is to write the scrutinee computed out:
`two` is accepted with `match f p.x, f p.y`. The message shows the odd term, "computing the left
side gives `(match f { from = p, to = p }.from.x with …)`", from which that is hard to guess.

The last row matters for the choice below: a proof can rely on the scrutinee *not* being found.

## 3. Which comparisons can miss

| comparison | can it miss? |
| --- | --- |
| `match`: scrutinee in the goal and hypotheses (`occurs`) | **Yes**, shown above. It compares terms and nothing else |
| Which variables a term mentions (`free_levels`) | Yes, by reading: `{ from = p, to = q }.from.x` mentions `q`. A `match` may then copy a hypothesis it needn't. No program found |
| Whether a goal holds an unknown (`normal_form_meets`) | Yes, by reading: an unknown in a field that isn't taken counts. No program found |
| `rewrite`, in the goal and `at h` | Not in 4 programs. A candidate that isn't the same term is then compared by computing |
| `cases`' split points | Not in 2 programs. They are found on values, not terms |
| `byFacts`, `auto` | No difference: both forms are refused alike |
| Failed `cases` kept, known arms (`same_term`) | They read back folded, where the term is `(dot p).from.x`. A miss would only repeat work |
| Instances | They read back folded, and compare by computing where I looked. Not tried |
| Dot-call cache | Not looked at |
| Hashes | A kept term may hold the longer form, so two spellings of one proof can hash differently. Neither is wrong |
| Kernel | It compares by computing, which takes the field. No miss |

## 4. Options

### A. Take the field when reading back

In `visit`'s branch for a stuck field of a call: compute the call; while it is a record, take the
next field; put what fields are left on the rest.

- **Soundness.** Good. `{ from = p, to = p }.from` is `p` by the rule that evaluation uses already
  (`try_project`), so the term is convertible and has a convertible type. The kernel's own read-backs
  go through `visit` too (the type of an equation, and a refined context where writing it as it
  stands costs too much), so this is a kernel change and needs a kernel review.
- **Hashes and messages.** Hashes move for terms that hold such a field. Messages get shorter.
- **Cost.** Lower: today the whole record is written out for each field taken of it, once per
  mention. The call is computed either way.
- **Refused afterwards.** `rewritesAfter`, and any proof whose arms count on the goal being
  unchanged. No retry covers it, because the ordinary search would find the scrutinee.

`unfold_folded` must not be used for this: it also opens calls that are kept folded on purpose
(dictionaries, `decreasing` definitions; D2991), and would put their insides in goals.

### B. Take the field when the value is made

Name the stuck field `p.x` instead of `(dot p).from.x` (`Frame::CallField`).

Sound for the same reason, but it also changes goals that aren't computed out: they would show `p.x`
where the program says `(dot p).from.x`, and a search for the call as written would miss. More could
be refused than under A. For a call that was stuck on an unknown, something would also have to go
back to values already made when the unknown is solved. Not worth it.

### C. Leave the read-back, mend `match`'s search (recommended)

SW-8789's late search takes such fields in both terms before comparing. It runs only with one
scrutinee, only if no hypothesis is copied, and only if the scrutinee isn't in the goal (read in
`generalised_read`; that these conditions are what stops the refused programs is inferred). Let it run
wherever a scrutinee isn't found in the goal or in a hypothesis that has such a field:

- for each scrutinee, not only a single one;
- also when hypotheses are copied, and in their types too.

- **Soundness.** Nothing changes in the kernel, which checks the result as now.
- **Hashes.** They move only for a `match` that now finds more.
- **Cost.** One walk over the goal and the hypotheses' types to see whether there is such a field,
  and the rest only where there is.
- **Refused afterwards.** Nothing, if it stays inside the late search: a `match` that used it and
  fails is made again without it (`late_retried`), so `rewritesAfter` should still be accepted. A
  failing proof with such a field can take up to twice as long.

It mends `match` only. The two "by reading" rows of section 3 stay as they are.

### D. Do nothing

Right proofs stay refused, with a message that doesn't say why. The mend is small, so no.

### Beside C: take the field in what is only printed

`Readback::UnfoldedShown` gives the "computing the left side gives …" notes. Taking the field there,
as in A, changes no proof and no hash, and the note says `f p.x`, which is what to write in the
`match`. It is the same few lines as A, behind `mode.for_display()`.

### As built (SW-8915)

`late_retried` doesn't cover a failure that comes after the `match`: a type its arm gave
(`match-taken-field-fails-after.sw`), the kernel's check, or the steps that are left. So the wider
search runs only in the body of a theorem in no group with others, and a declaration that used it
and fails is checked again from its body without it, with all its steps
(`crates/elab/src/cases_followed.rs`). Inside a `def` only what SW-8789 finds is found.

An arm can meet such a field too, once another scrutinee is known: `f { from = p, to = p }.from.y`
where the `match` found `f p.y` only in a hypothesis. Its equation carries the arm's proof across
(`Ctx::refined_again`), and is looked for with the fields taken where it isn't found without, under
the same conditions, but only in a last check of the body once all else has failed
(`last_check.rs`): used earlier, it was found before the nested `match`es that prove `two` of
`match-in-a-written-out-records-field.sw`, whose term changed (SW-8921).

## 5. Why not A, the root

A is the tidier end state, and moved hashes are no argument against it. What decides is
`rewritesAfter`: A refuses proofs that are accepted today, and C needn't. If the "by reading" rows
turn out to cost something, A can be taken up again, with a way to make such a `match` again as it
was. That would be a question for Matt, since it refuses something; C is not.

## 6. Tests

- The five theorems as example files. The first four fail on today's compiler. `rewritesAfter`
  passes today and must still pass: it is the test of the retry.
- `match-saved-add-after-date-test` still passes, in about as many steps (12.1 M).
- A snapshot of the note for `f { from = p, to = p }.from.x`, now `f p.x`.
- Steps of `tools/fmt` before and after, by the orchestrator: its proofs have many hypotheses, where
  the extra walk would show.

## 7. What a reviewer should try to break

- A `match` with two scrutinees where one is found in the ordinary way and the other only with the
  fields taken; and one where taking a field makes one scrutinee part of the other (refused today as
  an overlap, but tested before the late search).
- A scrutinee whose type mentions a hypothesis that is only now copied.
- `rewritesAfter` inside another `match`, inside `cases`, and with the late search already used by an
  outer `match`: only the outermost is made again.
- A goal that runs out of steps on the first try: the second must still get its share.
- A record with a proof in a field that isn't taken, and a field that is itself such a field.
- For the printed form: that `UnfoldedShown` is never read by anything that decides. Its doc says so;
  `pretty.rs` and `check/ctx.rs` are the callers to look at.
- If A is ever built: `Rebuild` in `check.rs` promises the same value as reading back and evaluating
  again; and calls kept folded on purpose must stay folded.
