# Review: SW-7714, messages for E-AUTO-FALSE, E-AUTO-STUCK, abstract types and E-UNSOLVED, and DecEq.byKey

Reviewed: `main...origin/lane/SW-7714` at 1b31b968b8, seven commits, from
the diff alone. One release build of the branch; every probe was run with
it, and those marked "main" also with the batch 10 compiler and main's std.
Probes are in [SW-7714-messages/](SW-7714-messages/) as `.sw.txt`; each
is a loose file for `stitchwort check FILE.sw`, except `abstract/`, a
project of 21 files.

**Verdict: merge after fixes.** Two are needed before it merges, both in
`false_part_notes` (findings 1 and 2); the fixes are small. The other
commits (the abstract-type message, E-UNSOLVED's note, `DecEq.byKey`, the
spliced-text message) could merge as they are; findings 3 to 6 on them are
follow-ups.

## Findings, by weight

### 1. A test that was reported false now stops the check with E-RESOURCE (needed)

`p6e-one-and.sw.txt`:

    def slow (n: Nat): Bool := (List.range 0 n).foldLeft 0 (a k => a + k) == 1
    def take (n: Nat) [auto ok: (slow n && n > 3) = True]: Nat := n
    def use: Nat := take 1500000

| | main | lane |
|---|---|---|
| message | `E-AUTO-FALSE`: "`if slow 1500000 then True else False` is false, so `Probe.take` can't be called" | `E-RESOURCE`: "ran out of resources: it recursed more deeply than allowed … while unfolding `Probe.slow`" |
| exit | 1 | 3, "check stopped early" |
| time | 8.5 s | 15.0 s |

(Outputs: `p6e-one-and.main-output.txt`, `p6e-one-and.lane-output.txt`.)
One `&&` with the costly operand first is enough. The check itself decides
the test within its limits; `false_part_notes` then evaluates the operand
again (`holds(&env, cond)`, by `value::eval` and `force`), and that
evaluation runs out where the check did not. The error is caught by
`unwrap_or_default`, but the budget's exhaustion is sticky
(`Budget::exhausted`, `work_limit` set to 0), so the next step anything
takes fails, and the declaration ends with the resource error instead of
the diagnostic that was already in hand. A resource error also stops the
whole check early, so the declarations after it go unchecked.

I did not establish why the second evaluation needs more depth than the
first (a different route through the evaluator is my guess); the fix
doesn't depend on it.

So the answer to "can a program that failed with a clear message now do
worse" is yes. Whether one that *checked* can now fail: by reading, yes in
principle, not shown by a probe. `prove`'s errors are thrown away where a
search goes on to another candidate (`auto.rs` 691-698 `by_parts`, 2396-2483
`give_up_on`, 3127-3140 a rule's `auto` premise), so `false_goal` runs, and
with it this evaluation, on goals of declarations that go on to check. A
passing declaration then pays for the notes of an error nobody sees, out
of its own step budget, and by the mechanism above can end in E-RESOURCE.
My two attempts to make a passing program reach it (`∨` with a false first
side; a hypothesis used as a rule with a false premise) took other routes.

The extra work is bounded only in count, not in cost:

- `STEPS = 64` bounds operands and unfoldings, but each `&&` step evaluates
  its condition whole, and a chain nested to the left evaluates its first
  operand once per level. `p6c-nested-slower.sw.txt` (twenty levels,
  `slow 300000`): main 3.3 s, lane 37.1 s. Worst case is 64 times the
  check's own cost.
- `ITEMS = 10_000` bounds the items of an `all`. It works as written
  (`p5-big-list.sw.txt`: first false item at 99,990 of 100,000, no note, no
  slowdown), and what it evaluates the check evaluated too.
- Unfolding evaluates every argument of the call (`called.push(eval(arg))`),
  which the check also did.

Nothing here forces a value the check never forced; it forces the same
values again, up to 64 times, by a route that can fail.

**Fix:** run `false_part_notes` inside its own limits and restore the
budget afterwards, as `force_unglued` does (`budget.start_attempt(Limits
{…})` … `budget.restore(saved)`, `core/src/value.rs` 5849-5861), with a
small step allowance (the notes are worth milliseconds, not a second
evaluation). Then running out inside it costs the notes and nothing else.
Test: `p6e-one-and` must report E-AUTO-FALSE, exit 1. Evaluating each
condition once (keep the value, don't re-enter it) would remove the 64
times; with the allowance it is no longer needed for safety.

### 2. The note names a part that is not false, when the test is asked to be False (needed)

`p1-equals-false.sw.txt`:

    def quiet (n: Nat) [auto ok: (open n && locked n) = False]: Nat := n
    def use: Nat := quiet 5

    E-AUTO-FALSE: `(open 5 && locked 5) = False` is false …
    Note: the part of it that is false is `locked 5`

`locked 5` is true: the goal fails because both parts are. `false_goal`
calls `false_part(cx, a)` for any equation at type `Bool` (`test` is "the
equation's type is `Bool`"), and `false_part_notes` assumes the left side
is the test and computed to `False`. With `= False`, `= flag` or two tests
compared, it follows a true term: at `Some(true)` it names the `then`
operand as "the part that is false".

**Fix:** call it only when the right side is the constructor `True` (and
the left side for `True = test`, or not at all). Test: this probe has no
note.

### 3. The spliced-text message blames the text when the text isn't why (follow-up)

`p9-text-not-why.sw.txt`, case `c`: the check is `never limit label`,
which is `limit > 3` and never reads the label.

    def c (limit: Nat) (name: Text): Text := tag2 limit "hello ${name}"

    E-AUTO-STUCK: the text given to `Probe.tag2` has `name` in it, so it can't be checked here
    Note 1: … only a text written out in full can pass it

A text written out in full doesn't pass it either (case `a`, the same
check with `"plain"`, is stuck on `limit`). `text_with_variable` asks only
whether the goal as written holds a `++` with a context variable inside,
not whether the check is stuck on it; and the note that would have shown
the real reason ("computing it gives `if 4 <= limit then True else
False`") is dropped when the text message is chosen. Case `b` (both
unknown) names only the text. Suggested: keep the "computing it gives"
note beside the text message, or choose the text message only when the
goal's other free variables are all inside the text.

### 4. The errors it swallows (follow-up, with fix 1)

`false_part` turns every error into "no notes": running out of steps or
depth, a cancelled or timed-out check (`ResourceError::Cancelled`,
`Deadline`), and core's ill-typed error. `undo::fatal` exists to say these
must not be taken as "didn't work" (its doc: a bug must reach "users and
the elaboration fuzzer", SW-1936). Two of the terms evaluated here are
built by hand, where a mistake would be an ill-typed evaluation: the
thunk's body under `env.push(Value::Refl)`, and `with_head(option,
to_result)`, which relies on `Throw.toResult` and `Throw.toOption` taking
the same arguments in the same order (true today: `std/Throw/Throw.sw`
74-84). A change to either definition would silently lose the note and no
test would say why. Suggested: after fix 1, drop the notes on a resource
error from the inner allowance only; return an error that is `fatal` and
not a resource error (ill-typed), so a fuzzer or a test sees it.

### 5. E-UNSOLVED's note promises what the other form can't always give (small)

`p10-arms-say-nothing.sw.txt`: arms `| Some _ => 1 | None => 0` say
nothing about `a`, yet the note says "written the other way round, `e |>
match` with the arms after it, they are read first and can". Written that
way (`p10b-arms-first.sw.txt`) it fails with the same E-UNSOLVED. The note
is added whenever the unknown occurs in what is matched; whether the arms
would settle it isn't looked at. Suggested wording: "…they are read first,
and can if they name it".

### 6. Abstract patterns: nothing newly accepted; three refusals keep the old message (small)

`abstract/` has one pattern form per file, each outside the home, checked
with both compilers. The same files are refused by both, and `v19` (a
variable, and `_`, for a whole abstract value) is accepted by both.

| Form | File | main | lane |
|---|---|---|---|
| `Voter n` in a clause | v01 | E-ABSTRACT "built by hand" | E-ABSTRACT "matched on" |
| nested in a tuple, in `Some (…)` | v03, v13 | same | "matched on" |
| `let Voter n := v`, `let (Voter n) := v` | v04, v17 | same | "matched on" |
| `match \| Voter n`, `(Voter n) => n`, `matches \| Voter 3` | v05, v12, v16 | same | "matched on" |
| inside a record pattern in a `let` | v14 | same | "matched on" |
| record pattern `{ yes, no }`, `let { value } := v` | v07, v20 | "taken apart" | "matched on" |
| a union's constructors, imported, qualified, renamed (`Tick as Yes`) | v09, v10, v11 | "taken apart" | "matched on" |
| type renamed by the import, `Voter as Elector`, then `Elector n` | v06 | E-NOT-A-CONSTRUCTOR | E-NOT-A-CONSTRUCTOR |
| `Tally { yes, .. }` | v08 | E-NOT-A-CONSTRUCTOR | E-NOT-A-CONSTRUCTOR |
| `Counts.Voter n` | v18 | E-NOT-A-CONSTRUCTOR | E-NOT-A-CONSTRUCTOR |

The language has no as-pattern and no `if let` (v02 and v15 are parse
errors in both). The last three rows are still refused, but as "isn't a
constructor", which sends the reader looking for a spelling mistake:
`ctor_data_named` doesn't see through a renamed or qualified new type, or
a record's name before braces. Worth a ticket, not a blocker.

The change itself can only refuse more, never less: `pattern_ctor_named`
still ends in `ctor_named`, and the new branch adds a `check_abstract`
call, which is a no-op inside the home (the home's own `| Voter n => n`
checks: `abstract/counts.sw.txt`).

## What I checked and found sound

**Environments in `false_part_notes`.** Notes under binders and lets name
the right things (`p8-let-and-binder.sw.txt`: a call under a lambda with
two `let`s gives "`xs.all (n => low < n && n <= 9)`, in `Probe.fine`", then
"the first item it is false for is `1`", then "`low < n`"; written out at
the call it shows the call's own values, `2 < n`). By reading: the
environment and the names are both one entry per level; a thunk's
parameter and an `all`'s item are pushed onto both together; an unfolding
replaces both with the call's arguments, in order, implicit ones included,
and stops if the body has fewer lambdas than the call has arguments.

**What a note says, besides finding 2.** Through two helpers
(`p2-two-helpers.sw.txt`) the part and the item are right. Under `!`, under
`||`, and an `all` inside another call's argument (`p3-not.sw.txt`) there
is no part note, which is right, since the false part there isn't an
operand; the outer `all` reports its own first failing item correctly. A
dependent `if h: … then … else False` (`p12-dependent-if.sw.txt`) gives no
note. A definition by clauses or with a `match` body stops the walk, since
its body's head is not a definition.

**Names recognised by path.** `"List.all"`, `"Option.isSome"` and
`"Throw.toOption"` can't be a user's: a program's namespace may not start
with a library namespace's name (`E-NAMESPACE-RESERVED`, tried with
`namespace List` and `namespace Throw`), and a user's `Probe.List.all` has
another path. The unqualified alternatives in each `matches!` are then
dead; a `Builtin` id would be sturdier than a string, as `IfThenElse` and
`TextAppend` already are.

**`DecEq.byKey`.** `def DecEq.byKey [auto decEq: DecEq b] (key: a → b)
(inj: ∀ (x y: a) => key x = key y → x = y): DecEq a`. It is a definition,
not an axiom or a native: `holds` is the key's decision, `sound` goes
through `inj`, `complete` through `Eq.cong key`, all checked by the
kernel. The statement is what the name and doc say, and the hypothesis is
the same as `Ord.byKey`'s (`core/OrdDerived.sw:154`), which also wants a
`DecEq a` that this now supplies. The doc's claim that `x == y` computes
to `key x == key y` is checked by the example's `Voter.sameIsNumbers`.

## Not done

- No tests run from the branch's own suite (the snapshots were read, not
  re-run).
- The `Throw` note was read and its example's snapshot read; not probed
  further.
- A passing program that reaches `false_goal` in a search (finding 1's
  "in principle").
