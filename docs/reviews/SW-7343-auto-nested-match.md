# SW-7343: `auto` for `n ≠ 3` fails inside a nested `match`

**Status:** diagnosis, 19 December 2026 (Fable, paper lane; no code
changed). Claims are marked **[probed]** (main's release binary,
`check --no-cache`, probe folders `a` to `i` in the lane's scratchpad
`SW-7343`) or **[source]** (read in the worktree at `4e207518d7`).

## In plain words

**The problem.** In a catch-all arm after number patterns (`| 3 => … | _
=> …`), the checker knows `n` isn't `3` only as a mark on the variable
`n`. A `match` written inside that arm, anywhere but directly as the
arm's result, is turned into a helper function that takes `n` as an
ordinary parameter. The mark doesn't travel with it, so nothing inside
the helper may rely on `n ≠ 3`: not `auto`, not the hand-written
transport, not `byComputing`.

**The change.** When a helper takes a marked variable, give it the
facts as proof parameters and have it match on the variable again, with
the impossible arms closed by those proofs, so that its body again sits
in a catch-all arm where the mark holds.

**What it should do.** All six failing probes below pass; terms and
hashes of helpers that check today don't change (with the retry form of
the fix). Estimated, not measured.

## 1. What fails

The ticket's reproducer reduces to one arm and no `Bool` **[probed]**:

```
namespace Probe

import Std (Nat, auto)

def oneArm (c: Unit) (n: Nat): Nat :=
  match n with
    | 3 => 0
    | _ => (let p: n ≠ 3 := (match c with
      | Trivial => auto); 1)
```

`E-TYPE-MISMATCH` at `auto`: "`Trivial` builds a `Unit`, but the
expected type is `(match …) n`".

The ticket's description is wrong in two details. The `True` arm doesn't
pass: both arms fail, and one error is reported for the helper (the
kernel stops at the first, which is `False` because arms are stored in
constructor order; that is also why swapping the arms changed nothing).
And `auto` is not at fault: the elaborator accepts the proof, and the
kernel refuses the helper afterwards. `STITCHWORT_KERNEL_DEBUG=1` prints
`kernel refused Probe.oneArm.%match1`, and
`STITCHWORT_DUMP_KERNEL='Probe.oneArm.%match1'` shows what was refused:

```
type:  Unit → ∀ (n: Nat) => n ≠ 3
value: c n => case c of { Trivial => auto }
```

The helper's type says `n ≠ 3` for every `n`, which is false. The proof
in its arm, `h => J (y q => %match2 y) Trivial h`, checks only where
`%match2 n` computes to `Unit`, that is, where `n` carries the mark; the
helper's `n` is a plain parameter, so `%match2 n` is stuck and `Trivial:
Unit` doesn't fit. (`%match2` is the motive `y => case y of { 3 => Void
| _ => Unit }`, lifted by `literal_facts::prove` and fine.)

It is not about `auto`, proofs or `≠`. Everything in a lifted helper
that needs the mark fails **[probed]**:

| Probe | In the catch-all arm of `match n with \| 3 => … \| _ =>` | Result |
|---|---|---|
| `a`, `d` | `let p: n ≠ 3 := (match c with \| … => auto)` | fails |
| `f` `nonTail` | `1 + (match c with \| True => (let p: n ≠ 3 := auto; 1) \| False => 2)` | fails |
| `g` `handTrick` | the same with the transport written by hand instead of `auto` | fails |
| `g` `letOutside` | `let ne: n ≠ 3 := auto;` before the `match`, arms use `ne` | fails: the `let` is copied into the helper, `auto` and all |
| `h` `nested` | `let p: g n = 1 := (match c with \| … => byComputing)`, `g` matching on `3` | fails, `E-REFL`: "`Probe.g n` and `1` aren't equal" |
| `b` `natInner` | inner `match` on a number | fails |
| `e`, `c` `twoLets` | `let p: n ≠ 3 := auto` with no inner `match` | passes |
| `f` `tailMatch`, `c` `bodyMatch` | inner `match` as the arm's whole result | passes: it stays in the definition's own case tree, not lifted |
| `g` `ifInner` | `if c then auto else auto` | passes: `if` is a call with two lambdas, no helper |
| `i` `passedIn` | `match c, ne with \| True, fact => …` | passes: the fact is a scrutinee, so a parameter of the helper |

The last row is the workaround for now: bind the fact outside and match
on it together with the scrutinee.

## 2. Cause

**[source]** A `match` that isn't the tail of its definition's case tree
becomes a `Draft` (`lift.rs`, `draft_with`) and is lifted by
`Elaborator::lift` to a definition closed over the variables it uses.
`Elaborator::parts` (`lift.rs:3369`) builds that definition: one `Lam`
and `Pi` per captured level, with the level's type and nothing else. The
catch-all's knowledge lives in the captured variable's value,
`Value::Neutral(Head::Var(_, apart, _), [])` (`value.rs`, `Apart`,
`apart_of`): a set of numbers the variable is known not to be, which
makes a `NumCase` on it take its default. `parts` drops it; a `Lam`'s
variable has no marks and a `Pi` can't state them.

The elaborator checked the arm in the context that had the mark, so it
sees nothing wrong, and the failure appears only when the kernel checks
the helper on its own. The message then blames the innermost term that
needed the mark.

`lift.rs` already knows this hazard for one case: `inline_proof` keeps a
proof that `literal_facts::uses_marks` in place, rather than lifting it
to a theorem "which the theorem's plain variable lacks". Helpers of
`match`es have no such escape (a non-tail `match` can't stay in place),
and `uses_marks` would not be enough anyway (`byComputing`, `letOutside`).

**Not SW-7342's issue.** That one is about readers that look at how a
closure's body is spelled. Nothing here reads a body: the term is right
and is checked in a context that knows less than the one it was
elaborated in. It was found by the same probe only because both were in
a catch-all arm. `literal_facts.rs` needs no change.

## 3. Fix

In `Elaborator::parts` (`crates/elab/src/lift.rs`), with matching
changes where the helper's captures are recorded and reused
(`resolve_batch`, `admitted_match`'s `resolved.captures`, the
`preadmit` path, twins and the memo, which must all agree on the
parameter list).

For each captured level `l` whose value has marks, `apart_of(&draft.env[l])
.numbers(g) = [k1, …, km]`:

1. **Parameters.** After `l`'s binder, add `m` proof parameters `(%ne_i:
   x = k_i → Void)`.
2. **Body.** Wrap the helper's body in `NumCase(x, [k_i => Void.elim
   (%ne_i Refl)], default => body)`, at the root of the helper's tree.
   In the default arm the kernel marks `x` apart from the `k_i` again,
   which is exactly what the body was elaborated with.
3. **Call.** Pass, for each `%ne_i`, the transport `literal_facts::prove`
   builds (`h => J (y q => M_i y) Trivial h`, with `M_i` a lifted motive
   as today). The call sits where the mark holds: in the owner's
   catch-all arm, or in an enclosing helper's default arm after step 2,
   so nesting composes.

Marks are only ever number sets on variables **[source]** (text and
character literals are marks on their codes), so step 2 is always a
`NumCase`.

Two forms, the lane's first decision:

- **Always**, for every helper capturing a marked variable. Simple and
  uniform; changes the terms and hashes of such helpers that check
  today, and adds a number test per call to computing ones.
- **On refusal** (recommended): lift as today, and when the kernel
  refuses a helper that captures a marked variable, lift it again with
  steps 1 to 3. Existing helpers keep their terms; the cost is a second
  kernel check in the cases that fail today. The rule is deterministic,
  so hashes are stable.

Either way this changes generated kernel terms in the lifting code, so
it gets a short design section first (the two forms, and how the extra
parameters appear in `resolved.captures` and early admission) and an
Opus review. No kernel change, no syntax, nothing user-visible beyond
programs that now check; it is not a narrowing.

A smaller patch, passing only `auto`'s fact to the helper, would fix the
ticket's reproducer and leave `handTrick`, `letOutside` and `nested`
failing for the same reason; not recommended.

## 4. Tests for the fix lane

The smallest failing test is `oneArm` above, as an example file that
must check. Beside it, one of each kind from section 1, all failing
today: `nonTail` (a computing helper), `letOutside` (a `let` folded into
the helper), `nested` (computation, no `≠`), `natInner` (an inner
catch-all inside an outer one: two marked variables), and one with a
character pattern outside. Plus a helper nested in a helper, both under
the catch-all, for step 3's composition.

## 5. Estimate

Opus (term generation in `lift.rs`, a core path), about 60 to 90 minutes
of agent time: the change to `parts` is small, the agreement between the
lifting paths is where the time goes. Then an Opus review of the diff.

## 6. Other findings

- **The message misleads.** A kernel refusal of a helper is reported at
  the inner term with "`(match …) n`" and two notes about `match`es that
  aren't the cause. Moot for this case once fixed; worth a look for
  other helper refusals.
- **`docs/proposals/semantic-body-readers.md` §5 F1** has the two wrong
  details corrected in section 1 here ("the `True` arm is accepted";
  "the check of that proof didn't see the mark in that branch").
- **`docs/proposals/catch-all-facts.md`** doesn't mention that marks
  stop at a lifted `match`; the guide's section on catch-all facts
  should say so until the fix lands, with the `match c, ne with`
  workaround.
