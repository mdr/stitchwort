# SW-7284 review: nested field paths and field-path lets in the copy analysis

Reviewer: Opus paper lane, 19 Dec 2026. Branch `lane/SW-7284` at fb6e0debc9.

## Verdict: don't merge as it stands; merge after fix F1

Both new rules can charge 1 ("in place") for a `push` the machine copies,
so `f.time` undercounts. Example: `condNested.time (mk 100)` is **9** on
the branch and **109** on main, while `run --machine --profile` shows the
branch's "in place" push making one 200,000-element copy. That is the
cost-model unsoundness the brief says blocks a merge.

The cause is a gap in the runtime's record take-apart (`opt.rs`). The
one-level rule on main has the same gap (`condFlat` below, already
undercounted on main). The lane's two rules carry it to nested paths and
field-path lets. The fix belongs in the runtime, so that the machine does
what the analysis assumes (F1). With it, both parts of the lane look sound
from everything I could test.

Fixes before merging:

- **F1 (blocking).** Make `Simp::taken_apart_first` (crates/rt/src/opt.rs:1571)
  also take a record apart before an `if`, `NumSwitch` or `match` whose
  condition or scrutinee reads one of its fields while a branch reads it
  again. Today it returns `None` for those forms (opt.rs:1584). The other
  way to fix it is to make `last_use` count another field's use in a branch
  as live when the change sits in that branch's condition. But that would
  charge a copy the runtime could easily avoid, and it leaves the flat case
  to be fixed separately. The runtime fix covers the flat, nested and alias
  cases together.
- **F2.** Add the three probe programs below (`condFlat`, `condNested`,
  `condAlias`) as `examples/accept` files with `time` theorems pinning 1
  (in place), plus a machine-run copy check. Today nothing would catch a
  regression (see "What uses the verdict").
- **F3.** Fix the comment on the alias rule. The lane says it "assumes the
  transparent let is inlined at run time". Kernel transparency isn't the
  mechanism. The runtime gets this from `Simp::let_with`'s
  projection-let rule (opt.rs:1269: `let a = (match s { C(f…) => e }); body`
  moves the body into the arm, so `a` becomes an alias of the field's slot)
  and then from `take_apart`. Name both at `alias_holds_nothing`
  (consume.rs:1109) and at `last_use` (consume.rs:3338), as the one-level
  rule already names "the runtime takes each field out", so that a change to
  those passes in opt.rs is known to affect costs.

## What uses the verdict, and what checks it

- `Reason::in_place` drives three things (consume.rs:1-20, 74-76):
  `W-ARRAY-COPY`, the derived `f.time` (crates/elab/src/time.rs charges 1
  in place, `size + 1` otherwise, at the change and at callers passing to a
  consuming parameter), and the reference counter's charges in the cost
  audit (`reference::count_calls_charging`, fed `consume_sites`).
- So `time` theorems such as `updateInner.time hundred = 6` are proved about
  time functions **built from these verdicts**. They are not checked
  against the run time. The cost audit (crates/driver/tests/proofs/cost_audit.rs:243-256)
  reads the same verdicts back, and reference.rs:276-282 says so: "whether
  a change charged 1 really is in place is the machine's copy count's to
  check". No test makes that machine check automatically: the copy count
  only appears in `run --profile` and `test` notes (crates/driver/src/test_run.rs:709-750).
- The contract is array-costs.md §3.4(d): "every bound stays an upper bound
  on what the machine does". An in-place verdict where the machine copies
  breaks it silently: the theorem stays true, but the program it describes
  is O(n) slower per change than stated.

## The probe that fails

Probe file (scratch). Inputs come from a recursive `hide` so that nothing
is constant-folded through inlining: inlined into `main` with a known
constructor, every case looked in place. Beware also `mk ()` taking
`Unit`: it is hoisted to a shared constant, and every push on it copies,
which is correct, so the input needs a real argument.

```
type Duo = { left: Array Nat, right: Array Nat }
type Boxed = { inner: Duo, tag: Nat }

def condFlat (d: Duo): Nat := if (d.left.push 1).size > 3 then d.right.size else 0

def condNested (b: Boxed): Nat := if (b.inner.left.push 1).size > 3 then b.inner.right.size else 0

def condAlias (b: Boxed): Nat :=
  let r := b.inner
  if (b.inner.left.push 1).size > 3 then r.right.size else 0
```

| Definition | main: warning, `time (mk 100)` | branch: warning, `time` | machine copies (branch) |
|---|---|---|---|
| `condFlat` | none (in place), as on branch | none | **1 copy** (main's bug already) |
| `condNested` | W-ARRAY-COPY, 109 | none, **9** | **1 copy** |
| `condAlias` | W-ARRAY-COPY, 109 | none, **9** | **1 copy** |
| `matchNested` (change in a `match` scrutinee, other field in an arm) | W-ARRAY-COPY, 109 | W-ARRAY-COPY, 109 | not run |

`matchNested` is safe: the analysis already treats a `match` scrutinee as
live. Only `if`'s condition (a Bool eliminator, not a case split for
consume.rs) gets through.

Why the machine copies: `take_apart` takes `b` apart only before a `let`,
call, native, constructor or application whose arguments project it and
which reads it again (opt.rs:1571-1585). For an `If` at the top it returns
`None`. Its recursion into the condition then sees only one read of `b`.
So `b` (and through it `inner`) is still alive while `push` runs, `left`
has two references, and the push copies.

## Cases that hold (machine, inputs opaque, branch binary)

None of these copy on the machine, and the branch charges 1 for each:

- `readOther`, `updateInner` (the lane's own examples)
- `{ b | inner = { b.inner | left = b.inner.left.push 1 } }` (nested update)
- a three-field record update, `{ b.inner | left = … }` on `Trio`, where
  `%record` is read twice (`.mid`, `.right`), so the `let` is not single-use
- a user-written `let r := b.inner` with `r.right` read twice after the push,
  or read only in one branch of a later `if`
- `r.right` passed to a non-inlined call next to the push
- two-deep paths: `{ c.box.inner | left = c.box.inner.left.push 1 }`, a
  `let r := c.box.inner` alias, and `c.box.inner.left.push` with
  `c.box.inner.right` read after
- reading the other field in a branch *before* the change (`let n := if c
  then b.inner.right.size else 0; (b.inner.left.push n).size`)

`let r := b.inner` holds nothing on the machine because opt.rs:1269 turns
the `let` of a one-arm match on a local into the arm itself, with `r` an
alias of the field slot (`trivial`, so `Known::Alias`). It does this
whether `r` is used once or many times. Two-deep values reach the same form
once `simp` has rewritten the inner match; the two-deep probes confirm it.
The rule's other guards hold in the cases I looked for:

- a lambda use of `r` is refused (`u.lam == o.lam`, consume.rs:1117)
- a whole use of `r` (`let s := r`, `f r`, `match r`) has empty `fields`,
  so it isn't disjoint and counts
- a record update that keeps the changed field (`{ b.inner | right =
  b.inner.left.push 1 }` reads `%record.left`) is not disjoint, so it is
  charged a copy, which is right: the result holds `left` too
- a base captured by a closure makes the change's own verdict `Captured`
  before any of this applies

The native backend (crates/native/src/n1.rs) compiles the machine's
instructions from the same optimised IR, so it should behave the same. I
didn't measure it: `--profile` on native needs samply, and only the
machine run prints copy counts.

## The whole-path comparison on its own

`disjoint` (consume.rs:1089) is right as a statement about values. Two
paths that name different fields at the same step reach different parts of
the record. A prefix reaches a part that contains the other, so it is not
disjoint. A longer use inside the changed part isn't disjoint either. An
`UNNAMED` or `Ctor` step stops the comparison, which is conservative.
Aliasing between fields (`{ left = a, right = a }`) is left, as before, to
the caller's summary where the record is built.

As a statement about the machine, though, it inherits the one-level rule's
premise, "the runtime takes each field out of an unshared record on its
own" (consume.rs:3331-3337). That premise holds only where `take_apart`
fires, and F1 is the case where it doesn't. So the first part is not safe
to merge alone without F1: `condNested` uses only the first part.

## Findings worth filing

1. **(bug, main)** `condFlat`: a one-level change in an `if` condition with
   another field read in a branch is charged in place, but the machine
   copies. F1 fixes it. File it now even if this lane takes F1, since main
   ships it today.
2. **(test gap)** Nothing compares verdicts with the machine's copy count.
   A small audit would close it: run each `examples/accept/array-copy-*`
   program with an opaque input and assert that the copies equal the
   verdicts' copy charges. It would have caught this, and the existing
   flat case. The `Unit`-argument constant and inlining traps above need
   handling in it.
3. **(doc)** The analysis depends silently on two opt passes (the
   projection-let rule and `take_apart`). Their doc comments should say so
   (F3), or an rt unit test should pin the shapes the analysis relies on.

## What I ran

All runs used the branch binary
(`.claude/worktrees/SW-7284/target/release/stitchwort`, built 03:09)
with `check` and `run --machine --profile`, at `nice -n 15`, one at a
time. Main's existing release binary (03:16) was used for main's
`check`/`time` values; nothing was built. The probe files are in the lane's
scratch folder; nothing was added to the repo.
