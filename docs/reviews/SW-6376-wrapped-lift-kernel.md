# SW-6376: review of the wrapped-lift kernel change (SW-6369, D4026)

Fable paper lane, 9 December 2026. Reviewed: `git diff main...lane/SW-6369`
at `111c6d043` (`crates/core/src/value.rs`, `reference.rs`, `check.rs`,
`docs/core.md`, the two test files, the example). Probes ran with main's
release binary (built 09:49, after the last `crates/` commit on main,
`8908ed692`) and the branch's (built 10:10 from `111c6d043`), both copied to
scratch, each on single files with `check --no-cache`. Labels:
**[measured]** a probe here, **[checked]** read in the code,
**[inferred]** reasoning, not run.

## Verdict

**Fix first.** The change is sound as far as I can find (nothing false
becomes provable; every probe of the taking-apart paths agrees with main),
but it is not complete: it refuses programs main accepts (finding 1,
measured, four reproducers). The design note and `docs/core.md` both say
"never what's equal"; that is false for a definition with a wrapped leaf
under a `match`. Refusing more is Matt's call (D3688) and the intent was to
refuse nothing, so finding 1 is fixed before merge. The fix is small
(about 15 lines) and restores main's behaviour exactly for the cases found.

## Findings

### 1. Blocker: definitions with a wrapped leaf under a `match` stop opening by tree; four accepted shapes are now refused [measured]

`Def::lift_leaf` now means "bare or wrapped", and three readers treat the
flag as "does not open by tree": `opens_by_tree` (`value.rs:7126`),
`stuck_on_neutral` (`:7199`), `stuck_on_proof_index` (`:7247`). On main a
definition whose `match` has a branch `{ at = Quot.lift … }` had the flag
off; when its call was stuck on the `match`, conversion compared it by its
residual tree (`same_stuck_trees`). On the branch the path is [checked]:
`is_folded` holds (the flag), `unfold_folded` runs the tree with folding
off, finds it stuck on the `case` and returns `None`, and the
`Neutral`/`Neutral` arm of `conv_step` then finds `opens_by_tree` false:
two different definitions answer "different", and one definition with
differing arguments is compared by its spine only.

Preamble for the reproducers:

```
import Std (Eq, Nat, Quot)

type Fn = { at: Nat → Nat }

def NatEq (a: Nat) (b: Nat): Prop := a = b

def wrapA (q: Quot Nat NatEq) (x: Nat): Fn :=
  match x with
    | Zero => { at = Quot.lift [b := Nat → Nat] (b => y => b) (a b h => rewrite h) q }
    | Succ m => { at = y => m }

-- wrapB: the same body under another name
-- wrapU: the same body with a third, unused parameter (u: Nat)
```

| | Theorem (each `∀ (q: Quot Nat NatEq) (x: Nat)`) | main | branch |
|---|---|---|---|
| a | `wrapA q x = wrapB q x := byComputing` | checked | E-REFL: "aren't equal" |
| b | `wrapU q x 1 = wrapU q x 2 := byComputing` (G6's unused argument) | checked | E-REFL |
| f | `(wrapA q x).at = (wrapB q x).at := byComputing` | checked | E-REFL |
| m | `(h: wrapA q x = wrapA q x): wrapB q x = wrapA q x := h` | checked | E-TYPE-MISMATCH |

Files: `p/a.sw`, `p/b.sw`, `p/f.sw`, `p/m.sw` in the scratch folder. (b)
is the case `docs/core.md` calls out by name: "same definition, arguments
that differ is not different", and it breaks transitivity as G6 did.

Not affected [measured]: a wrapped leaf at the root of the tree (no
`match`): `flatU q 1 = flatV q 2`, eta against a record of its own field,
both pass on both binaries (`p/d.sw`, `p/e.sw`, `p/l.sw`); a `match` that
steps (`wrapA q (Succ x) = wrapB q (Succ x)`, `wrapA q Zero = wrapB q
Zero`, `p/i.sw`, `p/j.sw`). So D4026's own target, `Map.insert` and the
other one-block operations, is unaffected; what regresses is any
definition, in std or a user's code, that has a `match` with a
record-around-a-lift in some branch.

The unifier has the same two readers (`unify.rs:2724`, `:2854`) and
`queue.rs:1347` (`head_meta`, through `stuck_on`): a waiting check whose
head is such a call stuck on an unknown would no longer wait for it
[inferred; I could not build a surface reproducer in the time, and probes
`p/n.sw`, `p/o3.sw`, `p/o4.sw` behave alike on both].

Why the lane's tests didn't see it: `fields_of_calls_are_compared_alike`
and property 1 check that every mode agrees with the plain evaluator,
which shares `opens_by_tree`; `docs/core.md` says as much of the limits
("can't see G3 or G6-G8"). Nothing compared the branch with main's answer.

**Smallest fix [inferred, not built: the worktree is read-only to me].**
Keep the two meanings apart. `lift_leaf` stays "may fold on a lift" (what
`folds_on_lift`, `is_folded`, `folded_call`, `unfolds_head` read). Add
what main's flag meant, a **bare** lift leaf (a second `bool` on `Def`, or
`lift_leaf` as an enum `None | Wrapped | Bare`, with `has_lift_leaf`
returning it and `admitted_metadata` carrying it), and have
`opens_by_tree`, `stuck_on_neutral` and `stuck_on_proof_index` exclude
only that. Why this is enough [checked against the code paths]:

- `conv_step`: same definition goes `Recursion::Folded`, arguments differ,
  `Stage::Unfold`; `unfold_folded` gives `None` for a call stuck on its
  `case`; control reaches the `Neutral`/`Neutral` arm, where
  `opens_by_tree` now holds and `stuck_same` / `stuck_different` run as on
  main. A call that is folded on its lift (not on a `case`) never gets
  that far: `unfold_folded` returns its record and the comparison goes on
  with that.
- `same_trees_of` evaluates leaves with `eval`, not `Control::Tree`, so a
  wrapped leaf is built as the record with its stuck lift, as on main;
  nothing in it needs to learn about lift leaves.
- `stuck_on_neutral` on a wrapped definition: stuck on a `case` it
  answers as on main; at a leaf it evaluates the record and answers
  `None`, as main did for the computed record.
- The reference's comparison calls the same `value::opens_by_tree`
  (`reference.rs:1966`), so both move together.

With the fix, `docs/core.md`'s "Opens by tree" bullet and the "Limits"
bullet go back to a bare lift leaf, and the lift rule paragraph says a
wrapped-leaf definition still opens by tree. Tests to add with it: (a),
(b), (f), (m) above as an `examples/accept/` file (they pass on main, so
they pin "refuses nothing old"), and a `wrapCase`/`wrapCaseToo` pair in
`call_fields.rs` compared while stuck on `x`, glued and unglued.

The alternative, dropping the exclusion for bare leaves too, would also
make `bareA q x = bareB q x` (finding 5) hold. I believe it is sound by
the same argument, but it accepts more than main, so it is a separate
change with its own review, not this fix.

### 2. Soundness: no finding [checked, measured]

- **What a folded call can be compared as.** A call left folded by the
  new arm is `Neutral(Def id, full spine)` of a definition with the flag
  on, which is exactly `folded_call`/`is_folded`; the arm's guard is the
  same `folds_on_lift` that `is_folded` reads, and both the flag and the
  walk use the one predicate `next_wrapped_lift`. So conversion answers
  "equal" for it only by congruence (same definition, equal arguments) or
  after unfolding it with folding off, which builds the record main
  built. Folding adds no equal-only shortcut and no new rule. If the flag
  and the walk ever disagreed, the guard fails closed (no fold).
- **Taking apart** [measured, all alike on main and branch]: a field of a
  folded call, glued and unglued (the lane's test, plus `p/s5.sw`,
  `p/s6.sw`: a two-lift record with one quotient a `Quot.mk` and one
  stuck, each field read); record eta both ways (`p/e.sw`, `p/l.sw`,
  `p/s7.sw`); a `match` on the call (`p/s10.sw`); a lift whose quotient is
  a field of another folded wrapped call, which must unfold to a `Quot.mk`
  (`p/u1.sw` to `p/u5.sw`, bare and wrapped outer).
- **Negatives stay refused** [measured]: two-lift records with the lifts
  swapped, with a different unused-in-one-field argument, with the
  quotients swapped (`p/s1.sw` to `p/s3.sw`, `p/s9.sw`), and a wrong
  computed value (`p/u6.sw`) are refused by both binaries; the pair that
  is equal (`two p q 1 = twoSwap q p 1`, `p/s4.sw`) is accepted by both.
- **Reference against machine** [checked]: `wrapped_lift_leaf` asks the
  same question of each lift field in the same order (evaluate the
  quotient, force, unfold a folded call, `quot_mk_rep`) and then
  evaluates the leaf whole; `eval_tree` strips `Loc` before the match as
  the machine's `strip_loc_rc` does. One pre-existing asymmetry is
  mirrored, not introduced: the reference's `unfold_folded` unfolds
  repeatedly, the machine's `Forced → Ready` once, as `LiftReady` does. A
  quotient that needs two unfoldings to show its `Quot.mk` would stay
  folded in the machine only; that changes what is shown, and conversion
  still unfolds the call. I found no input that reaches it (`p/u1.sw` is
  the nearest, and agrees).

### 3. Stack, double evaluation, proof fields: no finding [checked, measured]

- **Stack.** The `WrappedLift` frame is pushed in place of the tree's
  continuation exactly as `LiftQuotient` is, and every arm either pushes
  it back (next stage, next field) or consumes it: `stuck_tree` returns
  the neutral call to the frame below, which is what the tree was
  returning to; the all-`Quot.mk` arm becomes `Control::Eval(term, env)`
  with nothing of its own left on the stack. `unfold_for` gets the frame
  as `next`, as `LiftReady` is passed. `resume_rare`'s list has the new
  frame. No path leaves a `WrappedLift` on the stack past its leaf.
- **Quotients evaluated twice.** On all `Quot.mk`s the quotient terms are
  evaluated once to look and again inside the constructor. It is the same
  term in the same environment, so the same value; the cost does not
  compound, since each level re-evaluates only a projection of a
  parameter that is already a value (or a glued call forced once).
  Measured: `(((mk).bump 1)…).bump 1` 40 deep, the same stuck, and fields
  of a 40-deep stuck nest check in 0.83 s on the branch against 0.84 s on
  main, std load included (`p/deep.sw`). A quotient argument that is
  itself an expensive expression written inline would be run twice at
  check time (never in a running program, where folding is off); none
  exists in std. Follow-up at most: pass the looked-at values on.
- **`!mark.is_proof()`.** A lift field that is a proof doesn't make a
  leaf. It is conservative (folds less), and applied by the one predicate
  all three users share, so the flag, the machine and the reference can't
  disagree about it. The bare-leaf rule has no such test; that difference
  is harmless (a definition whose whole body is a proof never unfolds).

### 4. Check cache: nothing needed [checked, inferred]

`has_lift_leaf` now calls `g.data(d)` for each constructor leaf, which
marks `d` read when a recording is on (`env.rs:304`). That is the right
dependency (the flag does depend on `d`'s constructor count and indices),
and it is not a new one: the body already mentions `Ctor(d, …)`, so `d` is
in the definition's dependencies and a change to `d` changes its hash.
`install_group` computes the flag "the same either way" for a checked and
a trusted body, and `admitted_metadata` already carries `lift_leaf` for
the differential test. If finding 1's fix adds a second flag, it goes in
`admitted_metadata` too [inferred: I did not run the cache's differential
test].

### 5. Follow-up (pre-existing, on main too): two gaps the probes turned up [measured]

- `(wrapA q x).at 3 = (wrapB q x).at 3` is refused by main and the branch,
  though `(wrapA q x).at = (wrapB q x).at` is accepted by main: a field of
  a stuck call, applied, isn't compared by tree (`p/g.sw`). Conversion
  isn't a congruence there.
- `bareA q x = bareB q x`, two alike definitions with a **bare** lift in a
  `match` branch, is refused by both (`p/c.sw`). This is the documented
  limit; finding 1 is the branch extending it to wrapped leaves.

Both are worth a ticket; neither is this change's.

### 6. Fix before merge (with finding 1): `docs/core.md` [checked]

- The lift rule paragraph matches the code: one constructor, no indices,
  a full `Quot.lift` whose result isn't a proof, any stuck quotient folds,
  one level only, fold off while a program runs.
- "So the rule changes when things are computed and what is shown, never
  what's equal" is false as merged (finding 1), and the "Opens by tree"
  and "Limits" bullets state the regression as the rule. With the fix
  they revert to "a bare `Quot.lift` leaf" and the paragraph should say
  that a wrapped-leaf definition stuck on a `match` is still compared by
  its tree.
- Minor: the rule is syntactic on the checked term. A leaf under a type
  annotation or a `let` isn't seen by `has_lift_leaf`, the machine or the
  reference (consistently, so it is only a missed fold). Worth a clause
  in the "Only that one level" sentence.

## What I did not do

- Build or test the proposed fix (the worktree is read-only to me).
- Run `examples::soundness`, the new `call_fields.rs` tests or
  `proof_equivalence.rs`: a paper lane; the verifier should run the
  soundness set for this kernel change after the fix.
- Find a surface reproducer for the unifier's `head_meta` path.
