# SW-7327: which helpers keep later local definitions out of early admission

Fable, paper lane, 19 Dec 2026. Read: `local.rs` (`preadmit`), `lift.rs`
(`Draft`, `Preadmitted`, the draft constructors, `lets_used`, `around`),
`decide_match.rs`, `abstract_types.rs`, `shared.rs`, `lib.rs` (the retry
loop), the SW-7316 review and `docs/proposals/decide-prop-definitions.md`
§4-5. Probed: 45 definitions in 9 files (one had a syntax error of mine and was redone), with the main checkout's release
binary. That binary was built at 19:30, after SW-7316 merged at 19:28, and
it accepts SW-7316's shape (`Decision.retry` below), so the results are for
`main` *with* SW-7316. No code was changed.

## Summary

- **The rule is wider than the one case SW-7316 fixed, and a second fault
  sits beside it.** Two helper kinds make a body that needs early admission
  fail when each line is accepted on its own:
  1. **A closed computation through sealed definitions** (`draft_unfolding`:
     `byComputing` on an equation of `Bag`s or `Map`s outside their home).
     It is never admitted early in the owner's body, so anything after a
     `let` that holds one is kept out, used or not. Reproduced in 6 shapes.
  2. **A lifted proof** (`lift_proof`: a proof passed for an `auto` or named
     proof parameter in a computing definition). It passes the `let` rule,
     but is dropped just afterwards unless a `match` calls it, and then
     every chosen helper that *uses* the `let` makes the whole batch fail,
     so nothing at all is admitted. Reproduced in 5 shapes.
- **Yes, acceptance depends on the retry**, in the SW-6966 sense: the `let`
  line is accepted without a retry, the line that forces the retry is
  accepted without the `let`, and the two together are refused.
- **Not affected** (accepted plain and with the retry): record updates,
  plain `match`es, number-literal and text patterns, a `match` with a named
  equation, a lifted proof in a `match`'s arm, decisions (since SW-7316),
  and both kinds above when they sit inside a local definition.
- **Recommended end state:** a `let` is a dependency like a call. A helper
  is admitted early when it is finished, doesn't wait for the owner, and
  everything it depends on is admitted with it, where "depends on" is the
  helpers it calls *and* the helpers in the values of the `let`s it uses.
  Every finished helper kind is eligible. What still waits is only what
  must: something unfinished, or something that calls the owner.
- **All of it is bug fixing** (the orchestrator's call): each stage only
  adds admissions, and every newly accepted program is two accepted
  programs put together. **No D question.** Hashes of some accepted
  programs with a retry may change (section 5).
- Three stages, about 75 minutes of agent time in all (section 6).

What is measured and what is argued is marked in each section.

## 1. The rule, and what it was for

`preadmit` (`local.rs`) runs when an attempt at a body fails. A draft is a
*candidate* if it is a local definition, a `match` inside one, one of the
body's own `match`es (`in_body`), or a lifted proof; finished but for
frozen metavariables; referring to nothing that isn't final. Then a loop
drops candidates:

```rust
let calls_out = refers[i].iter().any(|&j| !candidate[j])
    || in_lets[i].iter().any(|&j| !candidate[j] && !pending[j]);
```

`refers[i]` is the drafts whose metavariables are in draft `i`'s body and
goal. `in_lets[i]` is the drafts whose metavariables are in the value of
*any* `let` in draft `i`'s context, used or not. The comment gives the
reason: the lifting works a draft's terms out with the `let`s of its
context (solutions are folded back into them, `Elaborator::around`), so an
unfinished helper in one keeps the draft out "rather than failing the
whole batch". `pending` (waits for the owner) is exempt.

So the rule was written for *unfinished* helpers. It also catches every
helper that is finished but not eligible, and those are the cases here.
After the loop, a second filter (`needed`) drops each lifted proof that no
chosen draft calls; that filter follows `refers` only, not `in_lets`.

## 2. Every draft kind

The draft constructors, from `grep 'in_body'` over `crates/elab/src`:

| Kind | Where made | `in_body` | Candidate in the owner's body? |
|---|---|---|---|
| Local definition | `local.rs` `component` | false | yes (`local`) |
| A local definition's own helper (a default) | `local.rs` `draft`, from `defaults.rs` | false | yes (`local`) |
| `match`, and everything lifted the same way: guards' impossible cases, text-pattern reads, literal facts, `cases` | `lift::draft_with` | true in the body | yes |
| Record update | `shared.rs` marks a `draft_with` draft | true in the body | yes |
| Decision | `decide_match.rs`, three places | its `match`'s | yes, since SW-7316 |
| Lifted proof | `lift::lift_proof` | false, `proof: true` | yes in the loop, then dropped unless a chosen draft *calls* it |
| Sealed computation | `lift::draft_unfolding` | false | **never** (only inside a local definition) |
| Motive check | `matching.rs`, two places | false | not a real draft (`meta: usize::MAX`, never pushed) |

Two more states are finished, not candidates and not pending, from the
code only (not probed, I couldn't build either in the time):

- a `match` admitted early and drafted afresh in a later attempt (`again`:
  met in another context, or `declining` for rows);
- a `match` whose motive check, left for lifting, fails
  (`check_motive_when_lifted`).

Both keep out every later draft under a `let` that holds them, by the same
line.

## 3. Probes

A probe project (`stitchwort.yaml` with `sources: [.]`), checked with
`STITCHWORT_RETRY_METRICS=trace stitchwort check --no-cache`. The trigger
is SW-7316's: a local definition passed in a `match`'s scrutinee,

```
def weight (x: Nat): Nat := 1
match lightest: xs.minBy weight with
  | None => …
  | Some chosen => …
```

which fails the first attempt with `E-LOCAL-DEFINITION` and passes once
`weight` is admitted (`Decision.control`: `local_retries fires=1
rescues=1`). The same happens without the `lightest:` (`R3.unnamedControl`).
"Retry" below means the trace showed the retry fired and rescued;
"refused" cases show no retry line, because nothing was admitted.

Helpers used: `def less (a b: Nat) [auto fits: b <= a]: Nat := a - b` and
`def keep (n: Nat) (h: [7].toBag.take 7 = (Bag.empty: Bag Nat)): Nat := n`.

### 3.1 Sealed computation: reproduced

| Probe | Shape | Result |
|---|---|---|
| `Unfolding.plain` | `let h: [7].toBag.take 7 = (Bag.empty: Bag Nat) := byComputing`, no trigger | accepted |
| `Unfolding.after` | trigger first, the `let` in an arm after it | accepted, retry |
| `Unf2.retryArg` | trigger, `keep 0 byComputing` in the arms (no `let`) | accepted, retry |
| `R3.unfNoRetry` | `let k := keep 3 byComputing`; `weight` uses `k`; `(xs.map weight).length + k` | accepted, no retry |
| `R3.unfMatchOnly` | the `let`, then a `let` of a `match`, no trigger | accepted |
| `R3.unfInLocal` | `def three: Nat := keep 3 byComputing`, `weight` uses `three`, trigger | accepted, retry |
| **`Unfolding.retry`** | the `let h`, then the trigger; `weight` doesn't use `h` | **refused**, `E-LOCAL-DEFINITION` |
| **`Unfolding.retryT`** | the same in a theorem | **refused** |
| **`Unf2.retryInValue`** | `let k := keep 3 byComputing`, trigger, `weight` doesn't use `k` | **refused** |
| **`Unf2.retryMatch`** | the same with a `let` of a `match` between | **refused** |
| **`Unf2.retryDecided`** | the `let k`, then SW-7316's decided `match` and trigger | **refused**, `E-MATCH-MOTIVE` |
| **`R3.unfElsewhere`** | `let j := match b with \| True => (let k := keep 3 byComputing; k) \| False => 0`, `weight` uses `j`, trigger | **refused** |

The last row shows a second route: the sealed computation is in a
`match`'s arm, so the `match` *calls* it (`refers`), is dropped for that,
and then keeps out what follows its `let`. So a body `match` holding a
sealed computation is never admitted early either.

`Unf2.retryDecided` is SW-7316's own accept example with one unrelated
line added in front, and it is refused with a wrong message (finding 2).

### 3.2 Lifted proof: the `let` rule passes it, the batch then fails

| Probe | Shape | Result |
|---|---|---|
| `Proof.plain` | `let m := less (n + 2) n [fits := Nat.leAddRight n 2]`, no trigger | accepted |
| `R3.proofNoRetry` | the `let`; `weight` uses `m`; `(xs.map weight).length + m` | accepted, no retry |
| `Proof.retry` | the `let`, trigger, `weight` doesn't use `m` | accepted, retry |
| `Proof2.retryAutoUnused` | `let m := if 1 < xs.length then xs.getLt 0 else 0` (`auto`'s proof), `weight` doesn't use `m` | accepted, retry |
| `Proof2.retryInArm` | the proof in an arm of a `let`'s `match`; `weight` uses the `let` | accepted, retry |
| `Proof2.retryLater` | `weight` before the `let` | accepted, retry |
| `Proof.retryLetProof` | `let h: n <= n + 2 := Nat.leAddRight n 2`, `weight` passes `[fits := h]` | accepted, retry |
| `R3.proofInLocal` | the call in a local definition `two`, `weight` uses `two` | accepted, retry |
| **`Proof.retryUses`** | the `let m`, trigger, `weight (x) := x + m` | **refused** |
| **`Proof.retryAuto`** | the `auto` form, `weight` uses `m` | **refused** |
| **`Proof2.plainUses`** | as `retryUses` with an unnamed `match xs.minBy weight` | **refused** |
| **`Proof2.retryMatchUses`** | the `let m`, a `let` of a `match` using `m`, `weight` doesn't use anything | **refused** |
| **`Proof2.retryOther`** | the `let m`, `def scaled (x) := x + m`, `weight` uses nothing | **refused** |

Reading: `Proof.retry` is accepted, so the proof draft does not trip the
`in_lets` line (a lifted proof is a candidate there), and the lifting
copes with a `let` in a draft's context whose value holds a helper outside
the batch, when the draft doesn't use that `let`. The refusals all have a
chosen draft that uses the `let`. In `retryOther` and `retryMatchUses` the
trigger's `weight` uses nothing, and is still not admitted: so the failure
is of the whole batch, not of the one draft. *Inferred, not observed*: the
`needed` filter drops the proof (nothing calls it), the chosen draft
re-creates `let m` with the proof's metavariable in its value,
`resolve_batch` returns a non-fatal error, and the retry loop's `Err(_)`
arm reports the first attempt's error. I did not see `resolve_batch`'s
error; the first step of the fix lane should print it once to confirm.

This is the opposite fault to the `in_lets` rule: there the rule is too
strict, here it is not applied (after `needed`), and the cost is larger,
since one such draft loses every admission in the body.

### 3.3 Not reproduced

All accepted, with the retry: `Update.retry`, `Update.retryUses` (a record
update and a shared-field update in `let`s, `weight` using both),
`Other.lambdaRetry` (an update under a lambda in a `let`), `Match.retry`
(a plain `match` in a `let`, used by `weight`), `Other.numRetry` (number
patterns), `R3.textRetry` (`"a" ++ rest`), `Other.eqRetry` (`match h:
xs.length` in a `let`), `Decision.retry` (SW-7316).

### 3.4 An unfinished `let`: refused, by the rule as designed

`R3.unfinishedPlain` (`let f := p => match p with | (a, b) => a`, then
`f (1, xs)`) is accepted. `R3.unfinishedRetry` puts the trigger between
the `let` and the uses of `f`: refused, `E-UNSOLVED` at the lambda. `f`'s
type isn't known when the trigger fails, so its `match` is unfinished, and
by the rule `weight`, which doesn't use `f`, is kept out. I didn't isolate
the cause further than that it fits the rule. This is the case the rule
was written for, and it is the same dependence on the retry: both halves
are accepted alone.

## 4. Does acceptance depend on a retry? Yes

For both kinds there is a triple "line A alone accepted, line B alone
accepted, A then B refused", where B is a line that needs one early
admission and A has nothing to do with it:

- sealed computation: `Unfolding.plain`, `Decision.control`,
  `Unfolding.retry`;
- lifted proof: `R3.proofNoRetry`, `Decision.control`, `Proof.retryUses`;
  and with B not even using A's `let`: `Proof2.retryOther`;
- unfinished `let`: `R3.unfinishedPlain`, `Decision.control`,
  `R3.unfinishedRetry`.

It differs from SW-6966 in one way: there the retry changed what a line
*meant*; here the retry never happens, because nothing can be admitted.
The user sees the same thing: an unrelated line makes working code stop
working, and the error (`the local definition weight can't be used here`,
with no note about the `let`) points away from the cause.

How often: the sealed-computation shape needs `byComputing` on sealed
values inside a body with a local definition passed to a scrutinee; rare.
The lifted-proof shape is ordinary code: a `let` of an indexing call
(`xs.getLt`, anything with an `auto` bound) used by a local definition
that a later `match` mentions. I'd expect it in AoC code.

## 5. The end-state rule

> A helper is admitted early when it is finished, doesn't wait for the
> owner, and everything it depends on is admitted with it or was already.
> It depends on the helpers it calls, and on the helpers in the values of
> the `let`s its lifted terms use (and those `let`s' own, transitively).
> Every kind of finished helper is eligible.

Compared with today:

1. **A `let` the draft doesn't use is no dependency.** Fixes
   `Unfolding.retry`-style refusals by itself, and the unfinished case
   (3.4). `Proof.retry` shows the lifting already copes.
2. **A `let` the draft does use is a full dependency**: it enters
   `refers`, so it counts for `calls_out`, for `pending`, and for
   `needed`. A lifted proof in a used `let` is then admitted with its
   user instead of being dropped (fixes 3.2), and a user whose `let`
   holds something inadmissible is dropped alone instead of failing the
   batch.
3. **Sealed computations are eligible** in the owner's body. They are
   closed (the goal has no variables, the body is `Refl`), so nothing
   about the owner can be unfinished in them.

Two points decide whether this is right rather than merely permissive:

- **"Uses" must be judged as the lifting judges it.** The lifting folds
  solutions back into `let`s (`around`, `unify::refold`), so a term that
  doesn't mention a `let`'s variable as elaborated may mention it once
  lifted. `preadmit` must compute the used `let`s with the same function
  the lifting uses (`lets_used` does this for local definitions,
  `passable_lets` for `match`es), not by scanning the elaborated term.
  Otherwise the batch failure of 3.2 comes back in a rarer form.
- **What is admitted early must be found again by the next attempt**, or
  it is drafted twice. The body's `match`es have `admitted_match`, and
  decisions have `admitted_decision` since SW-7316. A lifted proof
  admitted for a `let`'s user has nothing: the next attempt elaborates the
  `let` line again, `lift_proof` drafts a second proof at the same span,
  and `holds` then makes that draft neither candidate nor pending, which
  keeps out everything after it in the next round. So point 2 needs
  `lift_proof` to return the admitted theorem's call when one is at its
  span with the same captures and statement (as `admitted_match` checks),
  and point 3 needs the same in `draft_unfolding` (by span and goal;
  there are no captures to compare).

The alternative, "exempt unused `let`s only" (point 1 alone), is not an
end state: `weight (x) := x + m` stays refused, and that is the common
shape.

**Soundness.** `preadmit` only chooses which drafts go to `resolve_batch`
now rather than at the end of the body. Each becomes a definition the
kernel checks against its type; a sealed computation's helper is made
opaque with its `unfolding` set by the same code either way
(`lift.rs`, `set_unfolding`). A reused helper is called at a type that is
unified with the goal, as `admitted_match` does. A wrong choice can give a
refusal, never an accepted wrong term.

**Determinism.** Elaboration is deterministic, and the choice is a
function of the attempt's drafts. The property wanted is the one in
proposal §5: the same program whether or not a retry happened. After the
change the only helpers that still wait are unfinished ones and ones that
call the owner, and both of those are properties of the failing line's
position, not of unrelated lines. The used-`let` set should be collected
in level order (a `BTreeSet`, as `passable_lets` has) so batches don't
depend on hash-map order.

**Narrowing (D3688).** Each change makes a round admit a superset of what
it admits now. As the SW-7316 review argued for the same step, that can
refuse an accepted program only if something admitted early breaks a later
attempt. The known ways are rows (handled by `declining`) and decisions
(handled by SW-7316). The new exposure: a body `match` after such a `let`
that today is drafted in the second attempt, and would instead be met as
an admitted helper. I found no failing case, and the examples in
`let-match-decided-after-retry.sw` cover that route; each stage should
still run every `let-match`, `local`, `retry`, `lifted-proof`, `opaque` and
`abstract` example.

**Hashes.** For a program accepted today with a retry, a `match` that
moves from "drafted in the second attempt" to "admitted in the first" may
get other captures, so its hash may change (proposal §5 says the same of
decisions). Numbering is unaffected (`keys` ranks early and late helpers
together). The verifier re-records `hash_stability`; migration cost
doesn't count.

**No D question.** Nothing here widens the language: every program newly
accepted is made of lines accepted today, refused only in combination.
The grammar, the proved tools and every theorem statement are untouched.
If the orchestrator would rather have Matt confirm "bug fix, not scope",
it is one line: *D____: treat the three stages below as bug fixes
[rec: yes]*.

## 6. Staged plan

All three touch `preadmit` and the lifting (elaborator core, generated
terms): Opus build lanes with an Opus or Fable review, one after another
(they edit the same 100 lines). Estimates are agent time, from SW-7316's
29 minutes for a change of the same size and place.

**Stage 1: sealed computations admitted early. Bug fix. 20 min.**
In `preadmit`, a draft with `unfolding` in the owner's body is a
candidate; it is kept by span in a new `Preadmitted` list, included in
`numbered()` (it is numbered among the `match`es) and in `holds`. In
`draft_unfolding`, an admitted helper at the span whose type is the goal
is called instead of drafting. Tests: the six refused probes of 3.1 as an
accept example, each beside its no-retry form; show them failing first.

**Stage 2: used `let`s are dependencies. Bug fix. 35 min.**
Replace the `in_lets` line: for each candidate compute the `let`s its
lifted terms use (shared with `lets_used`/`passable_lets`, transitively
through those `let`s' values), and add the drafts in their values to
`refers`. Add `admitted_proof` to `lift_proof` (span, captures, statement)
and keep such proofs in `Preadmitted::proofs`. First step: print
`resolve_batch`'s error on `Proof.retryUses` to confirm 3.2's inference.
Tests: the five refused probes of 3.2 and `R3.unfinishedRetry`, plain and
with the retry; `Proof.retry` and the 3.3 probes must stay accepted. This
is the stage with the hash exposure; it re-records `hash_stability`.
If `unfinishedRetry` turns out to fail for another reason, it is filed,
not chased in this lane.

**Stage 3: messages. Bug fix. 15 min, Sonnet.**
(a) When a body fails and a local definition was left out because of a
`let`, `E-LOCAL-DEFINITION` gets a note naming the `let` line and why
(unfinished, or calls the owner), as `MatchesLeft` does for `match`es.
(b) `Unf2.retryDecided` reports `E-MATCH-MOTIVE: a match can't be used
here: there is no definition to lift it into` for a frozen metavariable
that is simply not admitted yet (`unsolved_error`, `lib.rs`); after stages
1-2 the probe is accepted, but the message is wrong wherever it still
fires inside a definition's body. A reject example for each.

Not staged: the two unprobed states of section 2 (`again`, a failing
late motive check). Under the stage 2 rule they keep out only the drafts
that use their `let`, which is right for a motive that fails (the body
will be refused anyway) and unexamined for `again`. A follow-up ticket to
build a probe for `again` is enough.

## Findings

1. **Sealed computations are never admitted early in a body**, and keep
   out what follows (3.1). Stage 1.
2. **`E-MATCH-MOTIVE` misreported** on `Unf2.retryDecided` (3.1, stage 3b).
3. **A lifted proof in a used `let` fails the whole early batch** (3.2).
   Stage 2. Likely to occur in ordinary code.
4. **An unnamed `match xs.minBy weight` also needs the early admission**
   (`R3.unnamedControl`). Not a fault, but it means these refusals don't
   need the `match h:` form.
5. **No note on the error** when a `let` kept a local definition out
   (stage 3a).

## Appendix: the refused probes

```
import Std (Bag, List, Nat, Option)

def less (a b: Nat) [auto fits: b <= a]: Nat := a - b
def keep (n: Nat) (h: [7].toBag.take 7 = (Bag.empty: Bag Nat)): Nat := n

-- 3.1
def retry (xs: List Nat): Nat :=
  let h: [7].toBag.take 7 = (Bag.empty: Bag Nat) := byComputing
  def weight (x: Nat): Nat := 1
  match lightest: xs.minBy weight with
    | None => 0
    | Some chosen => chosen

def retryDecided (xs: List (Option Nat)): List (Option Nat) :=
  let k := keep 3 byComputing
  let big := match
    | Some n => n > 5
    | None => 1 = 2
  let kept := xs.filter big
  def weight (x: Option Nat): Nat := 1
  match lightest: kept.minBy weight with
    | None => kept
    | Some chosen => kept

def unfElsewhere (xs: List Nat) (b: Bool): Nat :=
  let j := match b with
    | True =>
      let k := keep 3 byComputing
      k
    | False => 0
  def weight (x: Nat): Nat := x + j
  match lightest: xs.minBy weight with
    | None => j
    | Some chosen => chosen

-- 3.2
def retryUses (xs: List Nat) (n: Nat): Nat :=
  let m := less (n + 2) n [fits := Nat.leAddRight n 2]
  def weight (x: Nat): Nat := x + m
  match lightest: xs.minBy weight with
    | None => m
    | Some chosen => m

def retryAuto (xs: List Nat) (n: Nat): Nat :=
  let m := if 1 < xs.length then xs.getLt 0 else 0
  def weight (x: Nat): Nat := x + m
  match lightest: xs.minBy weight with
    | None => m
    | Some chosen => m

def retryOther (xs: List Nat) (n: Nat): Nat :=
  let m := less (n + 2) n [fits := Nat.leAddRight n 2]
  def scaled (x: Nat): Nat := x + m
  def weight (x: Nat): Nat := x
  match lightest: xs.minBy weight with
    | None => scaled 1
    | Some chosen => scaled chosen

-- 3.4
def unfinishedRetry (xs: List Nat): Nat :=
  let f := p => match p with
    | (a, b) => a
  def weight (x: Nat): Nat := x
  match lightest: xs.minBy weight with
    | None => f (1, xs)
    | Some chosen => f (chosen, xs)
```
