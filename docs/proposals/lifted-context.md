# Proposal: how a lifted `if` or `match` carries its context

**Status:** draft 1, 19 December 2026. Tickets SW-7030 (`rewrite` can't
reach inside a lifted `Bool` `if`'s arms) and SW-7031 (a lifted `match`
takes a `let` as a parameter its checked body never reads), both found by
SW-7025 in AoC 2026 day 6. A paper lane: code was read at `8195722f10`, and
the behaviour claims marked *probed* were run with that commit's release
binary on small files, reproduced in the [appendix](#appendix-the-probes).
Nothing was built and no suite was run. Two decisions for Matt are in
[§9](#9-decisions-for-matt).

## 1. The problem

Both tickets are about one thing: what a piece of a body loses when the
elaborator moves it into a generated helper.

**Symptom 1: a rewrite can't see into an `if`.** Day 6's `getSquare` has this
shape (`examples/reject/rewrite-into-lifted-inner-if.sw`):

```
def Bag.get (bag: Bag): Option Sq :=
  let count := bag.items.size
  let side := count.sqrt
  if side * side != count then None
  else if side % 2 == 1 then if side == 1 then None else Some { side }
  else None
```

`Sq` has a proof field `odd: side % 2 = 1`, which `Some { side }` fills from
the test `side % 2 == 1`. The natural proof that `get` succeeds rewrites the
three tests in one line:

```
rewrite count, Nat.sqrtMul side, DecEq.falseOfNe (arithmetic: side ≠ 1) then …
```

It fails with `E-REWRITE-NOTHING`: the third rule finds no `side == 1`. The
test is there in the source, but not in the goal. The proof has to split on
the outer test first and only then rewrite the inner one, so the proof's
shape follows how the compiler happened to lay the function out, not what
the function says (day 6's `getSquareOk` is two nested `match`es for this
reason).

**Symptom 2: a helper is handed a value it doesn't read.** A `match` after a
`let` becomes a helper that takes the `let`'s value as a parameter. The
helper's checked body ignores the parameter and works the value out again
from its sources; only the body the runtimes run reads the parameter.
Nothing checks that the two agree, and when the runtimes' body can't be
made, the value is silently computed twice.

## 2. What happens today

### 2.1 Three ways an `if` is compiled

| Source | Elaborated term | Where the arms are |
|---|---|---|
| `if c then a else b`, `c: Bool`, arms don't need the test | `ifThenElse c (_ => a) (_ => b)` | in the body, as functions |
| `if h: P then a else b`, or `if P` with `P` a proposition whose proof an arm uses | `Decidable.elim d (h => a) (h => b)` | in the body, as functions taking the proof |
| `if c then a else b`, `c: Bool`, an arm needs the test's fact (a proof field, an `auto` argument) | `match %if: c with \| True => a \| False => b`, lifted to `owner.%matchN` | in a separate helper's case tree |

(`check_if_in`, `decided_if` and `bool_if_as_match` in
`crates/elab/src/check/checking.rs`.) The third row is a retry: the plain
form is tried first, and only if an arm's `auto` finds nothing is the `if`
elaborated again as a named `match`, whose arms have `c = True` and
`c = False` in scope.

The first two rows leave the arms in the owner's body. A rewrite's search
walks into them, and its motive can abstract over a term inside them. The
third row doesn't: the kernel allows a `case` only at the top of a
definition (docs/core.md, "Define"), so the `match` must be its own
definition, and the goal holds only the call `owner.%match1 bag side c eq`.
While `c` is unknown that call is stuck, and its arms are not in the goal
at all. This is SW-7025's diagnosis, and the note that commit `aac7e8cb2`
added to `E-REWRITE-NOTHING` says so to the user.

*Probed:* for `Bag.get` above, `dev term --helpers` shows

```
value: bag => let count := …; let side := count.sqrt;
       if side * side ≠ count then None else (match (x => (x.decEq 1).holds) (side % 2) with …)
helper: P.Bag.get.%match1
```

The first `if` (row 1) is in the body. The second (row 3) is a helper, and
the third `if`, though an ordinary row 1 test, is inside that helper's
`True` arm, out of reach.

### 2.2 How a helper carries a `let`

let.md §6.1 rule 4 says a helper must still know `x := v`. As built
(`unrefine_body`, `recreate`, `with_lets` in `crates/elab/src/lift.rs`;
let.md §A.7):

- **The checked body** re-creates `let x := v` at the top of each leaf of
  the helper's case tree that uses `x`. The arms type-check because `x` is
  `v` there, as it was in the owner.
- **For running**, a `match` helper also takes each such `let` as a
  parameter (`passable_lets`) and gets a *run body* (`run_body`): the same
  case tree with the `let`s read from the parameters, so the value the
  owner computed is shared. The kernel checks a run body's type and shape
  and nothing else; it never unfolds one, and no hash covers it
  (`check::set_run_body`).
- **If the run body doesn't type-check** with the `let` as a plain
  parameter, which is whenever an arm holds a proof that needs the value,
  it is dropped without a message (`set_run_bodies`) and the helper runs
  its checked body.
- A local definition does the same through a second mechanism, run twins
  (`crates/elab/src/run_lets.rs`).

*Probed:*

```
def needs (n: Nat) (xs: List Nat): Option Sq :=
  let root := n.sqrt
  let side := root * root
  match xs with
    | [] => None
    | [x, .._] => Some { side, root, same = byComputing }   -- same: root * root = side
```

gives

```
== R.needs.%match1
type:  Nat → List Nat → Nat → Nat → Option R.Sq
value: n xs root side => case xs of { Nil => None
       | Cons x tail => let root := n.sqrt; let side := root * root; Some { … } }
run:   (the value)
```

The helper takes `root` and `side`, reads neither, and has no run body:
`same = byComputing` doesn't check when `side` is an opaque parameter. Read
from the terms, not timed: the owner computes `n.sqrt` and `root * root` to
pass them, and the helper computes both again. The same `match` without the
proof field gets `run: n xs side => case xs of { Nil => side | … }` and
shares the value. So which programs pay twice depends on whether an arm
happens to hold a proof about the `let`.

The lifted `if` of §2.1 is the same case: `Bag.get.%match1` has type
`(bag: Bag) → Nat → (s: Bool) → … = s → Option Sq`, an unread `Nat` for
`side`, and `run: (the value)`. Day 6's `getSquare` takes its square root
twice on each call.

### 2.3 What is and isn't at risk

No proof is at risk from any of this. Proofs see the checked body, which is
right on its own: it never reads the parameter. The risk in SW-7031 is to
`stitchwort run` and the JS backend only: if a call site ever passed
something other than the `let`'s value, the program run would differ from
the program proved about. Call sites are made by the elaborator, which
passes the `let`'s own variable, so this would take an elaborator bug. It
is the same standing as the other run bodies (the loops of `decreasing`
and `@[tailrec]` definitions, `List.length`'s loop, run twins): docs/core.md
says the runtimes are untrusted and that `stitchwort test` and
`run --reference` use the kernel's evaluator, which reads checked bodies.

What is wrong today is smaller and more concrete: the double computation of
§2.2, an argument in checked terms that means nothing, and two mechanisms
(passed `let`s, run twins) for one job.

## 3. The end state recommended

One rule: **a piece of a body is moved to a helper only where the kernel's
case-tree rule forces it, and a helper that remains is checked and run from
bodies that both know what its `let`s hold.**

1. **An `if` is never a helper.** A `Bool` `if` whose arms need the test's
   fact compiles like a `Prop`-decided `if`: arms as functions taking the
   fact, left in the owner's body (SW-7030's option A, §4). Its `let`s are
   simply in scope, so nothing is carried, passed or re-created, and a
   rewrite reaches every test in a chain of `if`s.
2. **A real `match` stays a helper** and keeps rule 4: its checked body
   re-creates the `let`s it uses. Its run body is checked *knowing* that
   each passed `let` parameter is that `let`'s value, so it always exists
   and the value is always shared (§5, option Q). The kernel's language of
   terms doesn't change.
3. **Equations** follow the same split: an `if`'s fact is a function
   parameter of its arm; a named `match`'s equation stays a helper
   parameter, as now.

There isn't one mechanism that does both jobs at a sensible price. The two
candidates that would (arms as functions for every `match`, §4.3; a new
kernel binder for parameters with known values, §5 option P) each need a
kernel change that the problem doesn't justify.

## 4. Part 1: the `Bool` `if`

### 4.1 Option A (recommended): arms as functions

Where today's retry builds `match %if: c with …`, build instead

```
Decidable.elim d (%if => a) (no => let %if: c = False := … no; b)      -- d decides c = True
```

that is, the term `if %if: c = True then a else b` gives today, with the
`else` arm's `c ≠ True` turned into `c = False` by a one-line std lemma so
`auto` reads the same two facts it reads now. The decision for `c = True`
is `Bool.decTrue c` (`std/core/Decidable.sw`), whose `holds` is `c` itself,
so the `if` still tests `c` and nothing else.

Reusing `Decidable.elim` rather than adding a third `if` function is an
implementation choice with a real saving: 21 files under `crates/` name one
or both of the existing `if` functions (tail-call marking, the JS backend,
the cost and `time` derivations, `cases`, `walk`, the congruence and
`decreasing` lemmas, the printer), and whatever they do for a
`Prop`-decided `if` they then do here with no change. The printer already
shows the hand-written form compactly (`if isOdd: side % 2 == 1 then …` in
the probe).

*Probed*, by writing that `if` by hand in today's language
(`if isOdd: (side % 2 == 1) = True then …`, in a `{Fail}` function as in day
6): the natural proof checks, with all four rules in one `rewrite`:

```
rewrite count, Nat.sqrtMul side, DecEq.falseOfNe (arithmetic: side ≠ 1), DecEq.neSelf (side * side) then
  match isOdd: side % 2 == 1 with
    | True => Witness _ (Both byComputing byComputing)
    | False => Void.impossible (DecEq.soundFalse _ _ isOdd odd)
```

A second probe with a hand-written `Bool` eliminator taking the two facts
as function arguments accepts the reject example's proof word for word.

What changes, and what doesn't:

- **Which `if`s:** only those that take the retry today. A plain `if` and a
  `Prop`-decided `if` elaborate to the terms they do now.
- **The fallback.** A named `match` also rewrites the test inside the arms'
  *goal*; a function arm doesn't. An `if` in a program whose result type
  mentions its own test is unusual, and the retry is entered only when an
  `auto` found nothing, so this should matter rarely or never. The order
  becomes plain, then function arms, then the `match` as now. If a census
  finds no `if` that reaches the third step, the step is deleted
  (the orchestrator's call).
- **Recursion.** A recursive call in an arm is under a function passed to
  `Decidable.elim`, as in every `Prop`-decided `if` today, instead of in a
  helper that joins the owner's group. Not probed for the retry form; the
  existing form is what `decreasing` definitions are built from.
- **Later lines of the same body** see the `if` at once. The lifted form is
  an opaque placeholder until the helper is admitted (the reason for early
  admission, SW-5107); the inline form needs none of that.
- **Running.** No helper call, no unread argument, no second computation of
  the `let`s. The arms are functions, as in the other two rows, and run as
  a `Prop`-decided `if`'s arms do today (how each backend compiles those
  wasn't read for this note).

### 4.2 Option B: teach `rewrite` to split a stuck helper

`rewrite` would, on finding nothing, turn a stuck `owner.%match1 … c eq`
into a form with its arms visible, by a generic lemma, and search again.
Costs: the lemma has to move the equation argument `eq` across the split,
so each use adds a transport to the proof term; rewrites that succeed today
would get different terms wherever a stuck helper is in the goal; the same
would be wanted for `match`'s own search, `cases` and `calc` steps, one
tactic at a time; and the unread argument and double computation of §2.2
stay. It treats the symptom in one tactic and leaves the cause.

### 4.3 Option U: arms as functions for every `match`

Lean compiles each `match` to an auxiliary *matcher* that takes a motive,
the values matched and one function per alternative
([Lean API, `MatcherInfo`](https://lean-lang.org/doc/api/Lean/Meta/Match/MatcherInfo.html)),
so the arms always stay in the body. That would give one mechanism for
everything in this note: no captures, no carried `let`s, rewrites reaching
into any arm. For Stitchwort it needs the kernel's termination checker to
learn that the variables an arm function binds are smaller than the value
matched (today it reads that off the `case` in the helper, which joins the
owner's recursive group), and every backend to turn matcher calls back into
branches. That is a kernel change to the part where a mistake is unsound,
to fix a problem whose common instance (§4.1) needs no kernel change at
all. Not recommended; recorded so it isn't rediscovered.

What U would fix and A doesn't: a rewrite of a term that occurs only inside
an arm of a stuck constructor `match` (`match found with | None => f (a +
0) | Some x => …`). That stays as it is, with SW-7025's note. Such a proof
usually has to split on the value anyway, because the arms bind variables.

## 5. Part 2: `let`s in the helpers that remain

After part 1 the helpers left are real `match`es (and local definitions).
The options:

**Q (recommended): check the run body knowing its `let` parameters.**
`set_run_body` is told which parameters are passed `let`s and their values
(terms over the earlier parameters), and checks the run body with those
parameters bound as definitions rather than as unknowns, by the rule the
kernel already has for `Let`. The run body of §2.2's `needs` then checks,
because `side` is `root * root` there. Effects: every `match` helper that
takes a `let` gets its run body, so the value is computed once; the silent
drop goes; checked bodies, types and hashes are as today. The run twins of
local definitions can use the same call, so the two mechanisms share their
one fragile step.

What Q doesn't do: it doesn't check that call sites pass the `let`'s value,
and it doesn't remove the unread parameter from the checked body (the
parameter is how the run body gets the value while keeping the helper's
type). Both stay as they are today, in the "runtimes are untrusted"
standing of §2.3.

**P: parameters with known values, in the kernel.** A new binder,
`(x: A := v) → B`: the body is checked with `x` defined as `v`, and an
application must pass something the kernel finds equal to `v`. One body,
checked and run; the parameter is read; call sites are checked; run twins
and passed `let`s are both deleted. It is the tidiest end state on paper.
Its cost is a new term form in the kernel for good: the typing and
conversion rules, every traversal, hashing, the cache format, both
backends, docs/core.md and a soundness review, about the size of the
kernel `Let` (let.md stage 2). What it buys over Q is a kernel check of
something no proof depends on. A kernel kept small is worth more than
that; if the run bodies' agreement ever needs checking, the cheaper place
is outside the kernel, by comparing `run` with `run --reference` on
generated programs.

**R: no parameter in the checked helper; a run twin takes the `let`s.** The
unread argument leaves checked terms, but every owner with a `match` after
a `let` then needs a run body of its own to call the twin: more unchecked
run bodies, not fewer. Not recommended.

**S: leave it.** Keeps the double computation, which costs real programs
time for a reason their authors can't see.

## 6. Costs side by side

| | Hashes | Proof terms | Check steps | Trusted base |
|---|---|---|---|---|
| A (`if` arms as functions) | move for each definition with a fact-needing `Bool` `if`, and what depends on it; one helper fewer each | unchanged for proofs that split first (*probed* for day 6's shape only); shorter where a rewrite now reaches | not measured; one helper call fewer to unfold per `if` | unchanged: no kernel change, fewer run bodies |
| B (`rewrite` splits) | none | a transport added per split; terms of working rewrites move | more per rewrite that meets a stuck helper | unchanged |
| U (matchers) | every definition with a non-top `match` | all proofs that unfold a `match` | unknown | kernel termination rule changes |
| Q (run body checked with `let`s) | none (run bodies aren't hashed) | none | one more run body checked per affected helper | `set_run_body` gains a case; no proof can depend on it |
| P (kernel binder) | every helper after a `let` | small | call sites compare the argument with the value | new kernel term form |

Migration (re-recorded hash snapshots, proofs adjusted) isn't counted
against any option (D2303).

## 7. What it means for users' proofs

Day 6, today (the test is split before it can be rewritten, twice):

```
let rooted: wiring.vertices.size.sqrt = side := rewrite count then Nat.sqrtMul side
match isOdd: wiring.vertices.size.sqrt % 2 == 1 with
  | True =>
    match one: wiring.vertices.size.sqrt == 1 with
      | True =>
        let isOne: wiring.vertices.size.sqrt = 1 := one.read
        Void.impossible ((arithmetic: side ≠ 1) (rewrite rooted at isOne then isOne))
      | False => rewrite rooted, count, DecEq.neSelf (side * side) then Witness _ (Both byComputing byComputing)
  | False => Void.impossible (DecEq.soundFalse _ _ (rewrite rooted at isOdd then isOdd) odd)
```

With A (the probed proof of §4.1, in day 6's names; the AoC session would
make the change, not this work):

```
rewrite count, Nat.sqrtMul side, DecEq.falseOfNe (arithmetic: side ≠ 1), DecEq.neSelf (side * side) then
  match isOdd: side % 2 == 1 with
    | True => Witness _ (Both byComputing byComputing)
    | False => Void.impossible (DecEq.soundFalse _ _ isOdd odd)
```

Also with A: a goal that holds such an `if` prints it as `if side % 2 == 1
then … else …` with its arms, where today it prints `(match … with …)` and
hides them; and the note added by SW-7025 stops firing for `if`s (it stays
for real `match`es).

Existing proofs that split first should keep checking: the split still
finds the test, since `Decidable.elim (Bool.decTrue c)` computes to a match
on `c`. That was probed for this one shape. Std, AoC and the roguelike have
to be checked as a whole after the change, by the verifier and Overmind,
not by the lane.

Q changes no proof and no goal.

## 8. Other work this touches

- **Arm-by-arm decisions (SW-6921).** A stuck `match`-headed proposition is
  decided by deciding each arm and rebuilding the `match` as a `Bool`. That
  rebuilt `match` is a real `match` on a constructor and stays a helper; an
  `if` that tests it gets function arms like any other. The two changes
  don't meet, except that such a rebuilt helper after a `let` is one of the
  helpers Q gives a run body.
- **Early admission (SW-5107, `Preadmitted`).** It exists so later lines of
  a body can see through a lifted `match`. Fewer lifted `if`s means fewer
  early admissions and fewer second attempts; the mechanism is still needed
  for real `match`es.
- **`unused_proof_if`** (decision-match-refines-bool-if.md) turns a
  `Prop`-decided `if` whose arms ignore the proof into a plain `Bool` test.
  A's `if`s are the opposite case, arms that use the fact, so the two don't
  overlap; the lane should check that pass leaves the new form alone.
- **SW-7066** was named in the brief; on the board it is a lint clean-up in
  `List/Toolkit.sw` and has no bearing here.
- **The formatters** are unaffected: no syntax changes.
- **Docs:** docs/syntax.md's description of `if`, and the language guide if
  it says how a fact-needing `if` is compiled; docs/core.md's run body
  paragraph for Q.

## 9. Decisions for Matt

**D____: compile a `Bool` `if` whose arms need the test's fact with its arms
in place, as a `Prop` `if` already is? [rec: yes]**

- *The problem.* Such an `if` is moved into a hidden helper, so a `rewrite`
  can't see the tests inside its arms. Day 6's proof had to be written as
  two nested `match`es to get at them: the proof's shape followed the
  compiler, not the program.
- *The change.* Elaborate it to the same term `if h: test = True then …`
  gives today (option A, §4.1). No kernel change. Hashes move for the
  definitions that have such an `if`.
- *What it should do.* The one-line `rewrite` works (checked by hand on day
  6's shape, §4.1: four rules in one `rewrite`, where today the third finds
  nothing). Goals show the `if` with its arms. Those functions also stop
  computing their `let`s twice when run (read from the terms, not timed).

**D____: have the kernel check a helper's run body knowing what its `let`
parameters hold, rather than add a kernel binder for it or leave it?
[rec: yes, option Q]**

- *The problem.* A `match` after a `let` is handed the `let`'s value but
  can only use it when running if no arm holds a proof about it. Otherwise
  the value is computed twice, with no message (§2.2: `n.sqrt` and a
  multiplication in the probe). No proof is affected; run time is.
- *The change.* `set_run_body` binds those parameters as definitions while
  it checks the run body (option Q, §5). It is a kernel change, small, and
  in the part no proof can depend on (run bodies never unfold and aren't
  hashed); it still gets a Fable review. The alternative, P, makes
  "parameter with a known value" a kernel term form, which would also check
  the call sites, at the price of a permanently larger kernel.
- *What it should do.* Every such helper shares the owner's value: one
  computation per `let`, estimated, to be confirmed by counting dropped run
  bodies before and after (stage 0 below). Call sites passing the right
  value stays the elaborator's job, as for every other run body.

## 10. Plan

Estimates are agent time, from the nearest past tickets: SW-7025 (the
diagnosis and note in this code, Opus) took 14 min against 45 estimated;
SW-6921 (a new elaboration route with review fixes, Opus) 51 min in two
rounds against 45; SW-7031's reproduction 6 min against 35.

| Stage | Work | Model | Estimate |
|---|---|---|---|
| 0 | A switch that counts, per check, fact-needing `Bool` `if`s, how many reach the `match` fallback, and run bodies dropped by `set_run_bodies`. Overmind runs it over std, AoC and the roguelike. | DeepSeek or Sonnet | 15 min |
| 1 | A: the retry builds the `Decidable.elim` form with the two facts; std lemma for the `else` fact; the reject example becomes an accept example with the one-line proof; docs. Named tests only. | Opus (core elaboration, D2506) | 40 min |
| 1v | After merging: hash snapshots re-recorded; whole std, AoC and roguelike checks on Overmind; proofs that break are fixed in follow-up lanes (AoC's by the AoC session). | verifier, Overmind | - |
| 2 | Q: `set_run_body` with defined parameters, used by `run_body` and the run twins; kernel tests (a run body that needs the value checks; a wrong value term is refused); docs/core.md. | Opus | 30 min |
| 2r | Review of stage 2's kernel diff. | Fable | 15 min |
| 3 | Stage 0's counts again: dropped run bodies should be zero; delete the `match` fallback if nothing reaches it. | Sonnet | 10 min |

Stages 1 and 2 are independent and can run side by side; they touch
different files except `lift.rs`, lightly.

## Appendix: the probes

Each was a folder with `stitchwort.yaml` (`sources: [.]`) and one file,
checked with `stitchwort check NAME` and read with `stitchwort dev term
--full --run --type --helpers`.

**P (today's terms for the reject example).** `Bag.get` as in §1. Result:
the term and helper type quoted in §2.1 and §2.2, `run: (the value)` for
`P.Bag.get.%match1`.

**R (run bodies).** `needs` as in §2.2, and

```
def plain (n: Nat) (xs: List Nat): Nat :=
  let side := n.sqrt
  match xs with
    | [] => side
    | [x, .._] => side + x
```

Result: `plain.%match1` has `run: n xs side => case xs of { Nil => side |
Cons x tail => side + x }`; `needs.%match1` has `run: (the value)`.

**Q (a hand-written eliminator with function arms).**

```
def bothWays (c: Bool) (yes: c = True → r) (no: c = False → r): r :=
  match c with
    | True => yes byComputing
    | False => no byComputing

def Bag.get (bag: Bag): Option Sq :=
  let count := bag.items.size
  let side := count.sqrt
  if side * side != count then None
  else bothWays (side % 2 == 1) (isOdd => if side == 1 then None else Some { side, odd = isOdd.read }) (_ => None)
```

with `getOk` exactly as in `examples/reject/rewrite-into-lifted-inner-if.sw`.
Result: checks.

**T (option A's term, written with today's `if h:`).**

```
def Bag.get (bag: Bag): {Fail} Sq :=
  let count := bag.items.size
  let side := count.sqrt
  if side * side != count then Fail.fail "not a square"
  else if isOdd: (side % 2 == 1) = True then
    if side == 1 then Fail.fail "one" else { side, odd = isOdd.read }
  else Fail.fail "even"
```

with the proof of §4.1 about `Fail.toResult (() => bag.get)`. Result:
checks; the term has no helper, and the `let`s appear once.

Not probed, reasoned from the code: recursion through the new form, the
`else` arm's `c = False` fact as `auto` reads it, how many definitions in
std and AoC take the retry, the run-time saving, and everything about Q and
P beyond the dropped run body itself.
